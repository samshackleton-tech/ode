//! Symbolic execution state, value domains, and per-function context for `ode-verify2`.

use std::collections::{HashMap, HashSet};

use crate::arith::{r_const_i64, r_const_u64, r_sub, r_var, FactList, Int, Row, M64_U64, W32_U64};
use crate::parser::{DefDecl, FnDecl, ProofSection, SExpr};
use crate::table::Table;
use crate::word::{KnownMap, WordTab};

pub const X86_REGS: &[&str] = &[
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
];
pub const X86_ARGS: &[&str] = &["rdi", "rsi", "rdx", "rcx", "r8", "r9"];
pub const X86_CALLEE_SAVED: &[&str] = &["rbx", "rbp", "r12", "r13", "r14", "r15"];

// Numbering matches the proof format: `sp` has index 4 (same as x86-64 `rsp`) and `x4` is last.
pub const ARM_REGS: &[&str] = &[
    "x0", "x1", "x2", "x3", "sp",
    "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24",
    "x25", "x26", "x27", "x28", "x29", "x30", "x4",
];
pub const ARM_ARGS: &[&str] = &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"];
pub const ARM_CALLEE_SAVED: &[&str] = &[
    "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29",
];

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SpecVal {
    Row(Row),
    Buf(String),
    Out(String),
    Slice(String, Row, Row),
    Seq(usize, String, Vec<Option<SpecVal>>),
    Call(String, Vec<SpecVal>),
}

impl SpecVal {
    pub fn as_row(&self) -> Option<&Row> {
        match self {
            SpecVal::Row(r) => Some(r),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionLen {
    Reg(usize),
    Const(usize),
}

impl RegionLen {
    pub fn row(self) -> Row {
        match self {
            RegionLen::Reg(r) => r_var(r),
            RegionLen::Const(n) => r_const_u64(n as u64),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WVal {
    Int(Int),
    Bool(bool),
    Num(Row),
    Word(Vec<(usize, u32)>),
    Counter(Row),
    List(Vec<WVal>),
    Run(usize, usize),
    Part(usize, usize, usize),
    Region(usize, RegionLen),
    Span(usize, Row, Row),
    PByte(usize, usize),
    Lanes(usize, usize, usize),
    Lane(usize, usize, usize),
    WBytes(Vec<usize>),
    Use(usize),
    Record(Vec<(String, WVal)>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FlatKey {
    Num(Row),
    Counter(Row),
    Words(Vec<usize>),
    WBytes(Vec<usize>),
    Lane(usize, usize, usize),
    Use(usize),
    Span(usize, Row, Row),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecField {
    Words(String, usize),
    Bytes(String, usize),
    U64(String, Int),
}

impl RecField {
    pub fn name(&self) -> &str {
        match self {
            RecField::Words(n, _) | RecField::Bytes(n, _) | RecField::U64(n, _) => n,
        }
    }

    pub fn nwords(&self) -> usize {
        match self {
            RecField::Words(_, n) => *n,
            RecField::Bytes(_, n) => n / 4,
            RecField::U64(_, _) => 2,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlagRel {
    Eq(Row, Row),
    Lt(Row, Row),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameRun {
    pub off: i64,
    pub len: usize,
    pub f: String,
    pub args: Vec<Option<SpecVal>>,
}

impl FrameRun {
    pub fn call_at(&self, idx: &Row) -> SpecVal {
        let sargs = self
            .args
            .iter()
            .map(|a| a.clone().unwrap_or_else(|| SpecVal::Row(idx.clone())))
            .collect();
        SpecVal::Call(self.f.clone(), sargs)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangeState {
    pub run_name: String,
    pub lo_row: Row,
    pub f_name: String,
    pub args: Vec<SpecVal>,
    pub from_start: bool,
}

#[derive(Clone, Debug, Default)]
pub struct SymState {
    pub nvars: usize,
    pub regs: HashMap<String, Row>,
    pub marks: HashMap<String, bool>,
    pub low_clean: HashSet<String>,
    pub flags_zf: Option<FlagRel>,
    pub flags_cf: Option<FlagRel>,
    pub flag_mark_zf: bool,
    pub flag_mark_cf: bool,
    pub facts: FactList,
    pub eqs: Vec<(SpecVal, SpecVal)>,
    pub defined_nat: Vec<(SpecVal, Option<Int>)>,
    pub neq: Vec<Row>,
    pub wrote: Vec<(String, Row, Row)>,
    pub range: Option<RangeState>,
    pub byte_cache: HashMap<(String, Row), Row>,
    pub div_cache: HashMap<(Row, Int), (Row, Row)>,
    pub or_cache: HashMap<(Row, Row), Row>,
    pub and_cache: HashMap<(Row, Row), Row>,
    pub xor_cache: HashMap<(Row, Row), Row>,
    pub xor_parts: HashMap<usize, (Row, Row)>,
    pub stack_mem: HashMap<i64, (Row, bool)>,
    pub gen_slot_marks: HashMap<i64, bool>,
    // Word / SIMD verification state
    pub tab: WordTab,
    pub vec: HashMap<usize, Vec<usize>>,
    pub vec_intact: HashSet<usize>,
    pub wrote_w: HashMap<(usize, usize), usize>,
    pub intact: HashSet<usize>,
    pub frame_w: HashMap<i64, usize>,
    pub frame_b: HashMap<i64, Row>,
    pub frame_runs: Vec<FrameRun>,
    pub frame_runs_clean: Vec<(i64, usize)>,
    pub spill: HashMap<Row, Vec<usize>>,
    pub word32_vars: HashSet<usize>,
    pub term_val_to_var: HashMap<usize, usize>,
    pub var_to_term: HashMap<usize, usize>,
    pub known_load: HashMap<(usize, usize), usize>,
    pub known_load_of: HashMap<usize, (usize, usize)>,
    pub known_div_rem: HashMap<usize, Row>,
    pub known_block: Vec<(usize, usize, Row, Vec<usize>)>,
    pub known_held: KnownMap<FlatKey, Vec<usize>>,
    pub known_held_b: KnownMap<FlatKey, Vec<usize>>,
    pub known_use: KnownMap<FlatKey, usize>,
    pub known_record: Vec<(usize, Vec<RecField>, Vec<usize>)>,
    pub stack_at: Option<(Row, Vec<i64>, Vec<Row>)>,
}

impl SymState {
    pub fn fresh_var(&mut self, lo: i64, hi: u64) -> Row {
        let idx = self.nvars;
        self.nvars += 1;
        let v = r_var(idx);
        self.facts.push(r_sub(&v, &r_const_i64(lo)));
        self.facts.push(r_sub(&r_const_u64(hi), &v));
        v
    }

    pub fn fresh_var_u64(&mut self) -> Row {
        self.fresh_var(0, M64_U64)
    }

    pub fn clobber_flags(&mut self) {
        self.flags_zf = None;
        self.flags_cf = None;
        self.flag_mark_zf = true;
        self.flag_mark_cf = true;
    }

    /// Discard all tracked frame entries strictly below the active stack pointer `sp_c`.
    pub fn prune_below_sp(&mut self, sp_c: i64) {
        self.stack_mem.retain(|&o, _| o >= sp_c);
        self.frame_w.retain(|&o, _| o >= sp_c);
        self.frame_b.retain(|&o, _| o >= sp_c);
        self.frame_runs.retain(|fr| fr.off >= sp_c);
        self.frame_runs_clean.retain(|&(o, _)| o >= sp_c);
    }

    /// Discard all tracked frame entries overlapping `[lo, lo + len)` using exact `i128` bounds.
    pub fn invalidate_frame_range(&mut self, lo: i64, len: i64) {
        let lo128 = lo as i128;
        let hi128 = lo128 + (len as i128);
        let disjoint = |o: i64, sz: i128| -> bool {
            let o128 = o as i128;
            o128 + sz <= lo128 || hi128 <= o128
        };
        self.stack_mem.retain(|&o, _| disjoint(o, 8));
        self.frame_w.retain(|&o, _| disjoint(o, 4));
        self.frame_b.retain(|&o, _| disjoint(o, 1));
        self.frame_runs.retain(|fr| disjoint(fr.off, fr.len as i128));
        self.frame_runs_clean.retain(|&(o, fl)| disjoint(o, fl as i128));
    }

    pub fn fresh_words(&mut self, base: usize, n: usize) {
        for k in 0..n {
            let vk = r_var(base + k);
            self.facts.push(vk.clone());
            self.facts.push(r_sub(&r_const_u64(W32_U64 - 1), &vk));
            self.word32_vars.insert(base + k);
        }
    }

    pub fn flag_rel(&self, flag: &str) -> Option<&FlagRel> {
        match flag {
            "zf" => self.flags_zf.as_ref(),
            "cf" => self.flags_cf.as_ref(),
            _ => None,
        }
    }

    pub fn flag_mark(&self, flag: &str) -> bool {
        match flag {
            "zf" => self.flag_mark_zf,
            "cf" => self.flag_mark_cf,
            _ => true,
        }
    }
}

/// An active enclosing loop place on the current symbolic path (matches `Core.lean:Seen`).
#[derive(Clone, Debug)]
pub struct LoopSeen {
    pub pc: u64,
    pub dec: Option<Row>,
    pub first: SymState,
}

/// Immutable verification context for a single function pass.
pub struct FnCtx<'a> {
    pub table: &'a Table,
    pub defs: &'a HashMap<String, DefDecl>,
    pub proven: &'a HashMap<String, FnDecl>,
    pub fn_decl: &'a FnDecl,
    pub proof: &'a ProofSection,
    pub is_arm: bool,
    pub reg_names: &'static [&'static str],
    pub arg_regs: Vec<String>,
    pub callee_saved: HashSet<String>,
    pub callee_saved_vec: Vec<usize>,
    pub sp_reg: &'static str,
    pub ret_reg: String,
    pub reg_to_idx: HashMap<String, usize>,
    pub entry_regs: HashMap<String, Row>,
    pub data_var_row: Row,
    pub data_bytes: &'a [u8],
    pub env: HashMap<String, SpecVal>,
    pub buf_base: HashMap<String, Row>,
    pub buf_len: HashMap<String, Row>,
    pub buf_clean: HashMap<String, bool>,
    pub out_base: HashMap<String, Row>,
    pub out_len: HashMap<String, usize>,
    pub outs_list: Vec<(String, usize, usize)>,
    pub fixeds_list: Vec<(String, usize, usize)>,
    pub inouts_list: Vec<(String, usize, usize)>,
    pub regions_list: Vec<(usize, RegionLen)>,
    pub val_arrays_list: Vec<(String, usize, usize, usize, usize)>,
    pub word_runs: Vec<(String, usize, usize)>,
    pub tables_by_j: HashMap<usize, (String, usize, usize)>,
    pub arg_reg_idx_by_name: HashMap<String, usize>,
    pub align_vars: HashMap<usize, Vec<Int>>,
    pub hidden: HashSet<String>,
    pub result_pass: bool,
    pub has_select: bool,
}

impl<'a> FnCtx<'a> {
    pub fn cur_sp_off(&self, st: &SymState) -> Option<i64> {
        let d = r_sub(&st.regs[self.sp_reg], &self.entry_regs[self.sp_reg]);
        if d.v.is_empty() {
            use num_traits::ToPrimitive;
            d.c.to_i64()
        } else {
            None
        }
    }

    pub fn data_off(&self, addr: &Row) -> Option<i64> {
        if self.data_bytes.is_empty() {
            return None;
        }
        let d = r_sub(addr, &self.data_var_row);
        if d.v.is_empty() {
            use num_traits::ToPrimitive;
            d.c.to_i64()
        } else {
            None
        }
    }

    pub fn data_word(&self, c: usize, size: usize) -> u64 {
        let mut val = 0u64;
        for k in 0..size {
            val |= (self.data_bytes[c + k] as u64) << (8 * k);
        }
        val
    }

    pub fn trace_clean(&self, e: &SExpr) -> bool {
        fn_trace_clean(self.fn_decl, e)
    }
}

fn fn_env_arg(c: &FnDecl, x: &str) -> bool {
    use crate::parser::ArgKind;
    let reg_names_ok = |len_nm: &str| c.args.iter().any(|b| b.name == len_nm);
    for a in &c.args {
        if a.name == x {
            return match &a.kind {
                ArgKind::Number => true,
                ArgKind::Bytes(len_nm) => reg_names_ok(len_nm),
                ArgKind::BytesConst(_) => true,
                _ => false,
            };
        }
    }
    false
}

fn fn_trace_clean_with(c: &FnDecl, bound: &[&str], e: &SExpr) -> bool {
    if bound.is_empty() && c.trace_exprs.iter().any(|te| te == e) {
        return true;
    }
    let Some(items) = e.as_list() else {
        return false;
    };
    let Some(tag) = items.first().and_then(|x| x.as_atom()) else {
        return false;
    };
    match tag {
        "num" => items.len() == 2 && items[1].as_atom().is_some(),
        "name" => {
            if items.len() != 2 {
                return false;
            }
            let Some(x) = items.get(1).and_then(|v| v.as_atom()) else { return false };
            bound.contains(&x) || (fn_env_arg(c, x) && !c.hidden.contains(x))
        }
        "bin" => {
            items.len() == 4
                && fn_trace_clean_with(c, bound, &items[2])
                && fn_trace_clean_with(c, bound, &items[3])
        }
        "ifx" => {
            items.len() == 4
                && fn_trace_clean_with(c, bound, &items[1])
                && fn_trace_clean_with(c, bound, &items[2])
                && fn_trace_clean_with(c, bound, &items[3])
        }
        "index" => {
            items.len() == 3
                && fn_trace_clean_with(c, bound, &items[1])
                && fn_trace_clean_with(c, bound, &items[2])
        }
        "call" => items.len() >= 2 && items[2..].iter().all(|a| fn_trace_clean_with(c, bound, a)),
        "list" => items[1..].iter().all(|a| fn_trace_clean_with(c, bound, a)),
        "let" => {
            if items.len() != 4 {
                return false;
            }
            let Some(x) = items[1].as_atom() else { return false };
            if !fn_trace_clean_with(c, bound, &items[2]) {
                return false;
            }
            let mut nb = bound.to_vec();
            nb.push(x);
            fn_trace_clean_with(c, &nb, &items[3])
        }
        "each" => {
            if items.len() != 5 {
                return false;
            }
            let Some(x) = items[2].as_atom() else { return false };
            if !fn_trace_clean_with(c, bound, &items[3]) || !fn_trace_clean_with(c, bound, &items[4]) {
                return false;
            }
            let mut nb = bound.to_vec();
            nb.push(x);
            fn_trace_clean_with(c, &nb, &items[1])
        }
        "slice" => {
            items.len() == 4
                && fn_trace_clean_with(c, bound, &items[1])
                && fn_trace_clean_with(c, bound, &items[2])
                && fn_trace_clean_with(c, bound, &items[3])
        }
        "with" => items.len() >= 2 && items[1..].iter().all(|a| fn_trace_clean_with(c, bound, a)),
        "record" => items[1..].iter().all(|pair| {
            pair.as_list()
                .map_or(false, |ps| ps.len() == 2 && fn_trace_clean_with(c, bound, &ps[1]))
        }),
        "field" => items.len() == 3 && fn_trace_clean_with(c, bound, &items[1]),
        "thenumber" => {
            if items.len() != 6 {
                return false;
            }
            let Some(x) = items[2].as_atom() else { return false };
            if !fn_trace_clean_with(c, bound, &items[3]) || !fn_trace_clean_with(c, bound, &items[4]) {
                return false;
            }
            let mut nb = bound.to_vec();
            nb.push(x);
            fn_trace_clean_with(c, &nb, &items[5])
        }
        "thepower" => {
            if items.len() != 4 {
                return false;
            }
            let Some(x) = items[2].as_atom() else { return false };
            let mut nb = bound.to_vec();
            nb.push(x);
            fn_trace_clean_with(c, &nb, &items[3])
        }
        _ => false,
    }
}

pub fn fn_trace_clean(c: &FnDecl, e: &SExpr) -> bool {
    fn_trace_clean_with(c, &[], e)
}
