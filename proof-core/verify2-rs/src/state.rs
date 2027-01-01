//! Symbolic execution state, value domains, and per-function context for `accord-verify-rust`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_traits::{Signed, ToPrimitive};

use crate::arith::{r_const, r_const_i64, r_const_u64, r_scale, r_sub, r_var, FactList, Int, Row, M64_U64};
use crate::lists::{of_given, Each};
use crate::memory::{number, Area, Piece, Says};
use crate::parser::{ArgKind, DefDecl, Extent, FnDecl, Mode, ProofSection, SExpr};
use crate::table::Table;
use crate::word::{KnownMap, WordTab, WordSum};

pub const X86_REGS: &[&str] = &[
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
];
pub const X86_ARGS: &[&str] = &["rdi", "rsi", "rdx", "rcx", "r8", "r9"];
pub const X86_CALLEE_SAVED: &[&str] = &["rbx", "rbp", "r12", "r13", "r14", "r15"];

// Numbering matches the proof format: `sp` has index 4 (same as x86-64 `rsp`) and `x4` is last. x18 is the platform's
// (AAPCS64, 6.1.1): Apple's systems may change it between any two instructions. So nothing can name it.
pub const ARM_REGS: &[&str] = &[
    "x0", "x1", "x2", "x3", "sp",
    "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "(the platform's x18)", "x19", "x20", "x21", "x22", "x23", "x24",
    "x25", "x26", "x27", "x28", "x29", "x30", "x4",
];
pub const ARM_ARGS: &[&str] = &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"];
pub const ARM_CALLEE_SAVED: &[&str] = &[
    "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29",
];

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SpecVal {
    Row(Row),
    Bool(bool),
    Bit(Row),
    Buf(String),
    Slice(String, Row, Row),
    /// (What a definition is used with is shared: after many rounds one use stands in another, many deep.)
    Call(String, Rc<[SpecVal]>),
    InRun(usize),
    InSlice(usize, Row, Row),
    Put(Rc<SpecVal>, Row, Row),
    MutCall(u128, String, Rc<[SpecVal]>),
    /// The bytes of a list made thing by thing, all of whose things have a value.
    Made(Rc<Each>),
    /// A list written out.
    Items(Vec<SpecVal>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionLen {
    /// So many bytes for each of its elements, whose number this register held at entry.
    Reg(usize, usize),
    Const(usize),
}

impl RegionLen {
    /// The length, by what the registers held at entry.
    pub fn row(self) -> Row {
        match self {
            RegionLen::Reg(r, each) => r_scale(&Int::from(each), &r_var(r)),
            RegionLen::Const(n) => r_const_u64(n as u64),
        }
    }

    /// The length, where it is a number that is written out.
    pub fn fixed(self) -> Option<usize> {
        match self {
            RegionLen::Reg(..) => None,
            RegionLen::Const(n) => Some(n),
        }
    }
}

/// An array that the function may write: its name, the register that held its address at entry, whether the function may read it too, and its length.
pub struct Written {
    pub name: String,
    pub base: usize,
    pub readable: bool,
    pub len: RegionLen,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WVal {
    Int(Int),
    Bool(bool),
    Num(Row),
    Word(WordSum),
    Counter(Row),
    List(Vec<WVal>),
    Run(usize, usize),
    Part(usize, usize, usize),
    Region(usize, RegionLen),
    Span(usize, Row, Row),
    PByte(usize, usize),
    /// A word that is not followed: nothing is known of it but that it is one.
    AWord,
    /// Word `k` of the array whose address was in register `r`, as it was at entry, where it is no term and no number yet.
    PWord(usize, usize),
    /// The bytes of these words, four a word, the lowest first.
    WBytes(Vec<WVal>),
    // Occupies a position in a list but establishes no fact about it.
    Other,
}

impl WVal {
    /// The bytes of the words of these terms. (`Core.WVal.ofIds`)
    pub fn of_ids(ids: &[usize]) -> WVal {
        WVal::WBytes(ids.iter().map(|&i| WVal::Word(WordSum::one(i))).collect())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FlatKey {
    Num(Row),
    Counter(Row),
    Word(WordSum),
    Words(Vec<usize>),
    WBytes(Vec<usize>),
    Span(usize, Row, Row),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlagRel {
    Eq(Row, Row),
    Lt(Row, Row),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KnownBinOp { Or, And, Xor, Mul64 }

/// An operation on bits and its operands: of two numbers; a number divided by 2^n, its quotient and what is left;
/// the low half of a number turned right by n bits; and the low half of the product of two words.
#[derive(Clone, Debug)]
pub enum Made {
    Bin(KnownBinOp, Row, Row),
    Shr(Row, u32),
    Low(Row, u32),
    Rotr(Row, u32),
    Mul(Row, Row),
}

/// What is known to be one of two. A name in it stands for what it stood for where this became known: neither a later store nor a loop changes that.
#[derive(Debug)]
pub struct Choice {
    pub promised: bool,
    pub env: HashMap<String, SpecVal>,
    pub sides: [SExpr; 2],
}

#[derive(Clone, Debug, Default)]
pub struct SymState {
    pub nvars: usize,
    /// So many definitions are opened just now, one inside another.
    pub opened: usize,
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
    /// What stands in memory, the newest first (`memory.rs`).
    pub mem: Vec<Piece>,
    /// Memoized width-indexed snapshot reads `(var, src, off, width)` (`w ∈ {1, 2, 4, 8}`).
    pub spans: Vec<(usize, SpecVal, Row, usize)>,
    pub div_cache: HashMap<(Row, Int), (Row, Row)>,
    /// What an unknown was made of by an operation on bits.
    pub made: HashMap<usize, Made>,
    // Word / SIMD verification state
    pub tab: WordTab,
    pub vec: HashMap<usize, Vec<usize>>,
    pub vec_intact: HashSet<usize>,
    pub word32_vars: HashSet<usize>,
    pub var_to_term: HashMap<usize, usize>,
    /// The unknown that was last known to be the word of a term.
    pub term_to_var: HashMap<usize, usize>,
    pub known_div_rem: HashMap<usize, Row>,
    /// What a use of a definition is known to give: the bytes of these words.
    pub known_calls: KnownMap<FlatKey, Vec<usize>>,
    /// What became known as one of two, the oldest first.
    pub choices: Vec<Rc<Choice>>,
    #[cfg(test)]
    pub trail: crate::claims::Trail,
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

    /// A new unknown from 0 to `most`.
    pub fn fresh_below(&mut self, most: Int) -> Row {
        let v = r_var(self.nvars);
        self.nvars += 1;
        self.facts.push(v.clone());
        self.facts.push(r_sub(&r_const(most), &v));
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

    pub fn fresh_words(&mut self, base: usize, n: usize) {
        for k in 0..n {
            self.word32_vars.insert(base + k);
        }
    }

    /// The unknown `v` is the word of this term.
    pub fn is_word_of(&mut self, v: usize, term: usize) {
        self.word32_vars.insert(v);
        self.var_to_term.insert(v, term);
        self.term_to_var.insert(term, v);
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
    pub callee_saved: Vec<String>,
    pub callee_saved_vec: Vec<usize>,
    pub sp_reg: &'static str,
    pub ret_reg: String,
    pub entry_regs: HashMap<String, Row>,
    pub env: HashMap<String, SpecVal>,
    pub buf_base: HashMap<String, Row>,
    pub buf_len: HashMap<String, Row>,
    pub buf_clean: HashMap<String, bool>,
    pub outs_list: Vec<Written>,
    pub regions_list: Vec<(usize, RegionLen)>,
    pub arg_reg_idx_by_name: HashMap<String, usize>,
    pub align_vars: HashMap<usize, Vec<Int>>,
    pub hidden: HashSet<String>,
    pub result_pass: bool,
    pub has_select: bool,
}

impl<'a> FnCtx<'a> {
    /// A condition on an argument register uses its entry value, even
    /// when its name denotes a buffer in a specification expression.
    pub fn entry_arg(&self, name: &str) -> Option<&Row> {
        self.entry_regs.get(self.reg_names[*self.arg_reg_idx_by_name.get(name)?])
    }

    pub fn cur_sp_off(&self, st: &SymState) -> Option<i64> {
        let d = r_sub(&st.regs[self.sp_reg], &self.entry_regs[self.sp_reg]);
        if d.v.is_empty() {
            use num_traits::ToPrimitive;
            d.c.to_i64()
        } else {
            None
        }
    }

    pub fn trace_clean(&self, e: &SExpr) -> bool {
        fn_trace_clean(self.fn_decl, e)
    }

    /// How many bytes the run number `w` of those given to write has, where that is a number that is written out.
    pub fn out_size(&self, w: usize) -> Option<usize> {
        self.outs_list.get(w)?.len.fixed()
    }

    pub fn mut_val_len(&self, sv: &SpecVal) -> Option<u128> {
        let whole = |n: &Row| number(n).map(|n| if n.is_negative() { 0 } else { n.to_u128().unwrap_or(u128::MAX) });
        match sv {
            SpecVal::Buf(a) => whole(self.buf_len.get(a)?),
            SpecVal::Slice(a, _, len) if self.buf_len.contains_key(a) => whole(len),
            SpecVal::InSlice(w, _, len) if self.outs_list.get(*w).is_some() => whole(len),
            SpecVal::InRun(w) => self.out_size(*w).map(|n| n as u128),
            SpecVal::Put(base, _, _) => self.mut_val_len(base),
            SpecVal::MutCall(n, _, _) => Some(*n),
            SpecVal::Made(list) => Some(list.bytes()),
            _ => None,
        }
    }

    /// Is it an array of so many bytes?
    pub fn has_len(&self, v: &SpecVal, n: usize) -> bool {
        self.mut_val_len(v) == Some(n as u128)
    }

    /// What a contract says of an array of a fixed length that is changed in place it says of parts of it, from one number to another.
    pub fn inout_clauses_ok(&self) -> bool {
        self.outs_list.iter().filter(|o| o.readable).filter_map(|o| Some((&o.name, o.len.fixed()?))).all(|(name, n)| {
            self.fn_decl.ensures.iter().all(|(run, lo, hi, _)| run != name || matches!((sexpr_num(lo), sexpr_num(hi)), (Some(a), Some(b)) if a <= b && b <= n))
        })
    }

    /// What is known of memory at entry: an array given to read and to write holds what the caller put there.
    pub fn entry_mem(&self) -> Vec<Piece> {
        let zero = r_const_i64(0);
        let given = self.outs_list.iter().enumerate().filter(|(_, o)| o.readable);
        given
            .map(|(w, o)| {
                let array = SpecVal::InRun(w);
                let things = of_given(self, &array).map(|list| Says::Made(list, None, zero.clone()));
                let says = std::iter::once(Says::Value(array, zero.clone())).chain(things).collect();
                Piece::new(Area::Out(w), zero.clone(), o.len.row(), says, !self.hidden.contains(&o.name))
            })
            .collect()
    }
}

/// The number that this is, written out.
pub fn sexpr_num(e: &SExpr) -> Option<usize> {
    match e.as_list()? {
        [head, n] if head.as_atom() == Some("num") => n.as_atom()?.parse().ok(),
        _ => None,
    }
}

pub fn sexpr_is_num(e: &SExpr, want: usize) -> bool {
    sexpr_num(e) == Some(want)
}

/// Has this name a value at entry? (An array that is only written has none.)
pub fn fn_env_arg(c: &FnDecl, x: &str) -> bool {
    let named = |x: &str| c.args.iter().find(|a| a.name == x);
    named(x).is_some_and(|a| match &a.kind {
        ArgKind::Number => true,
        ArgKind::Array(mode, Extent::Given(len, _)) => *mode != Mode::Out && named(len).is_some(),
        ArgKind::Array(mode, Extent::Const(_)) => *mode != Mode::Out,
    })
}

pub fn sexpr_all_clean(
    e: &SExpr,
    bound: &[&str],
    call_mode: bool,
    top_ok: &impl Fn(&[&str], &SExpr) -> bool,
    name_ok: &impl Fn(&str) -> bool,
) -> bool {
    if top_ok(bound, e) {
        return true;
    }
    let Some(items) = e.as_list() else {
        return call_mode && e.as_atom() == Some("nil");
    };
    let Some(tag) = items.first().and_then(|x| x.as_atom()) else {
        return false;
    };
    let rec = |sub: &SExpr, b: &[&str]| sexpr_all_clean(sub, b, call_mode, top_ok, name_ok);
    let rec_bind = |x_expr: &SExpr, body: &SExpr| -> bool {
        let Some(x) = x_expr.as_atom() else { return false };
        let mut nb = bound.to_vec();
        nb.push(x);
        rec(body, &nb)
    };
    match tag {
        "num" => call_mode || (items.len() == 2 && items[1].as_atom().is_some()),
        "nil" => call_mode,
        "name" => {
            if !call_mode && items.len() != 2 {
                return false;
            }
            let Some(x) = items.get(1).and_then(|v| v.as_atom()) else { return false };
            bound.contains(&x) || name_ok(x)
        }
        "bin" => items.len() == 4 && rec(&items[2], bound) && rec(&items[3], bound),
        "ifx" | "slice" => {
            items.len() == 4 && rec(&items[1], bound) && rec(&items[2], bound) && rec(&items[3], bound)
        }
        "index" => items.len() == 3 && rec(&items[1], bound) && rec(&items[2], bound),
        "cons" => call_mode && items.len() == 3 && rec(&items[1], bound) && rec(&items[2], bound),
        "call" => items.len() >= 2 && items[2..].iter().all(|a| rec(a, bound)),
        "list" => items[1..].iter().all(|a| rec(a, bound)),
        "let" => items.len() == 4 && rec(&items[2], bound) && rec_bind(&items[1], &items[3]),
        "each" => {
            items.len() == 5
                && rec(&items[3], bound)
                && rec(&items[4], bound)
                && rec_bind(&items[2], &items[1])
        }
        "with" => items.len() >= 2 && items[1..].iter().all(|a| rec(a, bound)),
        _ => false,
    }
}

pub fn fn_trace_clean(c: &FnDecl, e: &SExpr) -> bool {
    sexpr_all_clean(
        e,
        &[],
        false,
        &|b, ex| b.is_empty() && c.trace_exprs.iter().any(|te| te == ex),
        &|x| fn_env_arg(c, x) && !c.hidden.contains(x),
    )
}

pub fn sexpr_names_ok(e: &SExpr, name_ok: &impl Fn(&str) -> bool) -> bool {
    sexpr_all_clean(e, &[], false, &|_, _| false, name_ok)
}

pub fn sexpr_is_assert_ok(e: &SExpr, name_ok: &impl Fn(&str) -> bool) -> bool {
    let Some([tag, op, a, b]) = e.as_list() else {
        return false;
    };
    if tag.as_atom() != Some("bin") {
        return false;
    }
    match op.as_atom() {
        Some("&&") | Some("||") => {
            sexpr_is_assert_ok(a, name_ok) && sexpr_is_assert_ok(b, name_ok)
        }
        Some("==") | Some("<") | Some("<=") | Some(">") | Some(">=") => {
            sexpr_names_ok(a, name_ok) && sexpr_names_ok(b, name_ok)
        }
        _ => false,
    }
}
