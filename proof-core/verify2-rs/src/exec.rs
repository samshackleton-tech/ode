//! Independent executable-mode verifier (`ode-verify2 --exec`) for static Linux ELF64 executables
//! (cross-checking Lean's `proof-core/ExecVerify.lean`, `ExecReader.lean`, and `SoundExec.lean`).

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    parse_int, pow2, r_add, r_const, r_const_i64, r_const_u64, r_neg, r_new, r_refutes_rows_in,
    r_scale, r_sub, r_var, FactList, Int, RefuteStep, Row,
};
use crate::calls::{callee_arg_regs, callee_keeps_set};
use crate::exec_read::{closed_defs, parse_exec_ocl, ExecSpec};
use crate::parser::{
    parse_proof_str, parse_sexpr, parse_statement, ArgKind, FnDecl, SExpr, Statement,
};
use crate::state::{ARM_REGS, X86_REGS};
use crate::table::{parse_row, BindVal, EffExpr, EffStmt, Table};
use crate::verify::verify_statement;

const RSP_IDX: usize = 4;
const LINK_IDX: usize = 30;

fn reg_index_on(arm: bool, name: &str) -> Result<usize, String> {
    let table = if arm { ARM_REGS } else { X86_REGS };
    table
        .iter()
        .position(|&r| r == name)
        .ok_or_else(|| format!("refused: no register `{name}` on {}", if arm { "arm64" } else { "x86-64" }))
}

fn reg_index_any(name: &str) -> Option<usize> {
    X86_REGS
        .iter()
        .position(|&r| r == name)
        .or_else(|| ARM_REGS.iter().position(|&r| r == name))
}

fn reg_of_bind(bind: &HashMap<String, BindVal>, name: &str) -> Option<usize> {
    if let Some(BindVal::Reg(rn)) = bind.get(name) {
        return reg_index_any(rn);
    }
    reg_index_any(name)
}

fn eval_num_expr(bind: &HashMap<String, BindVal>, e: &EffExpr) -> Option<u64> {
    match e {
        EffExpr::Number(n) => Some(*n),
        EffExpr::Name(nm) => match bind.get(nm) {
            Some(BindVal::Num(s)) => {
                let k = parse_int(s).ok()?;
                if k.is_negative() {
                    None
                } else {
                    k.to_u64()
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn eval_signed_num(bind: &HashMap<String, BindVal>, e: &EffExpr) -> Option<Int> {
    match e {
        EffExpr::Number(n) => Some(Int::from(*n)),
        EffExpr::Name(nm) => match bind.get(nm) {
            Some(BindVal::Num(s)) => parse_int(s).ok(),
            _ => None,
        },
        _ => None,
    }
}

fn row_as_const(r: &Row) -> Option<Int> {
    if r.v.is_empty() {
        Some(r.c.clone())
    } else {
        None
    }
}

fn row_sp_base(r: &Row) -> Option<Row> {
    if r.coeff_is_one(0) {
        Some(r_sub(r, &r_var(0)))
    } else {
        None
    }
}

fn row_sp_off(r: &Row) -> Option<i64> {
    let base = row_sp_base(r)?;
    row_as_const(&base)?.to_i64()
}

fn row_bounded(n: usize, r: &Row) -> bool {
    r.max_var() <= n
}

fn subst_row(vals: &HashMap<usize, Row>, r: &Row) -> Row {
    let mut acc = r_const(r.c.clone());
    for (j, coeff) in &r.v {
        if !coeff.is_zero() {
            let vj = vals.get(j).cloned().unwrap_or_else(|| r_var(*j));
            acc = r_add(&acc, &r_scale(coeff, &vj));
        }
    }
    acc
}

fn subst_simple(sub: &HashMap<String, SExpr>, e: &SExpr) -> Option<SExpr> {
    let items = e.as_list()?;
    let head = items.first()?.as_atom()?;
    match head {
        "num" if items.len() == 2 => Some(e.clone()),
        "name" if items.len() == 2 => sub.get(items[1].as_atom()?).cloned(),
        "call" if items.len() >= 2 => {
            let mut out = Vec::with_capacity(items.len());
            out.push(items[0].clone());
            out.push(items[1].clone());
            for a in &items[2..] {
                out.push(subst_simple(sub, a)?);
            }
            Some(SExpr::List(out))
        }
        _ => None,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EFlag {
    Unknown,
    Eq(Row, Row),
    Below(Row, Row),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FrameSpan {
    StdinSlice { off: i64, st: Row, ln: Row },
    SpecBytes { off: i64, sz: usize, ex: SExpr },
}

impl FrameSpan {
    fn bounded(&self, n: usize) -> bool {
        match self {
            FrameSpan::StdinSlice { st, ln, .. } => row_bounded(n, st) && row_bounded(n, ln),
            FrameSpan::SpecBytes { .. } => true,
        }
    }
    fn above(&self, lo: i64) -> bool {
        match self {
            FrameSpan::StdinSlice { off, .. } | FrameSpan::SpecBytes { off, .. } => lo <= *off,
        }
    }
    fn overlaps_const(&self, lo: i64, hi: i64) -> bool {
        match self {
            FrameSpan::SpecBytes { off, sz, .. } => !(*off + (*sz as i64) <= lo || hi <= *off),
            FrameSpan::StdinSlice { .. } => true,
        }
    }
    fn subst(&self, vals: &HashMap<usize, Row>) -> FrameSpan {
        match self {
            FrameSpan::StdinSlice { off, st, ln } => FrameSpan::StdinSlice {
                off: *off,
                st: subst_row(vals, st),
                ln: subst_row(vals, ln),
            },
            FrameSpan::SpecBytes { off, sz, ex } => FrameSpan::SpecBytes {
                off: *off,
                sz: *sz,
                ex: ex.clone(),
            },
        }
    }
}

#[derive(Clone, Debug)]
struct ESym {
    regs: HashMap<usize, Row>,
    nvars: usize,
    facts: FactList,
    zf: EFlag,
    cf: EFlag,
    sp_off: i64,
    failed: bool,
    stdin_pos: Row,
    stdin_eof: bool,
    stdout_run: Option<(SExpr, usize, Row)>,
    spans: Vec<FrameSpan>,
}

impl ESym {
    fn sent_row(&self) -> Row {
        match &self.stdout_run {
            None => r_const_i64(0),
            Some((_, _, r)) => r.clone(),
        }
    }
}

#[derive(Clone, Debug)]
struct ExecPlace {
    pc: u64,
    nvars: usize,
    sp_off: i64,
    failed: bool,
    stdin_eof: bool,
    keep: Vec<usize>,
    loop_vars: Vec<(usize, usize)>,
    facts: Vec<Row>,
    stdin_pos: Row,
    stdout_run: Option<(SExpr, usize, Row)>,
    spans: Vec<FrameSpan>,
    decreases: Row,
}

#[derive(Clone, Debug)]
enum EItem {
    Refute(Vec<Row>, Vec<RefuteStep>),
    Live,
    Dead(Vec<Row>, Vec<RefuteStep>),
}

#[derive(Clone, Debug)]
struct ExecProof {
    places: Vec<ExecPlace>,
    items: Vec<EItem>,
}

struct EStream<'a> {
    items: &'a [EItem],
    pos: usize,
}

impl<'a> EStream<'a> {
    fn pop(&mut self) -> Result<&'a EItem, String> {
        let item = self
            .items
            .get(self.pos)
            .ok_or_else(|| "exec-verify: proof ended early".to_string())?;
        self.pos += 1;
        Ok(item)
    }
}

fn ev_entail(facts: &FactList, goal: &Row, stream: &mut EStream<'_>) -> Result<(), String> {
    if goal.v.is_empty() && !goal.c.is_negative() {
        return Ok(());
    }
    if facts.contains_exact(goal) {
        return Ok(());
    }
    match stream.pop()? {
        EItem::Refute(starts, steps) => {
            if r_refutes_rows_in(facts, &[r_neg(goal)], starts, steps) {
                Ok(())
            } else {
                Err("exec-verify: arithmetic refutation failed".to_string())
            }
        }
        other => Err(format!("exec-verify: expected arithmetic refutation, got {other:?}")),
    }
}

fn ev_entail_eq(facts: &FactList, a: &Row, b: &Row, stream: &mut EStream<'_>) -> Result<(), String> {
    ev_entail(facts, &r_sub(a, b), stream)?;
    ev_entail(facts, &r_sub(b, a), stream)
}

fn sys_nr_reg(arm: bool) -> usize { if arm { 8 } else { 0 } }
fn sys_arg0(arm: bool) -> usize { if arm { 0 } else { 7 } }
fn sys_arg1(arm: bool) -> usize { if arm { 1 } else { 6 } }
fn sys_arg2(_arm: bool) -> usize { 2 }
fn sys_ret_reg(_arm: bool) -> usize { 0 }
fn sys_read_nr(arm: bool) -> i64 { if arm { 63 } else { 0 } }
fn sys_write_nr(arm: bool) -> i64 { if arm { 64 } else { 1 } }
fn sys_exit_group_nr(arm: bool) -> i64 { if arm { 94 } else { 231 } }

fn step_value(
    bind: &HashMap<String, BindVal>,
    s: &ESym,
    e: &EffExpr,
    stream: &mut EStream<'_>,
) -> Result<(Option<Row>, EFlag), String> {
    let m64_minus_1 = pow2(64) - Int::one();
    match e {
        EffExpr::Number(n) => Ok((Some(r_const_u64(*n)), EFlag::Unknown)),
        EffExpr::Name(nm) => {
            if let Some(k) = eval_num_expr(bind, e) {
                return Ok((Some(r_const_u64(k)), EFlag::Unknown));
            }
            if let Some(r) = reg_of_bind(bind, nm) {
                return Ok((s.regs.get(&r).cloned(), EFlag::Unknown));
            }
            Err(format!("exec-verify: unknown name `{nm}` in `_start`"))
        }
        EffExpr::Call(f, args) => match f.as_str() {
            "add64" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad add64 arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => {
                        let sum = r_add(&a, &b);
                        ev_entail(&s.facts, &sum, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(m64_minus_1), &sum), stream)?;
                        Ok((Some(sum), EFlag::Unknown))
                    }
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            "sub64" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad sub64 arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => {
                        let diff = r_sub(&a, &b);
                        ev_entail(&s.facts, &diff, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(m64_minus_1), &diff), stream)?;
                        Ok((Some(diff), EFlag::Unknown))
                    }
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            "low32" => {
                if args.len() != 1 {
                    return Err("exec-verify: bad low32 arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                match ra {
                    Some(a) => {
                        let w32_m1 = pow2(32) - Int::one();
                        ev_entail(&s.facts, &a, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(w32_m1), &a), stream)?;
                        Ok((Some(a), EFlag::Unknown))
                    }
                    None => Ok((None, EFlag::Unknown)),
                }
            }
            "at" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad `at` arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let Some(d) = eval_signed_num(bind, &args[1]) else {
                    return Err("exec-verify: invalid `at` displacement".to_string());
                };
                match ra {
                    Some(a) => {
                        let sum = r_add(&a, &r_const(d));
                        ev_entail(&s.facts, &sum, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(m64_minus_1), &sum), stream)?;
                        Ok((Some(sum), EFlag::Unknown))
                    }
                    None => Ok((None, EFlag::Unknown)),
                }
            }
            "equal" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad equal arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => Ok((None, EFlag::Eq(a, b))),
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            "below" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad below arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => Ok((None, EFlag::Below(a, b))),
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            _ => Err(format!("exec-verify: unsupported call `{f}` in `_start`")),
        },
        EffExpr::Lane(_, _) => Err("exec-verify: vector lane unsupported in `_start`".to_string()),
    }
}

fn is_unknown_expr(e: &EffExpr) -> bool {
    matches!(e, EffExpr::Name(s) if s == "unknown")
}

fn step_stmt(
    spec: &ExecSpec,
    bind: &HashMap<String, BindVal>,
    s: &mut ESym,
    st: &EffStmt,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    match st {
        EffStmt::Nothing => Ok(()),
        EffStmt::Set(EffExpr::Name(dst), v) => {
            let (vr, vf) = if is_unknown_expr(v) {
                (None, EFlag::Unknown)
            } else {
                step_value(bind, s, v, stream)?
            };
            if dst == "zf" {
                s.zf = vf;
                return Ok(());
            }
            if dst == "cf" {
                s.cf = vf;
                return Ok(());
            }
            let Some(r) = reg_of_bind(bind, dst) else {
                return Err(format!("exec-verify: unknown destination register `{dst}`"));
            };
            if r == RSP_IDX {
                let row = vr.ok_or_else(|| "exec-verify: stack pointer set to unknown value".to_string())?;
                let off = row_sp_off(&row)
                    .ok_or_else(|| "exec-verify: stack pointer must remain at a constant offset from entry sp".to_string())?;
                if -spec.stack <= off && off <= 0 {
                    s.regs.insert(RSP_IDX, row);
                    s.sp_off = off;
                    Ok(())
                } else {
                    Err(format!("exec-verify: stack pointer offset {off} outside [-{}, 0]", spec.stack))
                }
            } else {
                match vr {
                    Some(row) => {
                        s.regs.insert(r, row);
                    }
                    None => {
                        s.regs.remove(&r);
                    }
                }
                Ok(())
            }
        }
        other => Err(format!("exec-verify: unsupported statement `{other:?}` in `_start`")),
    }
}

fn cond_cases(s: &ESym, flag: &str, want: bool) -> Option<(Vec<Vec<Row>>, Vec<Vec<Row>>)> {
    let base = match flag {
        "zf" => match &s.zf {
            EFlag::Eq(a, b) => Some((
                vec![vec![r_sub(a, b), r_sub(b, a)]],
                vec![
                    vec![r_sub(&r_sub(b, a), &r_const_i64(1))],
                    vec![r_sub(&r_sub(a, b), &r_const_i64(1))],
                ],
            )),
            _ => None,
        },
        "cf" => match &s.cf {
            EFlag::Below(a, b) => Some((
                vec![vec![r_sub(&r_sub(b, a), &r_const_i64(1))]],
                vec![vec![r_sub(a, b)]],
            )),
            _ => None,
        },
        "hi" => match (&s.zf, &s.cf) {
            (EFlag::Eq(a, b), EFlag::Below(a2, b2)) if a == a2 && b == b2 => Some((
                vec![vec![r_sub(&r_sub(a, b), &r_const_i64(1))]],
                vec![vec![r_sub(b, a)]],
            )),
            _ => None,
        },
        _ => None,
    }?;
    Some(if want { base } else { (base.1, base.0) })
}

fn parse_const_size(s: &str) -> Result<usize, String> {
    s.parse::<usize>()
        .map_err(|_| format!("exec-verify: non-constant buffer size `{s}`"))
}

fn callee_reg_of(c: &FnDecl, arg_regs: &[usize], name: &str) -> Option<usize> {
    for (a, &r) in c.args.iter().zip(arg_regs.iter()) {
        if a.name == name {
            return Some(r);
        }
    }
    None
}

fn step_call(
    table: &Table,
    spec: &ExecSpec,
    s: &ESym,
    link_reg: &Option<String>,
    c: &FnDecl,
    stream: &mut EStream<'_>,
) -> Result<ESym, String> {
    let c_arm = c.machine == "arm64";
    if c_arm != spec.arm64 {
        return Err("exec-verify: callee architecture mismatch".to_string());
    }
    let want_link = if spec.arm64 { Some(LINK_IDX) } else { None };
    let got_link = match link_reg {
        None => None,
        Some(r) => Some(reg_index_any(r).ok_or_else(|| format!("exec-verify: bad link reg `{r}`"))?),
    };
    if got_link != want_link {
        return Err("exec-verify: call instruction ABI mismatch".to_string());
    }
    if !c
        .needs
        .iter()
        .all(|w| spec.needs.iter().any(|h| table.covers(h, w)))
    {
        return Err("exec-verify: callee requires CPU feature not declared in executable `needs(...)`".to_string());
    }
    let distinct_args = {
        let mut seen = HashSet::new();
        c.args.iter().all(|a| seen.insert(a.name.as_str()))
    };
    let bounds_on_nums = c.below.iter().all(|(x, _)| {
        c.args
            .iter()
            .any(|a| a.name == *x && matches!(a.kind, ArgKind::Number))
    });
    let res_disj = match &c.result {
        None => true,
        Some(rn) => !c.args.iter().any(|a| a.name == *rn),
    };
    let has_inouts = c.args.iter().any(|a| matches!(a.kind, ArgKind::Inout(_)));
    let has_val_arr = c.args.iter().any(|a| matches!(a.kind, ArgKind::ValArray { .. }));
    if !(c.needsif.is_empty()
        && c.lanes.is_empty()
        && !has_val_arr
        && c.mbounds.is_empty()
        && c.reg_bounds.is_empty()
        && c.linpre.is_empty()
        && c.atleast.is_empty()
        && c.stackbits.is_none()
        && c.stacklin.is_none()
        && !has_inouts
        && distinct_args
        && bounds_on_nums
        && res_disj)
    {
        return Err("exec-verify: callee uses contract clause not yet supported in `_start` call".to_string());
    }
    let arg_reg_names = callee_arg_regs(c_arm, c);
    let arg_regs: Vec<usize> = arg_reg_names
        .iter()
        .map(|rn| reg_index_on(c_arm, rn))
        .collect::<Result<Vec<_>, _>>()?;
    for (ax, al_big) in &c.aligns {
        let al = al_big
            .to_i64()
            .ok_or_else(|| "exec-verify: callee alignment requirement not met by stack offset".to_string())?;
        if al <= 0 || 16 % al != 0 {
            return Err("exec-verify: callee alignment requirement not met by stack offset".to_string());
        }
        if let Some(pos) = c.args.iter().position(|a| a.name == *ax) {
            let r = arg_regs[pos];
            let off = s
                .regs
                .get(&r)
                .and_then(row_sp_off)
                .ok_or_else(|| "exec-verify: callee alignment requirement not met by stack offset".to_string())?;
            if off % al != 0 {
                return Err("exec-verify: callee alignment requirement not met by stack offset".to_string());
            }
        }
    }
    let keeps_names = callee_keeps_set(c_arm, c);
    let keeps_set: HashSet<usize> = keeps_names
        .iter()
        .map(|rn| reg_index_on(c_arm, rn))
        .collect::<Result<HashSet<_>, _>>()?;
    if arg_regs.contains(&RSP_IDX) || (spec.arm64 && arg_regs.contains(&LINK_IDX)) {
        return Err("exec-verify: callee argument overlaps RSP or LINK".to_string());
    }
    if keeps_set.contains(&RSP_IDX) || (spec.arm64 && keeps_set.contains(&LINK_IDX)) {
        return Err("exec-verify: callee keeps contains RSP or LINK".to_string());
    }
    if s.sp_off % 16 != 0 {
        return Err("exec-verify: stack pointer must be 16-byte aligned at call site".to_string());
    }
    let slot: i64 = if c_arm { 0 } else { 8 };
    if -spec.stack > s.sp_off - slot - c.stack {
        return Err("exec-verify: insufficient executable stack budget for callee".to_string());
    }
    if c.args.len() > arg_regs.len() {
        return Err("exec-verify: callee arity mismatch".to_string());
    }
    let mut sub: HashMap<String, SExpr> = HashMap::new();
    let mut sub_w: HashMap<String, SExpr> = HashMap::new();
    let mut outs: Vec<(String, i64, usize)> = Vec::new();
    let mut reads: Vec<(i64, Row)> = Vec::new();
    let mut all_b: HashMap<String, (i64, Row)> = HashMap::new();
    let m64_m1 = pow2(64) - Int::one();
    for (arg, &r) in c.args.iter().zip(arg_regs.iter()) {
        match &arg.kind {
            ArgKind::Out(ns) => {
                let n = parse_const_size(ns)?;
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee `&out` arg `{}` register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee `&out` arg `{}` not at constant stack offset", arg.name))?;
                if !(s.sp_off <= off && off + (n as i64) <= 0) {
                    return Err(format!("exec-verify: callee `&out` arg `{}` outside active stack frame", arg.name));
                }
                outs.push((arg.name.clone(), off, n));
                all_b.insert(arg.name.clone(), (off, r_const_u64(n as u64)));
            }
            ArgKind::Bytes(len_nm) => {
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee slice `{}` register unknown", arg.name))?;
                let lr = callee_reg_of(c, &arg_regs, len_nm).ok_or_else(|| format!("exec-verify: callee slice `{}` length register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee slice `{}` address unknown", arg.name))?;
                let lrow = s.regs.get(&lr).ok_or_else(|| format!("exec-verify: callee slice `{}` length unknown", arg.name))?;
                if s.sp_off > off {
                    return Err(format!("exec-verify: callee slice `{}` below active sp", arg.name));
                }
                ev_entail(&s.facts, lrow, stream)?;
                ev_entail(&s.facts, &r_sub(&r_const_i64(-off), lrow), stream)?;
                let matched = s.spans.iter().any(|sp| match sp {
                    FrameSpan::StdinSlice { off: so, st, ln } => *so == off && *st == r_const_i64(0) && ln == lrow,
                    _ => false,
                });
                if !matched {
                    return Err(format!("exec-verify: callee slice `{}` has no matching stdinSlice span", arg.name));
                }
                ev_entail_eq(&s.facts, lrow, &r_var(1), stream)?;
                let stdin_ex = SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom("stdin".to_string())]);
                sub.insert(arg.name.clone(), stdin_ex.clone());
                sub_w.insert(arg.name.clone(), stdin_ex);
                reads.push((off, lrow.clone()));
                all_b.insert(arg.name.clone(), (off, lrow.clone()));
            }
            ArgKind::BytesConst(n) => {
                let n = *n;
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` not at constant stack offset", arg.name))?;
                if !(s.sp_off <= off && off + (n as i64) <= 0) {
                    return Err(format!("exec-verify: callee fixed arg `{}` outside active stack frame", arg.name));
                }
                let ex = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::SpecBytes { off: so, sz, ex } if *so == off && *sz == n => Some(ex.clone()),
                    _ => None,
                }).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` has no matching specBytes span", arg.name))?;
                sub.insert(arg.name.clone(), ex.clone());
                sub_w.insert(arg.name.clone(), ex);
                reads.push((off, r_const_u64(n as u64)));
                all_b.insert(arg.name.clone(), (off, r_const_u64(n as u64)));
            }
            ArgKind::Fixed(ns) => {
                let n = parse_const_size(ns)?;
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` not at constant stack offset", arg.name))?;
                if !(s.sp_off <= off && off + (n as i64) <= 0) {
                    return Err(format!("exec-verify: callee fixed arg `{}` outside active stack frame", arg.name));
                }
                let ex = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::SpecBytes { off: so, sz, ex } if *so == off && *sz == n => Some(ex.clone()),
                    _ => None,
                }).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` has no matching specBytes span", arg.name))?;
                sub_w.insert(arg.name.clone(), ex);
                reads.push((off, r_const_u64(n as u64)));
                all_b.insert(arg.name.clone(), (off, r_const_u64(n as u64)));
            }
            ArgKind::Number => {
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee number arg `{}` register unknown", arg.name))?;
                ev_entail(&s.facts, rv, stream)?;
                ev_entail(&s.facts, &r_sub(&r_const(m64_m1.clone()), rv), stream)?;
                for (bx, bd) in &c.below {
                    if *bx == arg.name {
                        ev_entail(&s.facts, &r_sub(&r_const(bd - Int::one()), rv), stream)?;
                    }
                }
            }
            _ => return Err("exec-verify: unsupported callee parameter kind".to_string()),
        }
    }
    outs.reverse();
    reads.reverse();
    for i in 0..outs.len() {
        let (_, o1, n1) = outs[i];
        for &(_, o2, n2) in &outs[i + 1..] {
            if !(o1 + (n1 as i64) <= o2 || o2 + (n2 as i64) <= o1) {
                return Err("exec-verify: callee output buffers overlap".to_string());
            }
        }
    }
    for &(_, oo, on) in &outs {
        for (ro, rlen) in &reads {
            if oo + (on as i64) > *ro {
                ev_entail(&s.facts, &r_sub(&r_const_i64(oo - *ro), rlen), stream)?;
            }
        }
    }
    for (x, y, l) in &c.disjoint {
        if *l != Int::one() {
            return Err("exec-verify: callee `disjoint` granularity other than 1 not supported".to_string());
        }
        let Some((ox, lx)) = all_b.get(x) else {
            return Err(format!("exec-verify: callee `disjoint` references unknown buffer `{x}`"));
        };
        let Some((oy, ly)) = all_b.get(y) else {
            return Err(format!("exec-verify: callee `disjoint` references unknown buffer `{y}`"));
        };
        if ox <= oy {
            ev_entail(&s.facts, &r_sub(&r_const_i64(*oy - *ox), lx), stream)?;
        } else {
            ev_entail(&s.facts, &r_sub(&r_const_i64(*ox - *oy), ly), stream)?;
        }
    }
    if outs.len() != 1 {
        return Err("exec-verify: callee must have exactly one `&out` buffer".to_string());
    }
    let (out_nm, out_off, out_sz) = &outs[0];
    let ex_new = if c.ensures.len() == 1 && c.ensuresw.is_empty() {
        let (run, lo, hi, val) = &c.ensures[0];
        let want_lo = SExpr::List(vec![SExpr::Atom("num".to_string()), SExpr::Atom("0".to_string())]);
        let want_hi = SExpr::List(vec![SExpr::Atom("num".to_string()), SExpr::Atom(out_sz.to_string())]);
        if run != out_nm || *lo != want_lo || *hi != want_hi {
            return Err("exec-verify: callee `ensures` does not cover full output buffer".to_string());
        }
        subst_simple(&sub, val).ok_or_else(|| "exec-verify: cannot substitute callee `ensures` expression".to_string())?
    } else if c.ensures.is_empty() && c.ensuresw.len() == 1 {
        let (run, part, val) = &c.ensuresw[0];
        if run != out_nm || part.is_some() {
            return Err("exec-verify: callee `ensuresW` must cover whole output buffer".to_string());
        }
        subst_simple(&sub_w, val).ok_or_else(|| "exec-verify: cannot substitute callee `ensuresW` expression".to_string())?
    } else {
        return Err("exec-verify: callee must have one matching `ensures`/`ensuresW`".to_string());
    };
    let mut new_spans = vec![FrameSpan::SpecBytes {
        off: *out_off,
        sz: *out_sz,
        ex: ex_new,
    }];
    for sp in &s.spans {
        if sp.above(s.sp_off) && !sp.overlaps_const(*out_off, *out_off + (*out_sz as i64)) {
            new_spans.push(sp.clone());
        }
    }
    let kept_regs = s
        .regs
        .iter()
        .filter(|&(r, _)| *r == RSP_IDX || keeps_set.contains(r))
        .map(|(r, v)| (*r, v.clone()))
        .collect();
    Ok(ESym {
        regs: kept_regs,
        nvars: s.nvars,
        facts: s.facts.clone(),
        zf: EFlag::Unknown,
        cf: EFlag::Unknown,
        sp_off: s.sp_off,
        failed: s.failed,
        stdin_pos: s.stdin_pos.clone(),
        stdin_eof: s.stdin_eof,
        stdout_run: s.stdout_run.clone(),
        spans: new_spans,
    })
}

fn after_sys_sym(arm: bool, mut s: ESym, ret_row: Row) -> ESym {
    s.regs.insert(sys_ret_reg(arm), ret_row);
    if !arm {
        s.regs.remove(&1);
        s.regs.remove(&11);
    }
    s.zf = EFlag::Unknown;
    s.cf = EFlag::Unknown;
    s
}

fn step_syscall(spec: &ExecSpec, s: &ESym, stream: &mut EStream<'_>) -> Result<Vec<ESym>, String> {
    let arm = spec.arm64;
    let nr = s
        .regs
        .get(&sys_nr_reg(arm))
        .and_then(row_as_const)
        .and_then(|k| k.to_i64())
        .ok_or_else(|| "exec-verify: syscall number is not a known constant".to_string())?;
    let m64 = pow2(64);
    if nr == sys_exit_group_nr(arm) {
        let code_row = s
            .regs
            .get(&sys_arg0(arm))
            .ok_or_else(|| "exec-verify: exit_group status register unknown".to_string())?;
        if s.failed {
            ev_entail(&s.facts, &r_sub(code_row, &r_const_i64(1)), stream)?;
            ev_entail(&s.facts, &r_sub(&r_const_i64(255), code_row), stream)?;
            Ok(Vec::new())
        } else {
            ev_entail_eq(&s.facts, code_row, &r_const_i64(0), stream)?;
            ev_entail_eq(&s.facts, &s.stdin_pos, &r_var(1), stream)?;
            match &s.stdout_run {
                Some((ex, sz, sent)) => {
                    if *ex == spec.out_expr {
                        ev_entail_eq(&s.facts, sent, &r_const_u64(*sz as u64), stream)?;
                        Ok(Vec::new())
                    } else {
                        Err("exec-verify: stdout expression at exit_group(0) does not match Carol's contract".to_string())
                    }
                }
                None => Err("exec-verify: stdout is empty at exit_group(0)".to_string()),
            }
        }
    } else if nr == sys_read_nr(arm) {
        let fd = s.regs.get(&sys_arg0(arm)).and_then(row_as_const);
        let (Some(buf_row), Some(len_row)) = (s.regs.get(&sys_arg1(arm)), s.regs.get(&sys_arg2(arm))) else {
            return Err("exec-verify: `read` must target fd 0 with known buffer and length".to_string());
        };
        if fd != Some(Int::zero()) {
            return Err("exec-verify: `read` must target fd 0".to_string());
        }
        let rel_buf = row_sp_base(buf_row)
            .ok_or_else(|| "exec-verify: read buffer is not relative to initial sp".to_string())?;
        ev_entail(&s.facts, &r_add(&rel_buf, &r_const_i64(spec.stack)), stream)?;
        ev_entail(&s.facts, &r_sub(len_row, &r_const_i64(1)), stream)?;
        ev_entail(&s.facts, &r_sub(&r_const_i64(0), &r_add(&rel_buf, len_row)), stream)?;
        let prev_slice = s.spans.iter().find_map(|sp| match sp {
            FrameSpan::StdinSlice { off, st, ln }
                if rel_buf == r_add(&r_const_i64(*off), ln) && r_add(st, ln) == s.stdin_pos =>
            {
                Some((*off, st.clone(), ln.clone()))
            }
            _ => None,
        });
        let mut s_eof = s.clone();
        s_eof.facts.push(r_sub(&s.stdin_pos, &r_var(1)));
        s_eof.facts.push(r_sub(&r_var(1), &s.stdin_pos));
        s_eof.stdin_eof = true;
        let s_eof = after_sys_sym(arm, s_eof, r_const_i64(0));

        let k_var = r_var(s.nvars);
        let new_spans = match prev_slice {
            Some((off, st, ln)) => vec![FrameSpan::StdinSlice { off, st, ln: r_add(&ln, &k_var) }],
            None => match row_as_const(&rel_buf).and_then(|k| k.to_i64()) {
                Some(off) => vec![FrameSpan::StdinSlice { off, st: s.stdin_pos.clone(), ln: k_var.clone() }],
                None => Vec::new(),
            },
        };
        let mut s_read = s.clone();
        s_read.nvars = s.nvars + 1;
        s_read.facts.push(r_sub(&r_sub(&r_var(1), &s.stdin_pos), &k_var));
        s_read.facts.push(r_sub(len_row, &k_var));
        s_read.facts.push(r_sub(&k_var, &r_const_i64(1)));
        s_read.stdin_pos = r_add(&s.stdin_pos, &k_var);
        s_read.spans = new_spans;
        let s_read = after_sys_sym(arm, s_read, k_var);

        let e_var = r_var(s.nvars);
        let mut s_err = s.clone();
        s_err.nvars = s.nvars + 1;
        s_err.facts.push(r_sub(&r_const(&m64 - Int::one()), &e_var));
        s_err.facts.push(r_sub(&e_var, &r_const(&m64 - Int::from(4095u64))));
        s_err.failed = true;
        s_err.spans.clear();
        let s_err = after_sys_sym(arm, s_err, e_var);
        Ok(vec![s_eof, s_read, s_err])
    } else if nr == sys_write_nr(arm) {
        let fd = s.regs.get(&sys_arg0(arm)).and_then(row_as_const);
        let (Some(buf_row), Some(len_row)) = (s.regs.get(&sys_arg1(arm)), s.regs.get(&sys_arg2(arm))) else {
            return Err("exec-verify: `write` must target fd 1 with known buffer and length".to_string());
        };
        if fd != Some(Int::one()) {
            return Err("exec-verify: `write` must target fd 1".to_string());
        }
        let rel_buf = row_sp_base(buf_row)
            .ok_or_else(|| "exec-verify: write buffer is not relative to initial sp".to_string())?;
        ev_entail(&s.facts, &r_add(&rel_buf, &r_const_i64(spec.stack)), stream)?;
        ev_entail(&s.facts, &r_sub(len_row, &r_const_i64(1)), stream)?;
        ev_entail(&s.facts, &r_sub(&r_const_i64(0), &r_add(&rel_buf, len_row)), stream)?;
        let sent_row = s.sent_row();
        let (ex, sz) = s
            .spans
            .iter()
            .find_map(|sp| match sp {
                FrameSpan::SpecBytes { off, sz, ex } => {
                    let ok_ex = match &s.stdout_run {
                        None => true,
                        Some((e0, sz0, _)) => e0 == ex && sz0 == sz,
                    };
                    if ok_ex && rel_buf == r_add(&r_const_i64(*off), &sent_row) {
                        Some((ex.clone(), *sz))
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .ok_or_else(|| "exec-verify: write buffer does not match expected stdout specBytes prefix".to_string())?;
        ev_entail(&s.facts, &sent_row, stream)?;
        ev_entail(&s.facts, &r_sub(&r_const_u64(sz as u64), &r_add(&sent_row, len_row)), stream)?;
        let k_var = r_var(s.nvars);
        let mut s_wrote = s.clone();
        s_wrote.nvars = s.nvars + 1;
        s_wrote.facts.push(r_sub(len_row, &k_var));
        s_wrote.facts.push(r_sub(&k_var, &r_const_i64(1)));
        s_wrote.stdout_run = Some((ex, sz, r_add(&sent_row, &k_var)));
        let s_wrote = after_sys_sym(arm, s_wrote, k_var);

        let e_var = r_var(s.nvars);
        let mut s_err = s.clone();
        s_err.nvars = s.nvars + 1;
        s_err.facts.push(r_sub(&r_const(&m64 - Int::one()), &e_var));
        s_err.facts.push(r_sub(&e_var, &r_const(&m64 - Int::from(4095u64))));
        s_err.failed = true;
        let s_err = after_sys_sym(arm, s_err, e_var);
        Ok(vec![s_wrote, s_err])
    } else {
        Err(format!("exec-verify: forbidden Linux syscall number {nr}"))
    }
}

fn all_distinct_usize(xs: &[usize]) -> bool {
    let mut s = HashSet::new();
    xs.iter().all(|&x| s.insert(x))
}

fn place_valid(spec: &ExecSpec, pl: &ExecPlace) -> bool {
    2 <= pl.nvars
        && -spec.stack <= pl.sp_off
        && pl.sp_off <= 0
        && pl.keep.contains(&RSP_IDX)
        && all_distinct_usize(&pl.keep)
        && pl
            .loop_vars
            .iter()
            .all(|&(r, v)| !pl.keep.contains(&r) && 2 <= v && v < pl.nvars)
        && all_distinct_usize(&pl.loop_vars.iter().map(|&(_, v)| v).collect::<Vec<_>>())
        && all_distinct_usize(&pl.loop_vars.iter().map(|&(r, _)| r).collect::<Vec<_>>())
        && pl.facts.iter().all(|f| row_bounded(pl.nvars, f))
        && row_bounded(pl.nvars, &pl.stdin_pos)
        && row_bounded(pl.nvars, &pl.decreases)
        && pl.spans.iter().all(|sp| sp.bounded(pl.nvars))
        && match &pl.stdout_run {
            None => true,
            Some((_, _, r)) => row_bounded(pl.nvars, r),
        }
}

fn check_place_arrival(
    spec: &ExecSpec,
    first: &ESym,
    pl: &ExecPlace,
    s: &ESym,
    prev_dec: Option<&Row>,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    if s.sp_off != pl.sp_off {
        return Err("exec-verify: stack offset mismatch at loop place".to_string());
    }
    if s.failed != pl.failed {
        return Err("exec-verify: I/O failed flag mismatch at loop place".to_string());
    }
    if s.stdin_eof != pl.stdin_eof {
        return Err("exec-verify: stdinEof flag mismatch at loop place".to_string());
    }
    for &r in &pl.keep {
        let (Some(v0), Some(v1)) = (first.regs.get(&r), s.regs.get(&r)) else {
            return Err(format!("exec-verify: kept register {r} unknown at loop place"));
        };
        ev_entail_eq(&s.facts, v1, v0, stream)?;
    }
    let m64_m1 = pow2(64) - Int::one();
    let mut vals: HashMap<usize, Row> = HashMap::new();
    vals.insert(0, r_var(0));
    vals.insert(1, r_var(1));
    for &(r, vid) in &pl.loop_vars {
        let rv = s
            .regs
            .get(&r)
            .ok_or_else(|| format!("exec-verify: loop variable register {r} unknown at loop place"))?;
        ev_entail(&s.facts, rv, stream)?;
        ev_entail(&s.facts, &r_sub(&r_const(m64_m1.clone()), rv), stream)?;
        vals.insert(vid, rv.clone());
    }
    for f in &pl.facts {
        ev_entail(&s.facts, &subst_row(&vals, f), stream)?;
    }
    ev_entail_eq(&s.facts, &s.stdin_pos, &subst_row(&vals, &pl.stdin_pos), stream)?;
    match (&pl.stdout_run, &s.stdout_run) {
        (None, None) => {}
        (Some((pe, psz, pr)), Some((se, ssz, sr))) => {
            if pe == se && psz == ssz {
                ev_entail_eq(&s.facts, sr, &subst_row(&vals, pr), stream)?;
            } else {
                return Err("exec-verify: stdoutRun mismatch at loop place".to_string());
            }
        }
        (Some((pe, psz, pr)), None) => {
            let has_shape = s.spans.iter().any(|sp| match sp {
                FrameSpan::SpecBytes { sz, ex, .. } => sz == psz && ex == pe,
                _ => false,
            });
            if !has_shape {
                return Err("exec-verify: missing specBytes witness for empty stdoutRun at loop place".to_string());
            }
            ev_entail_eq(&s.facts, &subst_row(&vals, pr), &r_const_i64(0), stream)?;
        }
        (None, Some(_)) => return Err("exec-verify: stdoutRun presence mismatch at loop place".to_string()),
    }
    for psp in &pl.spans {
        match psp.subst(&vals) {
            FrameSpan::SpecBytes { off, sz, ex } => {
                let ok = s.spans.iter().any(|sp| match sp {
                    FrameSpan::SpecBytes { off: o, sz: s0, ex: e0 } => *o == off && *s0 == sz && *e0 == ex,
                    _ => false,
                });
                if !ok {
                    return Err("exec-verify: missing specBytes span at loop place".to_string());
                }
            }
            FrameSpan::StdinSlice { off, st, ln } => {
                let found = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::StdinSlice { off: o, st: s0, ln: l0 } if *o == off => Some((s0.clone(), l0.clone())),
                    _ => None,
                });
                match found {
                    Some((st0, ln0)) => {
                        ev_entail_eq(&s.facts, &st0, &st, stream)?;
                        ev_entail_eq(&s.facts, &ln0, &ln, stream)?;
                    }
                    None => {
                        if -spec.stack <= off && off <= 0 {
                            ev_entail(&s.facts, &st, stream)?;
                            ev_entail(&s.facts, &r_sub(&r_var(1), &st), stream)?;
                            ev_entail_eq(&s.facts, &ln, &r_const_i64(0), stream)?;
                        } else {
                            return Err("exec-verify: missing stdinSlice span at loop place".to_string());
                        }
                    }
                }
            }
        }
    }
    let dec_now = subst_row(&vals, &pl.decreases);
    ev_entail(&s.facts, &dec_now, stream)?;
    if let Some(d0) = prev_dec {
        ev_entail(&s.facts, &r_sub(&r_sub(d0, &dec_now), &r_const_i64(1)), stream)?;
    }
    Ok(())
}

fn base_facts_list(spec: &ExecSpec) -> Vec<Row> {
    let m64_m1 = pow2(64) - Int::one();
    let mut fs = vec![
        r_sub(&r_var(0), &r_const_i64(spec.stack)),
        r_sub(&r_const(m64_m1), &r_var(0)),
        r_var(1),
    ];
    if let Some(m) = spec.max_stdin {
        fs.push(r_sub(&r_const_u64(m), &r_var(1)));
    }
    fs
}

fn abstract_at_place(spec: &ExecSpec, first: &ESym, pl: &ExecPlace) -> ESym {
    let mut regs = HashMap::new();
    for &r in &pl.keep {
        if let Some(rv) = first.regs.get(&r) {
            if row_bounded(2, rv) {
                regs.insert(r, rv.clone());
            }
        }
    }
    for &(r, vid) in &pl.loop_vars {
        regs.insert(r, r_var(vid));
    }
    let m64_m1 = pow2(64) - Int::one();
    let mut facts = FactList::new();
    for f in &pl.facts {
        facts.push(f.clone());
    }
    for &(_, vid) in &pl.loop_vars {
        facts.push(r_var(vid));
        facts.push(r_sub(&r_const(m64_m1.clone()), &r_var(vid)));
    }
    for f in base_facts_list(spec) {
        facts.push(f);
    }
    ESym {
        regs,
        nvars: pl.nvars,
        facts,
        zf: EFlag::Unknown,
        cf: EFlag::Unknown,
        sp_off: pl.sp_off,
        failed: pl.failed,
        stdin_pos: pl.stdin_pos.clone(),
        stdin_eof: pl.stdin_eof,
        stdout_run: pl.stdout_run.clone(),
        spans: pl.spans.clone(),
    }
}

fn entry_esym(spec: &ExecSpec) -> ESym {
    let mut regs = HashMap::new();
    regs.insert(RSP_IDX, r_var(0));
    let mut facts = FactList::new();
    for f in base_facts_list(spec) {
        facts.push(f);
    }
    ESym {
        regs,
        nvars: 2,
        facts,
        zf: EFlag::Unknown,
        cf: EFlag::Unknown,
        sp_off: 0,
        failed: false,
        stdin_pos: r_const_i64(0),
        stdin_eof: false,
        stdout_run: None,
        spans: Vec::new(),
    }
}

struct DecodedInstr {
    next: u64,
    need: Option<String>,
    effect: Vec<EffStmt>,
    bind: HashMap<String, BindVal>,
}

fn decode_start_code(table: &Table, start_fn: &FnDecl) -> Result<HashMap<u64, DecodedInstr>, String> {
    let mut out = HashMap::new();
    for (&pc, (next, need_opt, row_text)) in &start_fn.instrs {
        if let Some(ref w) = need_opt {
            if !table.has_feature(w) {
                return Err(format!("unknown processor feature `{w}` (in `_start`)"));
            }
        }
        let toks = parse_row(row_text)?;
        let Some((row, bind)) = table.find(&toks) else {
            return Err(format!("no table row matches `{row_text}` (in `_start`)"));
        };
        if !row.way_needs.contains(need_opt) {
            return Err(format!("instruction `{row_text}` feature mismatch (in `_start`)"));
        }
        out.insert(
            pc,
            DecodedInstr {
                next: *next,
                need: need_opt.clone(),
                effect: row.effect.clone(),
                bind,
            },
        );
    }
    Ok(out)
}

fn call_target_of(i: &DecodedInstr) -> Option<(String, Option<String>)> {
    if i.effect.len() != 1 {
        return None;
    }
    match &i.effect[0] {
        EffStmt::Call(EffExpr::Name(nm), link) => {
            if let Some(ref lr) = link {
                reg_index_any(lr)?;
            }
            match i.bind.get(nm) {
                Some(BindVal::Num(target)) => Some((target.clone(), link.clone())),
                _ => None,
            }
        }
        _ => None,
    }
}

fn explore_cases(
    table: &Table,
    spec: &ExecSpec,
    callees: &HashMap<String, FnDecl>,
    code: &HashMap<u64, DecodedInstr>,
    places: &HashMap<u64, ExecPlace>,
    fuel: usize,
    active: Option<&(u64, ESym, ExecPlace)>,
    s: &ESym,
    pc: u64,
    cases: &[Vec<Row>],
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    for extra in cases {
        match stream.pop()? {
            EItem::Dead(starts, steps) => {
                if !r_refutes_rows_in(&s.facts, extra, starts, steps) {
                    return Err(format!("exec-verify: dead-branch refutation failed at pc {pc}"));
                }
            }
            EItem::Live => {
                let mut s2 = s.clone();
                for r in extra {
                    s2.facts.push(r.clone());
                }
                explore(table, spec, callees, code, places, fuel, active, &s2, pc, stream)?;
            }
            EItem::Refute(_, _) => {
                return Err(format!("exec-verify: expected `live` or `dead` branch item at pc {pc}"));
            }
        }
    }
    Ok(())
}

fn explore_instr(
    table: &Table,
    spec: &ExecSpec,
    callees: &HashMap<String, FnDecl>,
    code: &HashMap<u64, DecodedInstr>,
    places: &HashMap<u64, ExecPlace>,
    fuel: usize,
    active: Option<&(u64, ESym, ExecPlace)>,
    s: &ESym,
    pc: u64,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    let i = code
        .get(&pc)
        .ok_or_else(|| format!("exec-verify: no instruction at offset {pc}"))?;
    if let Some(ref w) = i.need {
        if !spec.needs.iter().any(|h| table.covers(h, w)) {
            return Err(format!(
                "exec-verify: instruction at {pc} needs feature `{w}` not in executable `needs(...)`"
            ));
        }
    }
    if i.effect.len() == 1 && matches!(i.effect[0], EffStmt::Syscall) {
        let branches = step_syscall(spec, s, stream)?;
        for b in &branches {
            explore(table, spec, callees, code, places, fuel, active, b, i.next, stream)?;
        }
        return Ok(());
    }
    if let Some((name, link)) = call_target_of(i) {
        let c = callees
            .get(&name)
            .ok_or_else(|| format!("exec-verify: call to unknown pure function `{name}`"))?;
        let s_next = step_call(table, spec, s, &link, c, stream)?;
        return explore(table, spec, callees, code, places, fuel, active, &s_next, i.next, stream);
    }
    if i.effect.len() == 1 {
        if let EffStmt::Jump(ref tgt, ref cond) = i.effect[0] {
            let tpc = eval_num_expr(&i.bind, tgt)
                .ok_or_else(|| format!("exec-verify: unreadable jump target at pc {pc}"))?;
            match cond {
                None => return explore(table, spec, callees, code, places, fuel, active, s, tpc, stream),
                Some((flag, want)) => {
                    let (t_cases, f_cases) = cond_cases(s, flag, *want)
                        .ok_or_else(|| format!("exec-verify: jump on unknown flag `{flag}` at pc {pc}"))?;
                    explore_cases(table, spec, callees, code, places, fuel, active, s, tpc, &t_cases, stream)?;
                    explore_cases(table, spec, callees, code, places, fuel, active, s, i.next, &f_cases, stream)?;
                    return Ok(());
                }
            }
        }
    }
    let mut s_next = s.clone();
    for st in &i.effect {
        step_stmt(spec, &i.bind, &mut s_next, st, stream)?;
    }
    explore(table, spec, callees, code, places, fuel, active, &s_next, i.next, stream)
}

fn explore(
    table: &Table,
    spec: &ExecSpec,
    callees: &HashMap<String, FnDecl>,
    code: &HashMap<u64, DecodedInstr>,
    places: &HashMap<u64, ExecPlace>,
    fuel: usize,
    active: Option<&(u64, ESym, ExecPlace)>,
    s: &ESym,
    pc: u64,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    if fuel == 0 {
        return Err("exec-verify: exploration exceeded fuel".to_string());
    }
    let next_fuel = fuel - 1;
    if let Some((apc, first, pl)) = active {
        if *apc == pc {
            return check_place_arrival(spec, first, pl, s, Some(&pl.decreases), stream);
        }
    }
    if let Some(pl) = places.get(&pc) {
        if !place_valid(spec, pl) {
            return Err(format!("exec-verify: invalid loop place at pc {pc}"));
        }
        let keep_b2 = pl
            .keep
            .iter()
            .all(|r| s.regs.get(r).map_or(false, |rv| row_bounded(2, rv)));
        if !keep_b2 {
            return Err(format!("exec-verify: kept register at loop place {pc} not bounded by entry variables"));
        }
        check_place_arrival(spec, s, pl, s, None, stream)?;
        let abs = abstract_at_place(spec, s, pl);
        let new_active = (pc, s.clone(), pl.clone());
        return explore_instr(table, spec, callees, code, places, next_fuel, Some(&new_active), &abs, pc, stream);
    }
    explore_instr(table, spec, callees, code, places, next_fuel, active, s, pc, stream)
}

fn parse_exec_row_words(ws: &[&str]) -> Result<Row, String> {
    if ws.is_empty() {
        return Err("refused: empty exec proof row".to_string());
    }
    let c = parse_int(ws[0])?;
    let mut cs = Vec::with_capacity(ws.len() - 1);
    for &w in &ws[1..] {
        cs.push(parse_int(w)?);
    }
    if cs.last().map_or(false, |x| x.is_zero()) {
        return Err("refused: trailing zero coefficient in exec proof row".to_string());
    }
    Ok(r_new(c, cs))
}

fn parse_bool_word(s: &str) -> Result<bool, String> {
    match s {
        "true" | "1" => Ok(true),
        "false" | "0" => Ok(false),
        _ => Err(format!("refused: expected bool (`true`/`false`), got `{s}`")),
    }
}

fn parse_exec_proof_lines(arm: bool, lines: &[String]) -> Result<ExecProof, String> {
    let mut places: Vec<ExecPlace> = Vec::new();
    let mut items: Vec<EItem> = Vec::new();
    let mut in_place = false;
    let mut pending_dead = false;
    let mut start_rows: Vec<Row> = Vec::new();
    let mut steps: Vec<RefuteStep> = Vec::new();
    for line in lines {
        let ws: Vec<&str> = line.split(' ').filter(|s| !s.is_empty()).collect();
        if ws.is_empty() {
            continue;
        }
        match ws[0] {
            "eplace" => {
                if ws.len() != 6 {
                    return Err(format!("refused: bad `eplace` record `{line}`"));
                }
                if !start_rows.is_empty() || pending_dead {
                    return Err("refused: `eplace` inside open arithmetic derivation".to_string());
                }
                let pc: u64 = ws[1].parse().map_err(|_| format!("cannot read pc in `{line}`"))?;
                let nvars: usize = ws[2].parse().map_err(|_| format!("cannot read nvars in `{line}`"))?;
                let sp_off: i64 = ws[3].parse().map_err(|_| format!("cannot read spOff in `{line}`"))?;
                let failed = parse_bool_word(ws[4])?;
                let stdin_eof = parse_bool_word(ws[5])?;
                if places.iter().any(|p| p.pc == pc) {
                    return Err(format!("refused: duplicate `eplace` at pc {pc}"));
                }
                places.push(ExecPlace {
                    pc,
                    nvars,
                    sp_off,
                    failed,
                    stdin_eof,
                    keep: Vec::new(),
                    loop_vars: Vec::new(),
                    facts: Vec::new(),
                    stdin_pos: r_const_i64(0),
                    stdout_run: None,
                    spans: Vec::new(),
                    decreases: r_const_i64(0),
                });
                in_place = true;
            }
            "ekeep" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `ekeep` outside `eplace`".to_string());
                }
                let pl = places.last_mut().unwrap();
                for &rn in &ws[1..] {
                    pl.keep.push(reg_index_on(arm, rn)?);
                }
            }
            "eloop" => {
                if ws.len() != 3 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `eloop` `{line}`"));
                }
                let r = reg_index_on(arm, ws[1])?;
                let vid: usize = ws[2].parse().map_err(|_| format!("cannot read vid in `{line}`"))?;
                places.last_mut().unwrap().loop_vars.push((r, vid));
            }
            "efact" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `efact` outside `eplace`".to_string());
                }
                places.last_mut().unwrap().facts.push(parse_exec_row_words(&ws[1..])?);
            }
            "einpos" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `einpos` outside `eplace`".to_string());
                }
                places.last_mut().unwrap().stdin_pos = parse_exec_row_words(&ws[1..])?;
            }
            "edec" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `edec` outside `eplace`".to_string());
                }
                places.last_mut().unwrap().decreases = parse_exec_row_words(&ws[1..])?;
            }
            "eout" => {
                if ws.len() < 3 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `eout` `{line}`"));
                }
                let sz: usize = ws[1].parse().map_err(|_| format!("cannot read size in `{line}`"))?;
                let rest = ws[2..].join(" ");
                let parts: Vec<&str> = rest.split('|').map(|p| p.trim()).collect();
                if parts.len() != 2 {
                    return Err(format!("refused: expected `eout SZ EXPR | ROW` in `{line}`"));
                }
                let ex = parse_sexpr(parts[0])?;
                let rws: Vec<&str> = parts[1].split(' ').filter(|s| !s.is_empty()).collect();
                let row = parse_exec_row_words(&rws)?;
                places.last_mut().unwrap().stdout_run = Some((ex, sz, row));
            }
            "espan_in" => {
                if ws.len() < 3 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `espan_in` `{line}`"));
                }
                let off: i64 = ws[1].parse().map_err(|_| format!("cannot read off in `{line}`"))?;
                let rest = ws[2..].join(" ");
                let parts: Vec<&str> = rest.split('|').map(|p| p.trim()).collect();
                if parts.len() != 2 {
                    return Err(format!("refused: expected `espan_in OFF | ST | LN` in `{line}`"));
                }
                let w1: Vec<&str> = parts[0].split(' ').filter(|s| !s.is_empty()).collect();
                let w2: Vec<&str> = parts[1].split(' ').filter(|s| !s.is_empty()).collect();
                places.last_mut().unwrap().spans.push(FrameSpan::StdinSlice {
                    off,
                    st: parse_exec_row_words(&w1)?,
                    ln: parse_exec_row_words(&w2)?,
                });
            }
            "espan_sp" => {
                if ws.len() < 4 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `espan_sp` `{line}`"));
                }
                let off: i64 = ws[1].parse().map_err(|_| format!("cannot read off in `{line}`"))?;
                let sz: usize = ws[2].parse().map_err(|_| format!("cannot read sz in `{line}`"))?;
                let ex = parse_sexpr(&ws[3..].join(" "))?;
                places.last_mut().unwrap().spans.push(FrameSpan::SpecBytes { off, sz, ex });
            }
            "elive" if ws.len() == 1 => {
                if !start_rows.is_empty() || pending_dead {
                    return Err("refused: `elive` inside open arithmetic derivation".to_string());
                }
                items.push(EItem::Live);
                in_place = false;
            }
            "edead" if ws.len() == 1 => {
                if !start_rows.is_empty() || pending_dead {
                    return Err("refused: `edead` inside open arithmetic derivation".to_string());
                }
                pending_dead = true;
                in_place = false;
            }
            "r" => {
                if !steps.is_empty() {
                    return Err("refused: premise after arithmetic step in `_start`".to_string());
                }
                start_rows.push(parse_exec_row_words(&ws[1..])?);
                in_place = false;
            }
            "s" => {
                if start_rows.is_empty() || ws.len() != 6 {
                    return Err(format!("refused: bad arithmetic step `{line}`"));
                }
                let i: usize = ws[1].parse().map_err(|_| format!("bad step `{line}`"))?;
                let a = parse_int(ws[2])?;
                let j: usize = ws[3].parse().map_err(|_| format!("bad step `{line}`"))?;
                let b = parse_int(ws[4])?;
                let d = parse_int(ws[5])?;
                steps.push(RefuteStep { i, a, j, b, d });
            }
            "q" if ws.len() == 1 => {
                if start_rows.is_empty() {
                    return Err("refused: arithmetic conclusion without premise in `_start`".to_string());
                }
                let sr = std::mem::take(&mut start_rows);
                let st = std::mem::take(&mut steps);
                if pending_dead {
                    items.push(EItem::Dead(sr, st));
                    pending_dead = false;
                } else {
                    items.push(EItem::Refute(sr, st));
                }
            }
            _ => return Err(format!("refused: unknown `_start` proof record `{line}`")),
        }
    }
    if !start_rows.is_empty() || pending_dead {
        return Err("refused: open arithmetic derivation at end of `for _start`".to_string());
    }
    Ok(ExecProof { places, items })
}

fn split_proof_sections(text: &str) -> Result<(String, Vec<String>), String> {
    let mut pure_lines: Vec<String> = Vec::new();
    let mut start_lines: Vec<String> = Vec::new();
    let mut in_start = false;
    let mut saw_start = false;
    let mut saw_any = false;
    for raw in text.lines() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let ws: Vec<&str> = line.split(' ').filter(|s| !s.is_empty()).collect();
        if ws.is_empty() {
            continue;
        }
        if ws.len() == 2 && ws[0] == "for" {
            saw_any = true;
            if ws[1] == "_start" {
                if saw_start {
                    return Err("refused: duplicate `for _start` section".to_string());
                }
                saw_start = true;
                in_start = true;
            } else {
                in_start = false;
                pure_lines.push(line.to_string());
            }
        } else {
            if !saw_any {
                return Err(format!("refused: a line of a proof before any `for NAME`: {line}"));
            }
            if in_start {
                start_lines.push(line.to_string());
            } else {
                pure_lines.push(line.to_string());
            }
        }
    }
    if !saw_start {
        return Err("refused: missing proof section `for _start`".to_string());
    }
    Ok((pure_lines.join("\n"), start_lines))
}

pub fn verify_exec_files(
    table_path: &Path,
    expected_ocl_path: &Path,
    embedded_ocl_path: &Path,
    statement_path: &Path,
    proof_path: &Path,
) -> Result<usize, String> {
    let expected_bytes = fs::read(expected_ocl_path)
        .map_err(|e| format!("cannot read expected `.ocl`: {e}"))?;
    let embedded_bytes = fs::read(embedded_ocl_path)
        .map_err(|e| format!("cannot read embedded `.ode.ocl`: {e}"))?;
    if expected_bytes != embedded_bytes {
        return Err("embedded `.ode.ocl` bytes do not match Carol's chosen contract".to_string());
    }
    let table = Table::read(table_path)?;
    let table_arm = table.rows.iter().any(|r| r.name == "svc0");
    let stmt = parse_statement(statement_path)?;
    let Some((start_fn, pure_fns_slice)) = stmt.fns.split_last() else {
        return Err("executable statement has no functions".to_string());
    };
    if start_fn.name != "_start" {
        return Err(format!(
            "last function in executable statement must be `_start`, got `{}`",
            start_fn.name
        ));
    }
    if start_fn.instrs.is_empty() {
        return Err("`_start` has no instructions".to_string());
    }
    let want_mach = if table_arm { "arm64" } else { "x86-64" };
    if start_fn.machine != want_mach {
        return Err("`_start` architecture does not match instruction table".to_string());
    }
    for f in pure_fns_slice {
        if f.machine != want_mach {
            return Err(format!("pure callee `{}` architecture does not match instruction table", f.name));
        }
    }
    let (exec_defs, exec_spec) = parse_exec_ocl(table_arm, &expected_bytes)?;
    if !closed_defs(&exec_defs, &exec_spec.out_expr) {
        return Err("Carol's `.ocl` definitions are not self-contained".to_string());
    }
    for nm in stmt.defs.keys() {
        if exec_defs.contains_key(nm) {
            return Err(format!("statement `def {nm}` collides with Carol's `.ocl` definition"));
        }
    }
    if exec_spec.stack % 16 != 0 {
        return Err("exec-verify: executable stack budget must be a multiple of 16".to_string());
    }
    let mut all_defs = exec_defs;
    for (k, v) in &stmt.defs {
        all_defs.insert(k.clone(), v.clone());
    }
    let proof_text = fs::read_to_string(proof_path)
        .map_err(|e| format!("cannot read proof file: {e}"))?;
    let (pure_proof_text, start_lines) = split_proof_sections(&proof_text)?;
    if !pure_fns_slice.is_empty() {
        let pure_stmt = Statement {
            fns: pure_fns_slice.to_vec(),
            defs: all_defs,
            pieces: stmt.pieces.clone(),
        };
        let pure_proofs = parse_proof_str(&pure_proof_text)?;
        verify_statement(&table, &pure_stmt, &pure_proofs)?;
    } else if !pure_proof_text.trim().is_empty() {
        return Err("unexpected pure proof lines when executable has no pure callees".to_string());
    }
    let ep = parse_exec_proof_lines(table_arm, &start_lines)?;
    let start_code = decode_start_code(&table, start_fn)?;
    let callees: HashMap<String, FnDecl> = pure_fns_slice
        .iter()
        .map(|f| (f.name.clone(), f.clone()))
        .collect();
    let places: HashMap<u64, ExecPlace> = ep.places.into_iter().map(|pl| (pl.pc, pl)).collect();
    let mut stream = EStream { items: &ep.items, pos: 0 };
    explore(
        &table,
        &exec_spec,
        &callees,
        &start_code,
        &places,
        512,
        None,
        &entry_esym(&exec_spec),
        0,
        &mut stream,
    )?;
    if stream.pos != ep.items.len() {
        return Err(format!(
            "exec-verify: unused proof items ({} of {})",
            stream.pos,
            ep.items.len()
        ));
    }
    Ok(pure_fns_slice.len() + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_carol_b3stdin_ocl_directly_and_closed() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../examples/b3stdin/carol_b3stdin_arm64.ocl");
        let bytes = fs::read(&path).expect("carol_b3stdin_arm64.ocl");
        let (defs, spec) = parse_exec_ocl(true, &bytes).expect("parse carol ocl");
        assert_eq!(spec.stack, 8192);
        assert_eq!(spec.max_stdin, Some(1024));
        assert!(spec.needs.is_empty());
        assert!(defs.contains_key("b3_one_chunk"));
        assert!(defs.contains_key("hex64_nl"));
        assert!(closed_defs(&defs, &spec.out_expr));
    }

    #[test]
    fn exec_refuses_forbidden_syscall_and_fake_error_exit() {
        let spec = ExecSpec {
            arm64: false,
            stack: 64,
            max_stdin: Some(1024),
            out_expr: parse_sexpr("(name stdin)").unwrap(),
            needs: Vec::new(),
        };
        let mut s = entry_esym(&spec);
        // Forbidden syscall number 257 (openat):
        s.regs.insert(0, r_const_i64(257));
        let mut stream = EStream { items: &[], pos: 0 };
        let err = step_syscall(&spec, &s, &mut stream).expect_err("openat refused");
        assert!(err.contains("forbidden Linux syscall"), "got: {err}");

        // Fake error exit: exit_group(1) while failed == false:
        s.regs.insert(0, r_const_i64(231));
        s.regs.insert(7, r_const_i64(1));
        let mut stream2 = EStream { items: &[], pos: 0 };
        let err2 = step_syscall(&spec, &s, &mut stream2).expect_err("fake error exit refused");
        assert!(err2.contains("proof ended early") || err2.contains("refutation"), "got: {err2}");
    }
}
