//! Call verification: stack budgets, alignment/disjointness, feature needs, value arrays,
//! and all five call categories (`symCallL`, `symCallPlain`, `symCallB`, `symCallF`, `symCallW`).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_floor_pos, r_add, r_const, r_const_i64, r_const_u64, r_scale_i64, r_sub, r_var, r_var_idx, rem_floor_pos,
    FactList, Int, Row, M64_U64, W32_U64,
};
use crate::expr::{
    as_num_with_row, assume_facts_many, byte_num, bytes_of_what, entail, eval_sexpr_assume, flat_keys, is_native, is_word32_row, key_ok, linpre_row, quot_rem, sym_know,
    weval,
};
use crate::lists::{made_by, made_by_call, made_by_words, promised, Each};
use crate::memory::{number, quiet_at, readable, value_at, whole_at, Area, Piece, Says};
use crate::outputs::check_below;
use crate::parser::{ArgKind, FnDecl, ProofStream, ResultRange, SExpr};
use crate::state::{
    filled, fn_trace_clean, sexpr_all_clean, sexpr_has_or, sexpr_names_ok, FlatKey, FnCtx, KnownCall, RegionLen, SpecVal, SymState,
    WVal, ARM_ARGS, ARM_CALLEE_SAVED, ARM_REGS, X86_ARGS, X86_CALLEE_SAVED, X86_REGS,
};
use crate::step::{find_in_runs, is_aligned};
use crate::table::vec_reg_index;
use crate::word::WordNode;

fn bits_nat(n: &Int) -> u32 {
    if !n.is_positive() {
        0
    } else {
        n.bits() as u32
    }
}

pub fn row_const_diff(row: &Row, base_row: &Row) -> Option<i64> {
    let d = r_sub(row, base_row);
    if d.v.is_empty() {
        d.c.to_i64()
    } else {
        None
    }
}

fn bits_bound(sub: i64, div: i64, d: u32) -> Int {
    Int::from(sub) + (Int::from(div) << d) - Int::one()
}

pub fn check_call_stack(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    sp_off_val: i64,
    extra: i64,
    cenv: &HashMap<String, Row>,
    cur_facts: &FactList,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if sp_off_val > 0 {
        return Err(format!("call to `{}` exceeds stack budget", c.name));
    }
    let p_stack: i128 = ctx.fn_decl.stack as i128;
    let room: i128 = p_stack + (sp_off_val as i128) - (extra as i128) - (c.stack as i128);
    let parent = ctx.fn_decl.scale.as_ref();
    let no_room = || format!("cannot show that `{}` fits in the caller's stack", c.name);
    let Some(child) = c.scale.as_ref().filter(|v| v.step != 0) else {
        if room >= 0 {
            return Ok(());
        }
        // A fixed child needs ceil(-room / step) units. Invert the
        // caller's formula using its entry argument, not a live register.
        let p = parent.filter(|p| p.step > 0).ok_or_else(no_room)?;
        let arg = ctx.entry_arg(&p.arg).ok_or_else(no_room)?;
        let d = (-room - 1) / i128::from(p.step);
        let q = if p.linear {
            Int::from(d + 1)
        } else if d < 64 {
            Int::one() << (d as u32)
        } else {
            return Err(no_room());
        };
        let min_arg = Int::from(p.sub) + Int::from(p.div) * q;
        return entail(cur_facts, &r_sub(arg, &r_const(min_arg)), stream);
    };
    let b = cenv.get(&child.arg).ok_or_else(no_room)?;
    // Compare against the fixed part alone before using a variable
    // allowance. A register can hold up to 64 significant bits.
    if room >= 0 {
        let n = room / i128::from(child.step);
        let bound = if child.linear {
            Int::from(child.sub) + Int::from(child.div) * Int::from(n + 1) - Int::one()
        } else {
            bits_bound(child.sub, child.div, n.min(64) as u32)
        };
        let goal = r_sub(&r_const(bound), b);
        if parent.is_none() || cur_facts.plain(&goal) {
            return entail(cur_facts, &goal, stream);
        }
    }
    let p = parent.filter(|p| p.linear == child.linear && p.step >= child.step).ok_or_else(no_room)?;
    let a = ctx.entry_arg(&p.arg).ok_or_else(no_room)?;
    let same = child.div == p.div && p.sub == child.sub;
    let monotone = room >= 0 && child.div == p.div && p.sub <= child.sub;
    let diff = r_sub(a, b);
    if monotone && cur_facts.plain(&diff) {
        return Ok(());
    }
    if room + i128::from(p.step) < 0 {
        return Err(no_room());
    }
    // A full step is available if the caller advances by one divisor
    // (linear) or the callee uses at most half the quotient (bits).
    let drop = if child.linear {
        r_sub(&diff, &r_const_i64(p.div))
    } else {
        r_sub(&r_add(a, &r_const_i64(p.sub)), &r_scale_i64(2, b))
    };
    let positive = r_sub(a, &r_const(Int::from(p.sub) + Int::from(p.div)));
    if same && cur_facts.plain(&drop) && cur_facts.plain(&positive) {
        return Ok(());
    }
    let bit_count = |v: &Int| {
        let n = (v - Int::from(child.sub)).max(Int::zero());
        bits_nat(&div_floor_pos(&n, &Int::from(child.div)))
    };
    let below = |d| r_sub(&r_const(bits_bound(child.sub, child.div, d)), b);
    let above = |d: u32| r_sub(a, &r_const(Int::from(p.sub) + (Int::from(p.div) << d)));
    if !child.linear {
        let bound = if b.v.is_empty() { Some(b.c.clone()) } else { cur_facts.bound_of(b) };
        if let Some(d) = bound.as_ref().map(bit_count) {
            if d < 64 && cur_facts.plain(&below(d)) && cur_facts.plain(&above(d)) {
                return Ok(());
            }
        }
    }
    // None followed directly from the facts. Read the arithmetic evidence.
    if monotone {
        return entail(cur_facts, &diff, stream);
    }
    if !child.linear {
        let boundary = if b.v.is_empty() {
            Some(bit_count(&b.c))
        } else if diff.v.is_empty() {
            let q = div_floor_pos(&diff.c, &Int::from(child.div));
            q.is_positive().then(|| bits_nat(&q) - 1)
        } else {
            None
        };
        if let Some(d) = boundary {
            if d >= 64 {
                return Err(no_room());
            }
            entail(cur_facts, &below(d), stream)?;
            return entail(cur_facts, &above(d), stream);
        }
    }
    if !same {
        return Err(no_room());
    }
    entail(cur_facts, &drop, stream)?;
    entail(cur_facts, &positive, stream)
}

// ---------------------------------------------------------------------------
// Alignment and granule disjointness checks at calls
// ---------------------------------------------------------------------------

fn arg_reg_map<'a>(contract: &'a FnDecl, c_regs: &'a [String]) -> HashMap<&'a str, &'a str> {
    contract
        .args
        .iter()
        .enumerate()
        .map(|(i, a)| (a.name.as_str(), c_regs[i].as_str()))
        .collect()
}

fn span_row(
    contract: &FnDecl,
    c_regs: &[String],
    reg_map: &HashMap<String, Row>,
    nm: &str,
) -> Option<(Row, Row)> {
    let reg_by_name = arg_reg_map(contract, c_regs);
    for (i, a) in contract.args.iter().enumerate() {
        if a.name == nm {
            let r = &c_regs[i];
            return match &a.kind {
                ArgKind::Bytes(alen) => {
                    let &rl = reg_by_name.get(alen.as_str())?;
                    Some((reg_map[r].clone(), reg_map[rl].clone()))
                }
                ArgKind::BytesConst(cnt) | ArgKind::Fixed(cnt) | ArgKind::Out(cnt) | ArgKind::Inout(cnt) => {
                    Some((reg_map[r].clone(), r_const(Int::from(*cnt))))
                }
                ArgKind::Number => None,
            };
        }
    }
    None
}

fn in_frame_span(ctx: &FnCtx<'_>, st: &SymState, b: &Row, l: &Row) -> bool {
    let Some(sp_diff) = row_const_diff(&st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]) else {
        return false;
    };
    let Some(cf) = row_const_diff(b, &ctx.entry_regs[ctx.sp_reg]) else {
        return false;
    };
    sp_diff <= cf && st.facts.plain(&r_sub(&r_const_i64(-cf), l))
}

fn sub_span_of(ctx: &FnCtx<'_>, st: &SymState, b: &Row, l: &Row, nm: &str) -> bool {
    let Some((bu, lu)) = span_row(ctx.fn_decl, &ctx.arg_regs, &ctx.entry_regs, nm) else {
        return false;
    };
    st.facts.plain(&r_sub(b, &bu)) && st.facts.plain(&r_sub(&r_add(&bu, &lu), &r_add(b, l)))
}

fn any_buf_sub_span(ctx: &FnCtx<'_>, st: &SymState, b: &Row, l: &Row) -> bool {
    for a in &ctx.fn_decl.args {
        if matches!(
            a.kind,
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) | ArgKind::Out(_) | ArgKind::Fixed(_) | ArgKind::Inout(_)
        ) && sub_span_of(ctx, st, b, l, &a.name)
        {
            return true;
        }
    }
    false
}

fn disjoint_pair_ok(ctx: &FnCtx<'_>, st: &SymState, bx: &Row, lx: &Row, by: &Row, ly: &Row, lg: &Int) -> bool {
    if (lx.v.is_empty() && lx.c.is_zero()) || (ly.v.is_empty() && ly.c.is_zero()) {
        return true;
    }
    if is_aligned(ctx, by, lg) && st.facts.plain(&r_sub(by, &r_add(bx, lx))) {
        return true;
    }
    if is_aligned(ctx, bx, lg) && st.facts.plain(&r_sub(bx, &r_add(by, ly))) {
        return true;
    }
    if lg.is_one()
        && ((in_frame_span(ctx, st, bx, lx) && any_buf_sub_span(ctx, st, by, ly))
            || (in_frame_span(ctx, st, by, ly) && any_buf_sub_span(ctx, st, bx, lx)))
    {
        return true;
    }
    for (u, v, lp) in &ctx.fn_decl.disjoint {
        if !lp.is_positive() || !rem_floor_pos(lp, lg).is_zero() {
            continue;
        }
        if (sub_span_of(ctx, st, bx, lx, u) && sub_span_of(ctx, st, by, ly, v))
            || (sub_span_of(ctx, st, bx, lx, v) && sub_span_of(ctx, st, by, ly, u))
        {
            return true;
        }
    }
    false
}

/// Lean's `callAlignsOk`: the arguments that the called function's contract asks to be aligned are.
fn check_call_aligns(ctx: &FnCtx<'_>, c: &FnDecl, c_arg_regs: &[String], st: &SymState) -> Result<(), String> {
    let c_reg_by_name = arg_reg_map(c, c_arg_regs);
    let reg_of = |x: &str| c_reg_by_name.get(x).map(|&r| &st.regs[r]);
    let unaligned = |(x, al): &&(String, Int)| al.is_positive() && reg_of(x).is_some_and(|addr| !is_aligned(ctx, addr, al));
    if let Some((x, al)) = c.aligns.iter().find(unaligned) {
        return Err(format!("argument `{x}` is not shown to be {al}-byte aligned"));
    }
    Ok(())
}

/// Lean's `callDisjointOk`: the arguments that the called function's contract asks to be apart are.
fn check_call_disjoint(ctx: &FnCtx<'_>, c: &FnDecl, c_arg_regs: &[String], st: &SymState) -> Result<(), String> {
    let c_reg_by_name = arg_reg_map(c, c_arg_regs);
    let reg_of = |x: &str| c_reg_by_name.get(x).map(|&r| &st.regs[r]);
    let apart = |x: &str, y: &str, block: &Int| match (span_row(c, c_arg_regs, &st.regs, x), span_row(c, c_arg_regs, &st.regs, y)) {
        (Some((bx, lx)), Some((by, ly))) => disjoint_pair_ok(ctx, st, &bx, &lx, &by, &ly, block),
        _ => reg_of(x).is_none() || reg_of(y).is_none(),
    };
    if let Some((x, y, block)) = c.disjoint.iter().find(|(x, y, block)| block.is_positive() && !apart(x, y, block)) {
        return Err(format!("arguments `{x}` and `{y}` are not shown to be {block}-byte disjoint"));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Call operand helpers
// ---------------------------------------------------------------------------

struct CalleeRuns {
    rmap: HashMap<String, String>,
    outs: Vec<(String, String, usize)>,
    inouts: Vec<(String, String, usize)>,
}

fn c_runs(c: &FnDecl, c_arg_regs: &[String]) -> Result<CalleeRuns, String> {
    if c_arg_regs.len() < c.args.len() {
        return Err(format!("callee `{}` has more args than argregs", c.name));
    }
    let rmap: HashMap<String, String> = c
        .args
        .iter()
        .enumerate()
        .map(|(i, a)| (a.name.clone(), c_arg_regs[i].clone()))
        .collect();
    let mut outs = Vec::new();
    let mut inouts = Vec::new();
    for (i, a) in c.args.iter().enumerate() {
        let rn = c_arg_regs[i].clone();
        match &a.kind {
            ArgKind::Out(cnt) => outs.push((a.name.clone(), rn, *cnt)),
            ArgKind::Inout(cnt) => {
                outs.push((a.name.clone(), rn.clone(), *cnt));
                inouts.push((a.name.clone(), rn, *cnt));
            }
            ArgKind::Bytes(alen) => {
                if !rmap.contains_key(alen) {
                    return Err(format!("callee `{}` bytes arg `{}` names unknown length arg `{alen}`", c.name, a.name));
                }
            }
            ArgKind::BytesConst(_) | ArgKind::Fixed(_) | ArgKind::Number => {}
        }
    }
    Ok(CalleeRuns { rmap, outs, inouts })
}

fn frame_at_reg(ctx: &FnCtx<'_>, st: &SymState, rname: &str) -> Option<i64> {
    row_const_diff(&st.regs[rname], &ctx.entry_regs[ctx.sp_reg])
}

/// Where a called function writes: `n` bytes from `at` on.
struct Target {
    area: Area,
    at: i64,
    n: usize,
}

impl Target {
    /// None of the `n` bytes from `at` on is written.
    fn apart(&self, area: Area, at: i64, n: usize) -> bool {
        let end = |at: i64, n: usize| at as i128 + n as i128;
        area != self.area || end(at, n) <= self.at as i128 || end(self.at, self.n) <= at as i128
    }
}

/// These `n` bytes lie in the frame, from the stack pointer up.
fn in_frame(ctx: &FnCtx<'_>, st: &SymState, at: i64, n: usize) -> bool {
    0 < n && at as i128 + n as i128 <= 0 && ctx.cur_sp_off(st).is_some_and(|sp| sp <= at)
}

/// The part of the frame a called function is given, in whole cells, and its words, each of them known.
fn frame_run(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(i64, Vec<usize>)> {
    let at = frame_at_reg(ctx, st, rname)?;
    if !in_frame(ctx, st, at, n) || n % 8 != 0 {
        return None;
    }
    Some((at, st.words_at(Area::Frame, &Int::from(at), n / 4)?))
}

/// The words of a part of the frame; one that is not known is a new unknown.
fn frame_fill(st: &mut SymState, at: i64, count: usize) -> Vec<usize> {
    let mut ids = Vec::with_capacity(count);
    for k in 0..count {
        let id = st.word_at(Area::Frame, &(Int::from(at) + 4 * k)).unwrap_or_else(|| {
            st.nvars += 1;
            st.tab.w_atom(&r_var(st.nvars - 1))
        });
        ids.push(id);
    }
    ids
}

/// The words of the runs given to write, and of the parts of the frame that the called function is given to read, are put into
/// the table.
fn call_touch(ctx: &FnCtx<'_>, st: &mut SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, sp: i64) {
    for w in 0..ctx.outs_list.len() {
        st.touch(ctx, w);
    }
    let bytes = c.args.iter().zip(regs).filter_map(|(a, r)| match a.kind {
        ArgKind::BytesConst(n) | ArgKind::Fixed(n) => Some((r, n)),
        _ => None,
    });
    for (r, n) in bytes.chain(runs.inouts.iter().map(|(_, r, n)| (r, *n))) {
        if let Some(at) = frame_at_reg(ctx, st, r) {
            let (lo, hi) = (Int::from(at), Int::from(at) + n);
            if sp <= at && !hi.is_positive() && n % 8 == 0 {
                st.touch_frame(&lo, &hi);
            }
        }
    }
}

/// A part of a run that this function may write, in whole words: the run, and the place in it.
fn out_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, i64)> {
    let (w, off, size) = find_in_runs(&st.regs[rname], &ctx.outs_list)?;
    let at = number(&off)?.to_usize()?;
    let fits = at % 4 == 0 && n % 4 == 0 && 0 < n && at.checked_add(n)? <= size;
    if !fits || ctx.mut_run(w) {
        return None;
    }
    Some((w, i64::try_from(at).ok()?))
}

/// Such a part of a run that this function may read too, and its words, each of them known.
fn run_words(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, i64, Vec<usize>)> {
    let (w, at) = out_part(ctx, st, rname, n)?;
    if !readable(ctx, Area::Out(w)) {
        return None;
    }
    Some((w, at, st.words_at(Area::Out(w), &Int::from(at), n / 4)?))
}

/// Words that a called function is given to read: a part of the frame, or of a run that this function may read and write; each
/// word known, and none of it written by the called function.
fn word_run(ctx: &FnCtx<'_>, st: &SymState, t: &Target, rname: &str, n: usize) -> Option<Vec<usize>> {
    let (area, at, ids) = match frame_run(ctx, st, rname, n) {
        Some((at, ids)) => (Area::Frame, at, ids),
        None => {
            let (w, at, ids) = run_words(ctx, st, rname, n)?;
            (Area::Out(w), at, ids)
        }
    };
    t.apart(area, at, n).then_some(ids)
}

fn bytes_len_row(
    kind: &ArgKind,
    rmap: &HashMap<String, String>,
    regs: &HashMap<String, Row>,
) -> Option<(Row, Option<String>)> {
    match kind {
        ArgKind::Bytes(alen) => rmap.get(alen).map(|lrn| (regs[lrn].clone(), Some(lrn.clone()))),
        ArgKind::BytesConst(cnt) | ArgKind::Fixed(cnt) => Some((r_const(Int::from(*cnt)), None)),
        _ => None,
    }
}

/// The run of bytes given to read that an address counts from: its number, the register its address was in at entry, its length, and
/// how far in it the address lies.
fn region_of(ctx: &FnCtx<'_>, addr: &Row) -> Option<(usize, usize, RegionLen, Row)> {
    let k = ctx.regions_list.iter().position(|(base, _)| addr.coeff_is_one(*base))?;
    let (base, len) = ctx.regions_list[k];
    Some((k, base, len, r_sub(addr, &r_var(base))))
}

fn name_of_region(ctx: &FnCtx<'_>, base: usize) -> Option<String> {
    ctx.buf_base.iter().find(|(_, b)| **b == r_var(base)).map(|(name, _)| name.clone())
}

/// `len` bytes where the register points, as a run that this function was given or a part of one.
pub fn find_run_slice(ctx: &FnCtx<'_>, st: &SymState, rname: &str, len: &Row) -> Option<SpecVal> {
    let addr = &st.regs[rname];
    if let Some((base, _)) = ctx.regions_list.iter().find(|(base, n)| *addr == r_var(*base) && *len == n.row()) {
        return Some(SpecVal::Buf(name_of_region(ctx, *base)?));
    }
    let (_, base, size, off) = region_of(ctx, addr)?;
    let within = st.facts.plain(&off) && st.facts.plain(len) && st.facts.plain(&r_sub(&size.row(), &r_add(&off, len)));
    if !within {
        return None;
    }
    Some(SpecVal::Slice(name_of_region(ctx, base)?, off, len.clone()))
}

/// `n` bytes where the register points, at a place that is a number in an array that this function was given only to read: the
/// register the array's address was in at entry, and the place.
fn fixed_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, usize)> {
    let (_, base, size, off) = region_of(ctx, &st.regs[rname])?;
    let at = number(&off)?.to_usize()?;
    st.facts.plain(&r_sub(&size.row(), &r_const(Int::from(at) + n))).then_some((base, at))
}

fn region_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, len: &Row) -> Option<(usize, Row, Row)> {
    let (_, base, size, off) = region_of(ctx, &st.regs[rname])?;
    let within = st.facts.plain(&off) && st.facts.plain(&r_sub(&size.row(), &r_add(&off, len)));
    within.then(|| (base, off, len.clone()))
}

/// A called function's names on words: a number, a part of a run that this function was given to read, words of `word_run`, and
/// the run that it reads and writes (`ids`).
fn callee_words(
    ctx: &FnCtx<'_>, st: &SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, ids: &[usize], t: &Target,
) -> Option<HashMap<String, WVal>> {
    let mut env = HashMap::new();
    for (a, rn) in c.args.iter().zip(regs) {
        let v = match &a.kind {
            ArgKind::Out(_) => continue,
            ArgKind::Number => WVal::Num(st.regs[rn].clone()),
            ArgKind::Inout(_) => WVal::WBytes(ids.to_vec()),
            ArgKind::Fixed(n) => {
                let n = *n;
                match fixed_part(ctx, st, rn, n) {
                    Some((base, off)) => WVal::Part(base, off, n),
                    None => WVal::WBytes(word_run(ctx, st, t, rn, n)?),
                }
            }
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => {
                let (len, _) = bytes_len_row(&a.kind, &runs.rmap, &st.regs)?;
                match (region_part(ctx, st, rn, &len), &a.kind) {
                    (Some((base, off, n)), _) => WVal::Span(base, off, n),
                    (None, ArgKind::BytesConst(n)) => WVal::WBytes(word_run(ctx, st, t, rn, *n)?),
                    _ => return None,
                }
            }
        };
        env.insert(a.name.clone(), v);
    }
    Some(env)
}

pub fn need_covered(ctx: &FnCtx<'_>, what: &str) -> bool {
    ctx.fn_decl.needs.iter().any(|h| ctx.table.covers(h, what))
}

pub fn check_instr_need(ctx: &FnCtx<'_>, need: Option<&str>) -> Result<(), String> {
    if let Some(what) = need {
        if !need_covered(ctx, what) {
            return Err(format!(
                "instruction needs `{what}` of the processor, which this function's contract does not cover"
            ));
        }
    }
    Ok(())
}

pub fn needs_of(ctx: &FnCtx<'_>, c: &FnDecl) -> Result<(), String> {
    match c.needs.iter().find(|w| !need_covered(ctx, w)) {
        Some(w) => Err(format!("callee `{}` needs CPU feature `{w}` not declared by caller", c.name)),
        None => Ok(()),
    }
}

fn bytes_const_part(
    ctx: &FnCtx<'_>,
    st: &SymState,
    rn: &str,
    n: usize,
) -> Option<(String, usize)> {
    let reg_row = st.regs.get(rn)?;
    for (i, a) in ctx.fn_decl.args.iter().enumerate() {
        if let ArgKind::BytesConst(n0) = a.kind {
            if let Some(r0_nm) = ctx.arg_regs.get(i) {
                if let Some(r0_row) = ctx.entry_regs.get(r0_nm) {
                    let diff = r_sub(reg_row, r0_row);
                    if diff.v.is_empty() && !diff.c.is_negative() {
                        if let Some(c0) = diff.c.to_usize() {
                            if c0.checked_add(n).is_some_and(|end| end <= n0) {
                                return Some((a.name.clone(), c0));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Every number that a called function's contract bounds at entry, in an array it is given, is below that bound: where this function may only read the array,
/// by its own contract; where it may write it, or in its frame, by what is known of these bytes. (`Core.callRegBoundsOk`)
fn call_reg_bounds_ok(
    ctx: &FnCtx<'_>, c: &FnDecl, c_arg_regs: &[String], st: &SymState, stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (x, o, size, bound) in &c.reg_bounds {
        let given: Vec<(&String, usize)> =
            c.args.iter().zip(c_arg_regs).filter(|(a, _)| a.name == *x).filter_map(|(a, r)| Some((r, filled(&a.kind)?))).collect();
        if given.is_empty() {
            return Err("rbelow names no array of a fixed length that holds something at entry".to_string());
        }
        for (rn, n) in given {
            if !o.checked_add(*size).is_some_and(|end| end <= n) {
                return Err("rbelow extends past its array".to_string());
            }
            if let Some((x0, c0)) = bytes_const_part(ctx, st, rn, n) {
                if ctx.fn_decl.reg_bounds.iter().any(|(x1, o1, s1, b1)| *x1 == x0 && *o1 == c0 + o && s1 == size && b1 <= bound) {
                    continue;
                }
                return Err("a called function bounds a field in a read-only buffer that is not bounded in this function's contract".to_string());
            }
            let Some((area, at)) = array_place(ctx, st, rn, n) else {
                return Err("a called function bounds a field in memory that is not known to lie below that bound".to_string());
            };
            if *size == 0 {
                return Err("a called function bounds a number of no bytes".to_string());
            }
            check_below(ctx, st, area, &(Int::from(at) + *o), *size, bound, stream)?;
        }
    }
    Ok(())
}

pub fn validate_calling_conv(fn_decl: &FnDecl) -> Result<(), String> {
    let is_arm = fn_decl.machine == "arm64";
    let reg_names = if is_arm { ARM_REGS } else { X86_REGS };
    let sp_reg = if is_arm { "sp" } else { "rsp" };
    let ret_reg = callee_ret_reg(is_arm, fn_decl);
    if fn_decl.result.is_some() && fn_decl.retreg.is_some() {
        return Err("a named result cannot override its return register".to_string());
    }
    if !reg_names.contains(&ret_reg.as_str()) {
        return Err(format!("invalid custom calling convention: unknown return register `{ret_reg}`"));
    }
    if ret_reg == sp_reg || (is_arm && ret_reg == "x30") {
        return Err(format!("invalid custom calling convention: return register `{ret_reg}` is SP/LINK"));
    }
    if let Some(ref ars) = fn_decl.argregs {
        let mut seen = HashSet::new();
        for r in ars {
            if !reg_names.contains(&r.as_str()) {
                return Err(format!("invalid custom calling convention: unknown arg register `{r}`"));
            }
            if r == sp_reg || (is_arm && r == "x30") {
                return Err(format!("invalid custom calling convention: arg register `{r}` is SP/LINK"));
            }
            if !seen.insert(r.as_str()) {
                return Err(format!("invalid custom calling convention: duplicate arg register `{r}`"));
            }
        }
    }
    let has_ret = fn_decl.returns.is_some() || fn_decl.result.is_some();
    // as Lean's `callingOk`: a function that gives a number does not keep the register it gives it in
    if has_ret && fn_decl.keeps.is_none() && (if is_arm { ARM_CALLEE_SAVED } else { X86_CALLEE_SAVED }).contains(&ret_reg.as_str()) {
        return Err(format!("invalid custom calling convention: return register `{ret_reg}` is one that the function keeps"));
    }
    if let Some(ref ks) = fn_decl.keeps {
        let mut seen = HashSet::new();
        for r in ks {
            if !reg_names.contains(&r.as_str()) {
                return Err(format!("invalid custom calling convention: unknown kept register `{r}`"));
            }
            if r == sp_reg || (is_arm && r == "x30") {
                return Err(format!("invalid custom calling convention: kept register `{r}` is SP/LINK"));
            }
            if has_ret && *r == ret_reg {
                return Err(format!("invalid custom calling convention: return register `{ret_reg}` listed in `keeps`"));
            }
            if !seen.insert(r.as_str()) {
                return Err(format!("invalid custom calling convention: duplicate kept register `{r}`"));
            }
        }
    }
    if let Some(ref kv) = fn_decl.keeps_vec {
        let mut seen = HashSet::new();
        for v in kv {
            let Some(idx) = vec_reg_index(v) else {
                return Err(format!("invalid custom calling convention: unknown vector register `{v}` in `keepsvec`"));
            };
            if !seen.insert(idx) {
                return Err(format!("invalid custom calling convention: duplicate vector register `{v}` in `keepsvec`"));
            }
        }
    }
    Ok(())
}

pub fn callee_keeps_vec_set(is_arm: bool, c: &FnDecl) -> HashSet<usize> {
    if let Some(ref kv) = c.keeps_vec {
        kv.iter().filter_map(|v| vec_reg_index(v)).collect()
    } else if is_arm {
        (8..16).collect()
    } else {
        HashSet::new()
    }
}

fn clobber_regs(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_keeps: &HashSet<String>,
    st: &mut SymState,
    reg_base: usize,
) {
    for (r_idx, &r) in ctx.reg_names.iter().enumerate() {
        if r != ctx.sp_reg && !c_keeps.contains(r) {
            let rv_i = r_var(reg_base + r_idx);
            st.regs.insert(r.to_string(), rv_i.clone());
            st.facts.push(rv_i.clone());
            st.facts.push(r_sub(&r_const_u64(M64_U64), &rv_i));
            st.marks.insert(r.to_string(), true);
        }
    }
    st.clobber_flags();
    let c_kv = callee_keeps_vec_set(ctx.is_arm, c);
    st.vec.clear();
    st.low_clean.retain(|r| c_keeps.contains(r));
    st.vec_intact.retain(|vr| c_kv.contains(vr));
}

/// What one of the things that a promise speaks of is as a value of the contract. Words are what stands in the frame where
/// they do.
fn key_to_spec_val(ctx: &FnCtx<'_>, st: &SymState, k: &FlatKey) -> Option<SpecVal> {
    match k {
        FlatKey::Num(r) => Some(SpecVal::Row(r.clone())),
        FlatKey::Span(b_reg, off, len) => {
            let name = name_of_region(ctx, *b_reg)?;
            if *off == r_const_i64(0) && *len == ctx.buf_len[&name] {
                Some(SpecVal::Buf(name))
            } else {
                Some(SpecVal::Slice(name, off.clone(), len.clone()))
            }
        }
        FlatKey::WBytes(ids) => st
            .mem
            .iter()
            .find_map(|p| {
                let at = number(&p.lo).filter(|_| p.area == Area::Frame && p.says.contains(&Says::Words(ids.clone())))?;
                if st.words_at(Area::Frame, at, ids.len()).as_ref() != Some(ids) {
                    return None;
                }
                value_at(ctx, &st.facts, Area::Frame, &p.lo, 4 * ids.len(), true, &st.mem).map(|(v, _)| v)
            })
            .or_else(|| {
                let vs: Option<Vec<SpecVal>> = ids
                    .iter()
                    .map(|&id| match st.tab.arr.get(id) {
                        Some(WordNode::Atom(r)) => {
                            if is_word32_row(st, r) {
                                Some(SpecVal::Row(r.clone()))
                            } else {
                                st.divided(r, &Int::from(W32_U64)).map(|(_, rem)| SpecVal::Row(rem))
                            }
                        }
                        _ => None,
                    })
                    .collect();
                vs.map(|vs| made_items(vs, 4))
            }),
        _ => None,
    }
}

/// What a called function's contract says of `n` of the words it writes, from number `lo` of them on: they are
/// what the definition `g` gives of the things `keys` stands for.
pub(crate) struct CallPromise<'a> {
    lo: usize,
    n: usize,
    g: &'a str,
    keys: Vec<FlatKey>,
}

/// One such promise, `g` used with `args`: its things are worked out in the state at the call.
pub(crate) fn call_promise<'a>(
    ctx: &FnCtx<'_>,
    st: &SymState,
    wenv: &HashMap<String, WVal>,
    (lo, n): (usize, usize),
    (g, args): (&'a str, &[SExpr]),
) -> Result<CallPromise<'a>, String> {
    let def = ctx
        .defs
        .get(g)
        .filter(|_| !is_native(g))
        .ok_or("a called function's `ensures` that is not what a definition gives: not here yet")?;
    let keys = args
        .iter()
        .map(|a| weval(ctx, &st.tab, st, wenv, a, 1000))
        .collect::<Option<Vec<_>>>()
        .and_then(|vs| {
            let bvs: Vec<WVal> = vs.iter().map(|v| byte_num(ctx, st, v.clone())).collect();
            flat_keys(&st.tab, st, &bvs)
        })
        .filter(|ks| ks.iter().all(|k| key_ok(k, st.nvars, st.tab.arr.len())))
        .ok_or("what a called function's contract says of its arguments is not followed")?;
    if keys.len() != def.params.len() {
        return Err("a called function's contract uses a definition with another number of things".to_string());
    }
    Ok(CallPromise { lo, n, g, keys })
}

/// `count` words are new unknowns, and of each promise it is known what it says of its words. Gives their terms. (`Sym.newWords`)
pub(crate) fn new_words(st: &mut SymState, count: usize, promises: Vec<CallPromise<'_>>, bytes: bool) -> Vec<usize> {
    let base = st.nvars;
    let ids: Vec<usize> = (0..count).map(|k| st.tab.w_atom(&r_var(base + k))).collect();
    st.nvars += count;
    st.fresh_words(base, count);
    for p in promises.into_iter().rev() {
        st.known_calls.add(p.g, p.keys, KnownCall { bytes, ids: ids[p.lo..p.lo + p.n].to_vec() });
    }
    ids
}

/// The bounds that the contract states of numbers in the run written, which begins at `at`.
fn bounds_at(c: &FnDecl, runs: &CalleeRuns, at: i64) -> Vec<(Int, usize, Int)> {
    let [(run, _, n)] = runs.outs.as_slice() else { return Vec::new() };
    c.out_bounds
        .iter()
        .filter(|(x, k, size, _)| x == run && k.checked_add(*size).is_some_and(|end| end <= *n))
        .map(|(_, k, size, bound)| (Int::from(at) + k, *size, bound.clone()))
        .collect()
}

/// What else is so of the bytes that a call has written, beside the words that they are: they are the list which the definition of its promise makes thing by
/// thing; or, in the frame, what that definition gives, as one value. (`Core.callSays`)
fn call_says(ctx: &FnCtx<'_>, st: &SymState, c: &FnDecl, runs: &CalleeRuns, t: &Target, p: &CallPromise<'_>) -> Vec<Says> {
    let Some(vs) = p.keys.iter().map(|k| key_to_spec_val(ctx, st, k)).collect::<Option<Vec<_>>>() else {
        return Vec::new();
    };
    let start = r_const_i64(t.at);
    match made_by(ctx, p.g, &vs).filter(|l| l.bytes() == t.n) {
        Some(list) => vec![Says::Made(list, Some((p.g.to_string(), vs)), start)],
        None => {
            let mut out = if t.area == Area::Frame && out_callee_of(c, runs).is_some() {
                vec![Says::Value(SpecVal::MutCall(t.n, p.g.to_string(), vs.clone()), start.clone())]
            } else {
                Vec::new()
            };
            if let Some(list) = made_by_call(ctx, p.g, &vs).filter(|l| l.bytes() == t.n) {
                out.push(Says::Made(list, None, start));
            }
            out
        }
    }
}

fn call_says_w(ctx: &FnCtx<'_>, st: &SymState, t: &Target, promises: &[CallPromise<'_>]) -> Vec<Says> {
    let [p] = promises else { return Vec::new() };
    if p.lo != 0 || 4 * p.n != t.n {
        return Vec::new();
    }
    let Some(vs) = p.keys.iter().map(|k| key_to_spec_val(ctx, st, k)).collect::<Option<Vec<_>>>() else {
        return Vec::new();
    };
    match made_by_words(ctx, p.g, &vs).filter(|l| l.bytes() == t.n) {
        Some(list) => vec![Says::Made(list, None, r_const_i64(t.at))],
        None => Vec::new(),
    }
}

fn entail_below(
    c: &FnDecl,
    cenv_num: &HashMap<String, Row>,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (anm, bnd) in &c.below {
        // (of a word it is known that it is below 2^32)
        if let Some(v) = cenv_num.get(anm).filter(|v| *bnd < Int::from(W32_U64) || !is_word32_row(st, v)) {
            entail(&st.facts, &r_sub(&r_const(bnd - Int::one()), v), stream)?;
        }
    }
    Ok(())
}

pub fn callee_arg_regs(is_arm: bool, c: &FnDecl) -> Vec<String> {
    if let Some(ref rs) = c.argregs {
        rs.clone()
    } else if is_arm {
        ARM_ARGS.iter().map(|s| (*s).to_string()).collect()
    } else {
        X86_ARGS.iter().map(|s| (*s).to_string()).collect()
    }
}

/// The registers that a function keeps, in the order of Lean's `Contract.keeps`: its `keeps`, or those of its machine.
pub fn callee_keeps_list(is_arm: bool, c: &FnDecl) -> Vec<String> {
    match &c.keeps {
        Some(ks) => ks.clone(),
        None => (if is_arm { ARM_CALLEE_SAVED } else { X86_CALLEE_SAVED }).iter().map(|s| (*s).to_string()).collect(),
    }
}

pub fn callee_keeps_set(is_arm: bool, c: &FnDecl) -> HashSet<String> {
    callee_keeps_list(is_arm, c).into_iter().collect()
}

pub fn callee_ret_reg(is_arm: bool, c: &FnDecl) -> String {
    if let Some(ref rr) = c.retreg {
        rr.clone()
    } else if is_arm {
        "x0".to_string()
    } else {
        "rax".to_string()
    }
}

/// These bytes of the frame are known not to depend on what is kept out of the trace.
fn quiet_frame(st: &SymState, at: i64, n: usize) -> bool {
    quiet_at(&st.facts, Area::Frame, &st.mem, &r_const_i64(at), &r_const(Int::from(at) + n))
}

fn run_clean_bytes(
    ctx: &FnCtx<'_>,
    st: &SymState,
    rn: &str,
    kind: &ArgKind,
    rmap: &HashMap<String, String>,
) -> bool {
    if st.marks[rn] {
        return false;
    }
    let Some((lrow, lrn_opt)) = bytes_len_row(kind, rmap, &st.regs) else {
        return false;
    };
    if let Some(ref lrn) = lrn_opt {
        if st.marks[lrn] {
            return false;
        }
    }
    if let Some(match_b) = find_run_slice(ctx, st, rn, &lrow) {
        return match match_b {
            SpecVal::Buf(b) | SpecVal::Slice(b, _, _) => ctx.buf_clean.get(&b).copied().unwrap_or(false),
            _ => false,
        };
    }
    if let ArgKind::BytesConst(cnt) | ArgKind::Fixed(cnt) = kind {
        let here = |at: &i64| ctx.cur_sp_off(st).is_some_and(|sp| sp <= *at) && quiet_frame(st, *at, *cnt);
        return frame_at_reg(ctx, st, rn).as_ref().is_some_and(here) || caller_mut_at(ctx, st, rn, *cnt).is_some_and(|m| m.3);
    }
    false
}

/// One complete byte promise, evaluated in the entry environment.
fn byte_output<'a>(c: &'a FnDecl, runs: &'a CalleeRuns) -> Option<(&'a str, &'a str, usize, &'a SExpr)> {
    let [(out, r, n)] = runs.outs.as_slice() else { return None };
    let [(name, lo, hi, value)] = c.ensures.as_slice() else { return None };
    let num = |k: usize| SExpr::List(vec![SExpr::Atom("num".into()), SExpr::Atom(k.to_string())]);
    if c.result.is_some() || name != out || *lo != num(0) || *hi != num(*n) {
        return None;
    }
    Some((out, r, *n, value))
}

/// A called function writes one run, and what its contract says of all of it depends on nothing that is kept out of the trace.
fn writes_quiet(c: &FnDecl, runs: &CalleeRuns) -> bool {
    if c.ensuresw.is_empty() {
        byte_output(c, runs).is_some_and(|(_, _, _, value)| fn_trace_clean(c, value))
    } else if c.ensures.is_empty() && c.result.is_none() {
        match (runs.outs.as_slice(), c.ensuresw.as_slice()) {
            ([(out, _, _)], [(erun, None, value)]) if erun == out => fn_trace_clean(c, value),
            _ => false,
        }
    } else {
        false
    }
}

/// The array that a called function may change: all of a run whose whole value this function's contract speaks of, or `n` bytes
/// of the frame. Where it is, what it holds as one value, and whether that is known not to depend on values kept out of the
/// trace.
fn caller_mut_at(ctx: &FnCtx<'_>, st: &SymState, rn: &str, n: usize) -> Option<(Area, i64, SpecVal, bool)> {
    let (area, at) = match find_in_runs(&st.regs[rn], &ctx.outs_list) {
        Some((w, off, size)) if ctx.mut_run(w) && number(&off)?.is_zero() && size == n => (Area::Out(w), 0),
        Some(_) => return None,
        None => (Area::Frame, frame_at_reg(ctx, st, rn).filter(|&at| in_frame(ctx, st, at, n))?),
    };
    let (v, quiet) = value_at(ctx, &st.facts, area, &r_const_i64(at), n, false, &st.mem)?;
    Some((area, at, v, quiet))
}

/// The one array that a called function changes, where its contract says what all of it is. (`Core.mutCalleeOf`)
fn mut_callee_of<'a>(c: &'a FnDecl, runs: &'a CalleeRuns) -> Option<(&'a str, usize, &'a SExpr)> {
    let (_, r, n, value) = byte_output(c, runs)?;
    (runs.inouts == runs.outs && c.ensuresw.is_empty() && n > 0).then_some((r, n, value))
}

/// The one array that a called function writes and does not read, where its contract says what all of it is. (`Core.outCalleeOf`)
fn out_callee_of<'a>(c: &'a FnDecl, runs: &'a CalleeRuns) -> Option<(&'a str, usize, &'a SExpr)> {
    let (_, r, n, value) = byte_output(c, runs)?;
    (runs.inouts.is_empty() && c.ensuresw.is_empty() && n > 0).then_some((r, n, value))
}

/// Where the `n` bytes lie that a called function is given to write: in a run given to write, or in the frame, above the stack pointer. (`Core.arrayPlace`)
fn array_place(ctx: &FnCtx<'_>, st: &SymState, r: &str, n: usize) -> Option<(Area, i64)> {
    let Some((w, off, size)) = find_in_runs(&st.regs[r], &ctx.outs_list) else {
        return Some((Area::Frame, frame_at_reg(ctx, st, r).filter(|&at| in_frame(ctx, st, at, n))?));
    };
    let at = number(&off)?.to_usize().filter(|at| at.checked_add(n).is_some_and(|end| end <= size))?;
    Some((Area::Out(w), at as i64))
}

fn frame_read_disjoint(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    cw: i64,
    n: usize,
) -> bool {
    let cw128 = cw as i128;
    let hi128 = cw128 + (n as i128);
    let rmap: HashMap<&str, &str> = c.args.iter().zip(c_arg_regs).map(|(a, r)| (a.name.as_str(), r.as_str())).collect();
    c.args.iter().zip(c_arg_regs).all(|(a, ri)| {
        let ni = match &a.kind {
            ArgKind::BytesConst(ni) | ArgKind::Fixed(ni) => Some(*ni),
            ArgKind::Bytes(alen) => rmap.get(alen.as_str()).and_then(|lr| number(&st.regs[*lr])).and_then(|v| v.to_usize()),
            _ => None,
        };
        match (ni, frame_at_reg(ctx, st, ri)) {
            (Some(ni), Some(cf)) => {
                let cf128 = cf as i128;
                cf128 + (ni as i128) <= cw128 || hi128 <= cf128
            }
            _ => true,
        }
    })
}

fn call_arg_clean(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    rmap: &HashMap<String, String>,
    x: &str,
) -> bool {
    for (i, a) in c.args.iter().enumerate() {
        if a.name != x {
            continue;
        }
        let rn = &c_arg_regs[i];
        return match &a.kind {
            ArgKind::Number => !st.marks[rn],
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) | ArgKind::Fixed(_) => run_clean_bytes(ctx, st, rn, &a.kind, rmap),
            ArgKind::Inout(cnt) => !st.marks[rn] && caller_mut_at(ctx, st, rn, *cnt).is_some_and(|m| m.3),
            ArgKind::Out(_) => false,
        };
    }
    false
}

fn call_all_clean(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    rmap: &HashMap<String, String>,
    bound: &[&str],
    e: &SExpr,
) -> bool {
    sexpr_all_clean(
        e,
        bound,
        true,
        &|_, _| false,
        &|x| call_arg_clean(ctx, st, c, c_arg_regs, rmap, x),
    )
}

fn call_arg_expr(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    rmap: &HashMap<String, String>,
    x: &str,
) -> Option<SExpr> {
    for (i, a) in c.args.iter().enumerate() {
        if a.name != x {
            continue;
        }
        let rn = &c_arg_regs[i];
        return match &a.kind {
            ArgKind::Number => {
                let r = &st.regs[rn];
                if r.v.is_empty() && !r.c.is_negative() {
                    return Some(SExpr::List(vec![
                        SExpr::Atom("num".to_string()),
                        SExpr::Atom(r.c.to_string()),
                    ]));
                }
                for (ca_idx, ca) in ctx.fn_decl.args.iter().enumerate() {
                    if matches!(ca.kind, ArgKind::Number) {
                        if r == &ctx.entry_regs[&ctx.arg_regs[ca_idx]] {
                            return Some(SExpr::List(vec![
                                SExpr::Atom("name".to_string()),
                                SExpr::Atom(ca.name.clone()),
                            ]));
                        }
                    }
                }
                None
            }
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) | ArgKind::Fixed(_) => {
                let (lrow, _) = bytes_len_row(&a.kind, rmap, &st.regs)?;
                match find_run_slice(ctx, st, rn, &lrow)? {
                    SpecVal::Buf(b) => Some(SExpr::List(vec![
                        SExpr::Atom("name".to_string()),
                        SExpr::Atom(b),
                    ])),
                    _ => None,
                }
            }
            _ => None,
        };
    }
    None
}

fn subst_call_expr(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    rmap: &HashMap<String, String>,
    bound: &[&str],
    e: &SExpr,
) -> Option<SExpr> {
    let items = e.as_list()?;
    let tag = items.first()?.as_atom()?;
    match tag {
        "num" | "nil" => Some(e.clone()),
        "name" => {
            let x = items.get(1)?.as_atom()?;
            if bound.contains(&x) {
                return Some(e.clone());
            }
            let sub = call_arg_expr(ctx, st, c, c_arg_regs, rmap, x)?;
            if let Some(sub_items) = sub.as_list() {
                if sub_items.len() == 2 && sub_items[0].as_atom() == Some("name") {
                    if let Some(y) = sub_items[1].as_atom() {
                        if bound.contains(&y) {
                            return None;
                        }
                    }
                }
            }
            Some(sub)
        }
        "bin" if items.len() == 4 => Some(SExpr::List(vec![
            items[0].clone(),
            items[1].clone(),
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[2])?,
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[3])?,
        ])),
        "ifx" if items.len() == 4 => Some(SExpr::List(vec![
            items[0].clone(),
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[1])?,
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[2])?,
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[3])?,
        ])),
        "index" if items.len() == 3 => Some(SExpr::List(vec![
            items[0].clone(),
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[1])?,
            subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, &items[2])?,
        ])),
        "call" if items.len() >= 2 => {
            let mut out = vec![items[0].clone(), items[1].clone()];
            for a in &items[2..] {
                out.push(subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, a)?);
            }
            Some(SExpr::List(out))
        }
        _ => None,
    }
}

fn call_expr_clean(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    rmap: &HashMap<String, String>,
    e: &SExpr,
) -> bool {
    if call_all_clean(ctx, st, c, c_arg_regs, rmap, &[], e) {
        return true;
    }
    if !ctx.has_select {
        if let Some(sub) = subst_call_expr(ctx, st, c, c_arg_regs, rmap, &[], e) {
            return ctx.trace_clean(&sub);
        }
    }
    false
}

fn check_call_quiet_with_hidden(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    cruns: &CalleeRuns,
    hidden: &HashSet<String>,
    callee_nm: &str,
) -> Result<(), String> {
    for (i, a) in c.args.iter().enumerate() {
        let rn = &c_arg_regs[i];
        let reason = |kind: &str| {
            format!(
                "callee `{callee_nm}`: {kind} `{}` may depend on values kept out of the trace by the caller",
                a.name
            )
        };
        if !matches!(a.kind, ArgKind::Number) && st.marks[rn] {
            return Err(reason("pointer arg"));
        }
        match &a.kind {
            ArgKind::Number => {
                if (!hidden.contains(&a.name) || c.is_region_len(&a.name)) && st.marks[rn] {
                    return Err(reason("trace arg"));
                }
            }
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) | ArgKind::Fixed(_) => {
                if !hidden.contains(&a.name) && !run_clean_bytes(ctx, st, rn, &a.kind, &cruns.rmap) {
                    return Err(reason("buffer"));
                }
            }
            ArgKind::Inout(cnt) => {
                if !hidden.contains(&a.name) {
                    let quiet = match caller_mut_at(ctx, st, rn, *cnt) {
                        Some((_, _, _, quiet)) => quiet,
                        None => frame_at_reg(ctx, st, rn).is_some_and(|at| quiet_frame(st, at, *cnt)),
                    };
                    if !quiet {
                        return Err(reason("mutable buffer"));
                    }
                }
            }
            _ => {}
        }
    }
    for te in &c.trace_exprs {
        if !call_expr_clean(ctx, st, c, c_arg_regs, &cruns.rmap, te) {
            return Err(format!(
                "callee `{callee_nm}`: trace expression may depend on values kept out of the trace by the caller"
            ));
        }
    }
    Ok(())
}

fn call_returns_clean(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
    cruns: &CalleeRuns,
    callee_nm: &str,
) -> bool {
    if let Some(ref e) = c.returns {
        return call_expr_clean(ctx, st, c, c_arg_regs, &cruns.rmap, e);
    }
    if c.result.is_some() {
        if let Some(ref rh) = c.result_dep {
            let rh_set: HashSet<String> = rh.iter().cloned().collect();
            return check_call_quiet_with_hidden(ctx, st, c, c_arg_regs, cruns, &rh_set, callee_nm)
                .is_ok();
        }
        return true;
    }
    false
}

fn out_mut_read_safe(ctx: &FnCtx<'_>, st: &SymState, runs: &CalleeRuns, w: usize) -> bool {
    runs.outs.iter().all(|(_, ro, _)| match find_in_runs(&st.regs[ro], &ctx.outs_list) {
        Some((w2, _, _)) => w2 != w,
        None => frame_at_reg(ctx, st, ro).is_some(),
    })
}

fn made_items(vs: Vec<SpecVal>, eb: usize) -> SpecVal {
    let count = vs.len();
    if let Some(SpecVal::Row(first)) = vs.first() {
        if vs[1..].iter().all(|v| matches!(v, SpecVal::Row(r) if r == first)) {
            let body = SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom("v".to_string())]);
            return SpecVal::Made(Rc::new(Each {
                env: vec![("v".to_string(), SpecVal::Row(first.clone()))],
                x: "x".to_string(),
                body,
                count,
                elem: eb,
            }));
        }
    }
    let body = SExpr::List(vec![
        SExpr::Atom("index".to_string()),
        SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom("a".to_string())]),
        SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom("x".to_string())]),
    ]);
    SpecVal::Made(Rc::new(Each { env: vec![("a".to_string(), SpecVal::Items(vs))], x: "x".to_string(), body, count, elem: eb }))
}

fn sym_byte_lane_call(st: &mut SymState, v: &Row, lane: usize) -> Row {
    let mut cur = v.clone();
    let m = Int::from(256u32);
    for _ in 0..lane {
        let (q, _) = quot_rem(&cur, &m, st, true);
        cur = q;
    }
    let (_, r) = quot_rem(&cur, &m, st, true);
    r
}

fn sym_top_byte_call(st: &mut SymState, v: &Row, lane: usize) -> Row {
    let mut cur = v.clone();
    let m = Int::from(256u32);
    for _ in 0..lane {
        let (q, _) = quot_rem(&cur, &m, st, true);
        cur = q;
    }
    cur
}

fn frame_uniform(st: &SymState, cw: i64, n: usize) -> Option<SpecVal> {
    for eb in [8usize, 4, 2, 1] {
        if n % eb != 0 { continue; }
        let count = n / eb;
        let max_v = if eb < 8 { Some((Int::one() << (8 * eb)) - 1) } else { None };
        let mut vs = Vec::with_capacity(count);
        let mut ok = true;
        for i in 0..count {
            let lo = cw + (eb * i) as i64;
            let lo_r = r_const_i64(lo);
            let hi_r = r_const_i64(lo + eb as i64);
            let Some(p) = whole_at(&st.facts, Area::Frame, &st.mem, &lo_r, &hi_r) else { ok = false; break; };
            if number(&p.lo) != Some(&Int::from(lo)) || number(&p.len) != Some(&Int::from(eb)) { ok = false; break; }
            let Some(r) = p.num() else { ok = false; break; };
            if let Some(ref mv) = max_v {
                if !st.facts.plain_below(r, mv) { ok = false; break; }
            }
            vs.push(SpecVal::Row(r.clone()));
        }
        if ok { return Some(made_items(vs, eb)); }
    }
    None
}

fn frame_byte_piece(facts: &FactList, pos: i64, mem: &[Piece]) -> Option<Option<(i64, usize, Row)>> {
    let lo = r_const_i64(pos);
    let hi = r_const_i64(pos + 1);
    for p in mem {
        if p.area != Area::Frame || p.apart(facts, &lo, &hi) { continue; }
        let (Some(o), Some(w), Some(r)) = (number(&p.lo).and_then(|v| v.to_i64()), number(&p.len).and_then(|v| v.to_usize()), p.num()) else {
            return Some(None);
        };
        if matches!(w, 1 | 2 | 4 | 8) && o <= pos && pos < o + w as i64 {
            return Some(Some((o, w, r.clone())));
        }
        return Some(None);
    }
    None
}

fn frame_arg(st: &mut SymState, cw: i64, n: usize, alloc: bool) -> Option<SpecVal> {
    if let Some(v) = frame_uniform(st, cw, n) {
        return Some(v);
    }
    if !alloc || n > 64 { return None; }
    let saved = st.clone();
    let mut bs = Vec::with_capacity(n);
    let mut gap = 0usize;
    let mut hit = false;
    for k in 0..n {
        let pos = cw + k as i64;
        match frame_byte_piece(&st.facts, pos, &st.mem) {
            None => {
                gap += 1;
                if gap >= 8 { *st = saved; return None; }
                let v = st.nvars;
                st.nvars += 1;
                let r = r_var(v);
                st.facts.push(r.clone());
                st.facts.push(r_sub(&r_const_u64(255), &r));
                bs.push(SpecVal::Row(r));
            }
            Some(None) => { *st = saved; return None; }
            Some(Some((o, w, r))) => {
                gap = 0;
                hit = true;
                let lane = (pos - o) as usize;
                let b = if let Some(c) = number(&r) {
                    let v = if c.is_negative() { Int::zero() } else { (c >> (8 * lane)) & Int::from(255u32) };
                    r_const(v)
                } else {
                    let top_ok = lane + 1 == w
                        && (w == 8 || st.facts.plain_below(&r, &((Int::one() << (8 * w)) - 1)));
                    if top_ok {
                        let q = sym_top_byte_call(st, &r, lane);
                        let hi = r_sub(&r_const_u64(255), &q);
                        if !st.facts.plain(&q) { st.facts.push(q.clone()); }
                        if !st.facts.plain(&hi) { st.facts.push(hi); }
                        q
                    } else {
                        sym_byte_lane_call(st, &r, lane)
                    }
                };
                bs.push(SpecVal::Row(b));
            }
        }
    }
    if !hit { *st = saved; return None; }
    Some(made_items(bs, 1))
}

/// What a called function is given to read: one of the runs this function was itself given, whole or a part that is seen to lie
/// in it; and, of a fixed count, the value that stands there in the frame (as a whole or assembled from stores), or an array
/// that this function may change and the called one does not.
fn read_arg(ctx: &FnCtx<'_>, st: &mut SymState, kind: &ArgKind, rn: &str, runs: &CalleeRuns, alloc: bool) -> Option<SpecVal> {
    let (len, _) = bytes_len_row(kind, &runs.rmap, &st.regs)?;
    if let Some(v) = find_run_slice(ctx, st, rn, &len) {
        return Some(v);
    }
    let n = match *kind {
        ArgKind::BytesConst(n) | ArgKind::Fixed(n) => n,
        ArgKind::Bytes(_) => number(&len)?.to_usize()?,
        _ => return None,
    };
    if let Some(at) = frame_at_reg(ctx, st, rn).filter(|&at| in_frame(ctx, st, at, n)) {
        if let Some((v, _)) = value_at(ctx, &st.facts, Area::Frame, &r_const_i64(at), n, true, &st.mem) {
            return Some(v);
        }
        if let Some(v) = frame_arg(st, at, n, alloc) {
            return Some(v);
        }
    }
    match caller_mut_at(ctx, st, rn, n)? {
        (Area::Out(w), _, v, _) if out_mut_read_safe(ctx, st, runs, w) => Some(v),
        _ => None,
    }
}

fn intern_fixed_inputs(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    c: &FnDecl,
    c_arg_regs: &[String],
) -> Result<(), String> {
    for (i, a) in c.args.iter().enumerate() {
        if let ArgKind::Fixed(cnt) = a.kind {
            if let Some((base, off)) = fixed_part(ctx, st, &c_arg_regs[i], cnt).filter(|(_, off)| off % 4 == 0) {
                for k in 0..cnt / 4 {
                    st.tab.intern(WordNode::Input(base, off / 4 + k));
                }
            }
        }
    }
    Ok(())
}

impl ResultRange {
    /// In certificate order, both for the producer of the result and its consumers.
    pub fn rows(self, value: &Row) -> impl Iterator<Item = Row> {
        let upper = self.hi.map(|hi| r_sub(&r_const_u64(hi - 1), value));
        let lower = (self.lo != 0).then(|| r_sub(value, &r_const_u64(self.lo)));
        upper.into_iter().chain(lower)
    }
}

fn scalar_env(
    ctx: &FnCtx<'_>, st: &mut SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, alloc: bool,
) -> Result<HashMap<String, SpecVal>, String> {
    let mut env = HashMap::new();
    for (a, rn) in c.args.iter().zip(regs) {
        let val = match &a.kind {
            ArgKind::Out(_) => continue,
            ArgKind::Number => Some(SpecVal::Row(st.regs[rn].clone())),
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) | ArgKind::Fixed(_) => read_arg(ctx, st, &a.kind, rn, runs, alloc),
            ArgKind::Inout(cnt) => caller_mut_at(ctx, st, rn, *cnt).map(|(_, _, v, _)| v),
        };
        env.insert(a.name.clone(), val.ok_or_else(|| format!("what a called function is given as `{}` is not known as one array", a.name))?);
    }
    Ok(env)
}

/// Bind the equation in the entry environment to the register *after* the call.
fn assume_result(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    cenv: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if c.returns.is_none() && c.result.is_none() {
        return Ok(());
    }
    let reg = callee_ret_reg(ctx.is_arm, c);
    let rv = st.regs[&reg].clone();
    st.facts.extend_rows(c.ret_range.rows(&rv));
    // a number that has a name already, or is a constant, is what the register holds from here on; of any other the two are equal (`Core.Sym.returned`)
    if let Some(expr) = &c.returns {
        let val = eval_sexpr_assume(ctx, expr, cenv, st, Some(stream))?;
        let equal = match val {
            SpecVal::Row(row) if row.v.is_empty() || r_var_idx(&row).is_some() => {
                st.facts.extend_rows(c.ret_range.rows(&row));
                st.regs.insert(reg, row);
                None
            }
            SpecVal::Row(row) => Some(row),
            used @ SpecVal::Call(..) => {
                // of a use of a definition the proof says whether it is held (in the result's own row) or opened
                let row = as_num_with_row(ctx, used.clone(), c.ret_range.hi.map(Int::from), st, Some(stream), 64, true, &rv)?;
                st.defined_nat.insert(0, (used.clone(), c.ret_range.hi.map(Int::from)));
                st.eqs.insert(0, (used, SpecVal::Row(rv.clone())));
                (row != rv).then_some(row)
            }
            _ => return Err("a function returns a number".to_string()),
        };
        if let Some(row) = equal {
            st.facts.push(r_sub(&rv, &row));
            st.facts.push(r_sub(&row, &rv));
        }
    }
    Ok(())
}

pub fn ret_post_env(ctx: &FnCtx<'_>, st: &SymState) -> HashMap<String, SpecVal> {
    let mut env = HashMap::new();
    let arg_regs = callee_arg_regs(ctx.is_arm, ctx.fn_decl);
    for (a, rn) in ctx.fn_decl.args.iter().zip(&arg_regs) {
        if matches!(a.kind, ArgKind::Number) {
            env.insert(a.name.clone(), SpecVal::Row(ctx.entry_regs[rn].clone()));
        }
    }
    let has_res = ctx.fn_decl.returns.is_some() || ctx.fn_decl.result.is_some();
    if has_res {
        let rv = SpecVal::Row(st.regs[&ctx.ret_reg].clone());
        env.insert("result".to_string(), rv.clone());
        if let Some(ref rnm) = ctx.fn_decl.result {
            if rnm != "result" {
                env.insert(rnm.clone(), rv);
            }
        }
    }
    env
}

fn call_post_env(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_arg_regs: &[String],
    pre_regs: &HashMap<String, Row>,
    post_st: &SymState,
) -> HashMap<String, SpecVal> {
    let mut env = HashMap::new();
    for (a, rn) in c.args.iter().zip(c_arg_regs) {
        if matches!(a.kind, ArgKind::Number) {
            env.insert(a.name.clone(), SpecVal::Row(pre_regs[rn].clone()));
        }
    }
    let has_res = c.returns.is_some() || c.result.is_some();
    if has_res {
        let ret_reg = callee_ret_reg(ctx.is_arm, c);
        let rv = SpecVal::Row(post_st.regs[&ret_reg].clone());
        env.insert("result".to_string(), rv.clone());
        if let Some(ref rnm) = c.result {
            if rnm != "result" {
                env.insert(rnm.clone(), rv);
            }
        }
    }
    env
}

/// A call, with what every rule for it needs.
struct Call<'a> {
    ctx: &'a FnCtx<'a>,
    c: &'a FnDecl,
    regs: &'a [String],
    keeps: &'a HashSet<String>,
    runs: &'a CalleeRuns,
    /// What its arguments hold at the call, by their names.
    nums: &'a HashMap<String, Row>,
    sp: i64,
    /// What it writes depends on nothing that is kept out of the trace (`writes_quiet`).
    quiet: bool,
}

/// What a call of a function that writes words is taken by: what it writes, what its contract promises of these words (or of
/// their bytes), and what else is so of the bytes written.
struct Plan<'a> {
    t: Target,
    promises: Vec<CallPromise<'a>>,
    bytes: bool,
    says: Vec<Says>,
}

impl<'a> Call<'a> {
    fn env(&self, st: &mut SymState, alloc: bool) -> Result<HashMap<String, SpecVal>, String> {
        scalar_env(self.ctx, st, self.c, self.regs, self.runs, alloc)
    }

    /// The state after the call, before anything is known of what was returned: the registers that the called function keeps are
    /// as before, every other one holds a number of which no more is known; of the frame what lies above the stack pointer stays.
    fn after(&self, st: &mut SymState) {
        let base = st.nvars;
        st.forget_below(&Int::from(self.sp));
        st.nvars += self.ctx.reg_names.len();
        clobber_regs(self.ctx, self.c, self.keeps, st, base);
    }

    /// The same after a function that writes words: each is a new unknown, and of each promise it is known what it says of them.
    fn after_words(&self, st: &mut SymState, plan: Plan<'_>) {
        let Plan { t, promises, bytes, says } = plan;
        self.after(st);
        let ids = new_words(st, t.n / 4, promises, bytes);
        let says = std::iter::once(Says::Words(ids)).chain(says).collect();
        let mut p = Piece::new(t.area, r_const_i64(t.at), r_const_u64(t.n as u64), says, self.quiet);
        p.bounds = bounds_at(self.c, self.runs, t.at);
        st.write(p);
    }

    /// The called function changes an array of bytes, or fills one, and its contract says what that holds then. (`Core.symCallArray`)
    fn change_array(
        &self, st: &mut SymState, (area, at, n, value): (Area, i64, usize, &SExpr), stream: &mut ProofStream<'_>,
    ) -> Result<(), String> {
        if area == Area::Frame && !frame_read_disjoint(self.ctx, st, self.c, self.regs, at, n) {
            return Err("a called function is given bytes of the frame to write that it is given to read too".to_string());
        }
        let env = self.env(st, true)?;
        entail_below(self.c, self.nums, st, stream)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)?;
        promised(self.ctx, &env, st, value, (area, at, n), (bounds_at(self.c, self.runs, at), self.quiet), stream)
    }

    /// The called function writes nothing for its caller. (`Core.symCallPlain`)
    fn number(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let env = self.env(st, true)?;
        entail_below(self.c, self.nums, st, stream)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)
    }

    /// What a call of a function that writes an array of bytes is taken by on words: where the array lies in whole words, every word of what is given to read is
    /// known, and the contract says that the array is what a definition gives of all that. No proof is read here. (`Core.callB`)
    fn byte_plan(&self, st: &SymState, r: &str, n: usize, value: &'a SExpr) -> Option<Plan<'a>> {
        let (ctx, c, runs) = (self.ctx, self.c, self.runs);
        let used = value.definition_use()?;
        let t = match (out_part(ctx, st, r, n), frame_at_reg(ctx, st, r)) {
            (Some((w, at)), _) => Target { area: Area::Out(w), at, n },
            (None, Some(at)) if in_frame(ctx, st, at, n) && at.rem_euclid(8) == 0 && n % 8 == 0 && n <= 2048 => Target { area: Area::Frame, at, n },
            _ => return None,
        };
        let env = callee_words(ctx, st, c, self.regs, runs, &[], &t)?;
        let p = call_promise(ctx, st, &env, (0, n / 4), used).ok()?;
        let says = call_says(ctx, st, c, runs, &t, &p);
        Some(Plan { t, promises: vec![p], bytes: true, says })
    }

    /// The called function writes an array of bytes. On words, each word of it is a new unknown, and what the definition in its contract gives is known to be
    /// the bytes of these words. Where that is not to be had, what was written is the array that the contract says. (`Core.symCallB'`)
    fn bytes(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let (r, n, value) = out_callee_of(self.c, self.runs)
            .ok_or("a called function that writes bytes for its caller, but not one array of which its contract says what all of it holds: not here yet")?;
        let Some(plan) = self.byte_plan(st, r, n, value) else {
            let (area, at) = array_place(self.ctx, st, r, n).ok_or_else(|| {
                format!("a called function is given {n} bytes to write that are not seen to lie in a run given to write, or in the frame in use")
            })?;
            return self.change_array(st, (area, at, n, value), stream);
        };
        entail_below(self.c, self.nums, st, stream)?;
        let env = if self.c.returns.is_some() { self.env(st, false)? } else { HashMap::new() };
        self.after_words(st, plan);
        assume_result(self.ctx, self.c, &env, st, stream)
    }

    /// Where the called function writes `n` bytes in whole words, and the words that it finds there, where its contract speaks of
    /// them (`given`).
    fn word_target(&self, st: &mut SymState, given: bool, r: &str, n: usize) -> Result<(Target, Vec<usize>), String> {
        if let Some(at) = frame_at_reg(self.ctx, st, r) {
            if !in_frame(self.ctx, st, at, n) || n % 8 != 0 {
                return Err("a called function is given to write what is not whole cells of this function's frame".to_string());
            }
            return Ok((Target { area: Area::Frame, at, n }, frame_fill(st, at, n / 4)));
        }
        let found = if given { run_words(self.ctx, st, r, n) } else { out_part(self.ctx, st, r, n).map(|(w, at)| (w, at, Vec::new())) };
        let (w, at, ids) = found.ok_or(
            "a called function is given to write what is not whole words of a run this function may read and write, each of them known",
        )?;
        Ok((Target { area: Area::Out(w), at, n }, ids))
    }

    /// The called function writes a run of words, and may read them. After the call these are new unknowns, of which its contract
    /// says what they are.
    fn words(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let not_here = "a called function that writes for its caller, but not one run of words: not here yet";
        let [(run, r, n)] = self.runs.outs.as_slice() else { return Err(not_here.to_string()) };
        let given = self.runs.inouts == self.runs.outs;
        let speaks = !self.c.ensuresw.is_empty() && self.c.ensuresw.iter().all(|(x, _, _)| x == run);
        if !speaks || !(given || self.runs.inouts.is_empty()) {
            return Err(not_here.to_string());
        }
        let (t, ids) = self.word_target(st, given, r, *n)?;
        intern_fixed_inputs(self.ctx, st, self.c, self.regs)?;
        let env = callee_words(self.ctx, st, self.c, self.regs, self.runs, &ids, &t).ok_or(
            "a called function is given a run that is no part of a run this function was given to read, or that what it writes overlaps",
        )?;
        let mut promises = Vec::with_capacity(self.c.ensuresw.len());
        for (_, part, e) in &self.c.ensuresw {
            let (first, size) = part.unwrap_or((0, *n));
            if first % 4 != 0 || size % 4 != 0 || size == 0 || first > *n || size > *n - first {
                return Err("a called function's `ensures` speaks of what is not whole words within the run it writes".to_string());
            }
            let used = bytes_of_what(e).and_then(SExpr::definition_use).ok_or("a called function's `ensures` that is not what a definition gives: not here yet")?;
            promises.push(call_promise(self.ctx, st, &env, (first / 4, size / 4), used)?);
        }
        let says = call_says_w(self.ctx, st, &t, &promises);
        entail_below(self.c, self.nums, st, stream)?;
        self.after_words(st, Plan { t, promises, bytes: false, says });
        Ok(())
    }

    /// What the called function does with what it is given to write, by its contract: it changes an array, or it writes words, nothing, or an array that it
    /// does not read. (`Core.symCall'`)
    fn run(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let (c, runs) = (self.c, self.runs);
        if let Some((r, n, value)) = mut_callee_of(c, runs) {
            let (area, at, _, _) = caller_mut_at(self.ctx, st, r, n).ok_or_else(|| {
                format!("a called function is given {n} bytes to change that are no `mut` array of this function, whole, and no array in its frame of which it is known what it holds")
            })?;
            return self.change_array(st, (area, at, n, value), stream);
        }
        let bytes = runs.inouts.is_empty() && c.ensuresw.is_empty();
        if bytes && runs.outs.is_empty() && c.ensures.is_empty() {
            return self.number(st, stream);
        }
        call_touch(self.ctx, st, c, self.regs, runs, self.sp);
        if bytes {
            self.bytes(st, stream)
        } else {
            self.words(st, stream)
        }
    }
}

pub fn do_sym_call(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    callee_nm: &str,
    mut st: SymState,
    sp_c: i64,
    extra: i64,
    is_tail: bool,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<SymState>, String> {
    let c_arg_regs = callee_arg_regs(ctx.is_arm, c);
    let c_keeps = callee_keeps_set(ctx.is_arm, c);
    let cruns = c_runs(c, &c_arg_regs)?;
    if st.marks[ctx.sp_reg] {
        return Err("call with stack pointer depending on values kept out of the trace".to_string());
    }

    needs_of(ctx, c)?;
    sym_know(&mut st, stream, 200)?;
    let pre_regs = st.regs.clone();
    let cenv_num: HashMap<String, Row> = c
        .args
        .iter()
        .enumerate()
        .map(|(i, a)| (a.name.clone(), st.regs[&c_arg_regs[i]].clone()))
        .collect();
    let quiet = writes_quiet(c, &cruns);
    let call = Call { ctx, c, regs: &c_arg_regs, keeps: &c_keeps, runs: &cruns, nums: &cenv_num, sp: sp_c, quiet };
    check_call_stack(ctx, c, sp_c, extra, &cenv_num, &st.facts, stream)?;
    call_reg_bounds_ok(ctx, c, &c_arg_regs, &st, stream)?;
    for (anm, bnd) in &c.atleast {
        if let Some(v) = cenv_num.get(anm) {
            entail(&st.facts, &r_sub(v, &r_const(bnd.clone())), stream)?;
        }
    }
    for (k, terms) in &c.linpre {
        let row = linpre_row(k, terms, |nm| cenv_num.get(nm))?;
        entail(&st.facts, &row, stream)?;
    }
    check_call_aligns(ctx, c, &c_arg_regs, &st)?;
    if !is_tail && callee_nm == ctx.fn_decl.name {
        let Some(ref dnm) = ctx.fn_decl.decreases else {
            return Err("recursive call without `decreases`".to_string());
        };
        let Some(orig_d) = ctx.entry_arg(dnm) else {
            return Err("recursive call `decreases` names no argument".to_string());
        };
        entail(&st.facts, &r_sub(&r_sub(orig_d, &cenv_num[dnm]), &r_const_i64(1)), stream)?;
    }

    // Lean asks these after the call's own rule (`symCall`, then `callQuiet` in `symNextBody`), of the state before the
    // call, and none reads the proof: their answers are found here and given after that rule's
    let apart = check_call_disjoint(ctx, c, &c_arg_regs, &st);
    let quiet = check_call_quiet_with_hidden(ctx, &st, c, &c_arg_regs, &cruns, &c.hidden, callee_nm);
    let clean_ret = call_returns_clean(ctx, &st, c, &c_arg_regs, &cruns, callee_nm);
    let mut said = Ok(());
    if !c.post_facts.is_empty() {
        let has_res = c.returns.is_some() || c.result.is_some();
        let pre_marks = &st.marks;
        let clean_name = |x: &str| {
            if has_res && (x == "result" || c.result.as_deref() == Some(x)) {
                clean_ret
            } else {
                c.args
                    .iter()
                    .zip(&c_arg_regs)
                    .find(|(a, _)| matches!(a.kind, ArgKind::Number) && a.name == x)
                    .is_some_and(|(_, rn)| !pre_marks[rn])
            }
        };
        if c.post_facts.iter().any(|pf| sexpr_has_or(pf) && !sexpr_names_ok(pf, &clean_name)) {
            said = Err("a disjunctive `postfact` may only depend on values allowed in the trace".to_string());
        }
    }

    call.run(&mut st, stream)?;
    apart?;
    quiet?;
    said?;
    if clean_ret {
        st.marks.insert(callee_ret_reg(ctx.is_arm, c), false);
    }
    if c.post_facts.is_empty() {
        return Ok(vec![st]);
    }
    let cpost_env = call_post_env(ctx, c, &c_arg_regs, &pre_regs, &st);
    assume_facts_many(ctx, &c.post_facts, &cpost_env, vec![st], stream)
}
