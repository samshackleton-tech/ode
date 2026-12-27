//! Call verification: stack budgets, alignment/disjointness, feature needs, value arrays,
//! and all five call categories (`symCallL`, `symCallPlain`, `symCallB`, `symCallF`, `symCallW`).

use std::collections::{HashMap, HashSet};

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_floor_pos, parse_int, r_add, r_const, r_const_i64, r_const_u64, r_scale_i64, r_sub, r_var, rem_floor_pos,
    FactList, Int, Row, M64_U64,
};
use crate::expr::{
    as_num_with_row, assume_facts_many, each_of_strided, entail, eval_mut, eval_sexpr_assume, eval_slist,
    MutMode,
    byte_num, flat_keys, is_wown, key_ok, linpre_row, sym_know, weval,
};
use crate::memory::{number, quiet_at, readable, value_at, Area, Piece, Says};
use crate::outputs::check_below;
use crate::parser::{ArgKind, FnDecl, ProofStream, ResultRange, SExpr};
use crate::state::{
    fn_trace_clean, sexpr_all_clean, sexpr_has_or, sexpr_names_ok, FlatKey, FnCtx, KnownCall, RegionLen, SpecVal, SymState,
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
                ArgKind::BytesConst(cnt) => Some((reg_map[r].clone(), r_const(Int::from(*cnt)))),
                ArgKind::Out(cnt_s) | ArgKind::Fixed(cnt_s) | ArgKind::Inout(cnt_s) => {
                    let cnt = cnt_s.parse::<u64>().ok()?;
                    Some((reg_map[r].clone(), r_const_u64(cnt)))
                }
                _ => None,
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
    fixeds: Vec<(String, String, usize)>,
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
    let mut fixeds = Vec::new();
    let mut inouts = Vec::new();
    for (i, a) in c.args.iter().enumerate() {
        let rn = c_arg_regs[i].clone();
        match &a.kind {
            ArgKind::Out(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad out len: {e}"))?;
                outs.push((a.name.clone(), rn, cnt));
            }
            ArgKind::Inout(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                outs.push((a.name.clone(), rn.clone(), cnt));
                inouts.push((a.name.clone(), rn, cnt));
            }
            ArgKind::Fixed(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
                fixeds.push((a.name.clone(), rn, cnt));
            }
            ArgKind::Bytes(alen) => {
                if !rmap.contains_key(alen) {
                    return Err(format!("callee `{}` bytes arg `{}` names unknown length arg `{alen}`", c.name, a.name));
                }
            }
            ArgKind::BytesConst(_) | ArgKind::Number => {}
        }
    }
    Ok(CalleeRuns { rmap, outs, fixeds, inouts })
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
        ArgKind::BytesConst(n) => Some((r, n)),
        _ => None,
    });
    fn span((_, r, n): &(String, String, usize)) -> (&String, usize) { (r, *n) }
    for (r, n) in runs.fixeds.iter().map(span).chain(bytes).chain(runs.inouts.iter().map(span)) {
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
        ArgKind::BytesConst(cnt) => Some((r_const(Int::from(*cnt)), None)),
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

fn fixed_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, usize, usize)> {
    let addr = &st.regs[rname];
    if let Some((j, off, size)) = find_in_runs(addr, &ctx.fixeds_list) {
        let at = number(&off)?.to_usize()?;
        return (at.checked_add(n)? <= size).then_some((j, ctx.fixeds_list[j].1, at));
    }
    let (k, base, size, off) = region_of(ctx, addr)?;
    let at = number(&off)?.to_usize()?;
    if !st.facts.plain(&r_sub(&size.row(), &r_const(Int::from(at) + n))) {
        return None;
    }
    Some((ctx.fixeds_list.len() + ctx.inouts_list.len() + k, base, at))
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
                let n = n.parse().ok()?;
                match fixed_part(ctx, st, rn, n) {
                    Some((_, base, off)) => WVal::Part(base, off, n),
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

/// A bound that the called function's contract states of a number in a buffer it reads: this function's contract states it of the
/// same buffer, or the number lies in the frame and is below that bound.
fn call_reg_bounds_ok(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_arg_regs: &[String],
    sp_c: i64,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (x, o, size, bound) in &c.reg_bounds {
        let given: Vec<(&String, usize)> = c
            .args
            .iter()
            .zip(c_arg_regs)
            .filter_map(|(a, r)| match a.kind {
                ArgKind::BytesConst(n) if a.name == *x => Some((r, n)),
                _ => None,
            })
            .collect();
        if given.is_empty() {
            return Err("rbelow names an unknown read-only fixed buffer".to_string());
        }
        for (rn, n) in given {
            if !o.checked_add(*size).is_some_and(|end| end <= n) {
                return Err("rbelow extends past its read-only fixed buffer".to_string());
            }
            if let Some((x0, c0)) = bytes_const_part(ctx, st, rn, n) {
                if ctx.fn_decl.reg_bounds.iter().any(|(x1, o1, s1, b1)| *x1 == x0 && *o1 == c0 + o && s1 == size && b1 <= bound) {
                    continue;
                }
                return Err("a called function bounds a field in a read-only buffer that is not bounded in this function's contract".to_string());
            }
            let Some(at) = frame_at_reg(ctx, st, rn) else {
                return Err("a called function bounds a field in memory that is not known to lie below that bound".to_string());
            };
            let at = at as i128 + *o as i128;
            if at < sp_c as i128 || at + *size as i128 > 0 || *size == 0 {
                return Err("a called function bounds a field outside the frame".to_string());
            }
            check_below(ctx, st, Area::Frame, &Int::from(at), *size, bound, stream)?;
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
        FlatKey::WBytes(ids) => st.mem.iter().find_map(|p| {
            let at = number(&p.lo).filter(|_| p.area == Area::Frame && p.says.contains(&Says::Words(ids.clone())))?;
            if st.words_at(Area::Frame, at, ids.len()).as_ref() != Some(ids) {
                return None;
            }
            value_at(ctx, &st.facts, Area::Frame, &p.lo, 4 * ids.len(), true, &st.mem).map(|(v, _)| v)
        }),
        _ => None,
    }
}

fn frame_arg_of(
    ctx: &FnCtx<'_>,
    x: &str,
    env: &HashMap<String, SpecVal>,
    e: &SExpr,
) -> Option<Option<SpecVal>> {
    let items = e.as_list()?;
    match items.first().and_then(|t| t.as_atom())? {
        "name" if items.len() == 2 => {
            let y = items[1].as_atom()?;
            if y == x {
                Some(None)
            } else {
                env.get(y).cloned().map(Some)
            }
        }
        "num" if items.len() == 2 => {
            let k = parse_int(items[1].as_atom()?).ok()?;
            Some(Some(SpecVal::Row(r_const(k))))
        }
        "call" if items.len() == 3 && items[1].as_atom() == Some("len") => {
            let a_items = items[2].as_list()?;
            if a_items.len() != 2 || a_items[0].as_atom() != Some("name") {
                return None;
            }
            let y = a_items[1].as_atom()?;
            if y == x {
                return None;
            }
            match env.get(y)? {
                SpecVal::Buf(bnm) => {
                    let bl = ctx.buf_len.get(bnm)?;
                    Some(Some(SpecVal::Row(bl.clone())))
                }
                SpecVal::Seq(len, _, _, eb) => Some(Some(SpecVal::Row(r_const_u64((*len * *eb) as u64)))),
                _ => None,
            }
        }
        _ => None,
    }
}

/// What a called function's contract says of `n` of the words it writes, from number `lo` of them on: they are
/// what the definition `g` gives of the things `keys` stands for.
struct CallPromise<'a> {
    lo: usize,
    n: usize,
    g: &'a str,
    keys: Vec<FlatKey>,
}

/// One such promise, `g` used with `args`: its things are worked out in the state at the call.
fn call_promise<'a>(
    ctx: &FnCtx<'_>,
    st: &SymState,
    wenv: &HashMap<String, WVal>,
    (lo, n): (usize, usize),
    (g, args): (&'a str, &[SExpr]),
) -> Result<CallPromise<'a>, String> {
    let def = ctx
        .defs
        .get(g)
        .filter(|_| !is_wown(g) && g != "len")
        .ok_or("a called function's `ensures` that is not what a definition gives: not here yet")?;
    let keys = args
        .iter()
        .map(|a| weval(ctx, &st.tab, st, wenv, a, 1000))
        .collect::<Option<Vec<_>>>()
        .and_then(|vs| {
            let bvs: Vec<WVal> = vs.iter().map(|v| byte_num(ctx, st, v.clone())).collect();
            flat_keys(&st.tab, &bvs)
        })
        .filter(|ks| ks.iter().all(|k| key_ok(k, st.nvars, st.tab.arr.len())))
        .ok_or("what a called function's contract says of its arguments is not followed")?;
    if keys.len() != def.params.len() {
        return Err("a called function's contract uses a definition with another number of things".to_string());
    }
    Ok(CallPromise { lo, n, g, keys })
}

/// The definition and the arguments of `(call G ARGS…)`.
fn definition_use(items: &[SExpr]) -> Option<(&str, &[SExpr])> {
    let [call, g, args @ ..] = items else { return None };
    (call.as_atom() == Some("call")).then_some(())?;
    Some((g.as_atom()?, args))
}

/// The list `X` of `(call bytes_of X)`.
fn bytes_of_what(e: &SExpr) -> Option<&[SExpr]> {
    match definition_use(e.as_list()?)? {
        ("bytes_of", [what]) => what.as_list(),
        _ => None,
    }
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

/// What else is so of the bytes that a call has written, beside the words that they are: they are the list which the definition
/// of its promise gives, as one value; and in the frame, where that definition makes its list thing by thing by the use of
/// another one, each thing is that use.
fn call_says(ctx: &FnCtx<'_>, st: &SymState, c: &FnDecl, runs: &CalleeRuns, t: &Target, p: &CallPromise<'_>) -> Vec<Says> {
    let Some(vs) = p.keys.iter().map(|k| key_to_spec_val(ctx, st, k)).collect::<Option<Vec<_>>>() else {
        return Vec::new();
    };
    let start = r_const_i64(t.at);
    let made = each_of_strided(ctx, p.g, vs.len()).filter(|&(_, _, _, hi, eb)| hi * eb == t.n);
    let whole = Says::Value(SpecVal::MutCall(t.n, p.g.to_string(), vs.clone()), start.clone());
    if t.area != Area::Frame {
        return if made.is_some() { vec![whole] } else { Vec::new() };
    }
    let each = made.and_then(|(params, x, body, hi, eb)| {
        let (h, args) = definition_use(body.as_list()?)?;
        let def = ctx.defs.get(h).filter(|_| !is_wown(h) && h != "len")?;
        let env: HashMap<String, SpecVal> = params.iter().cloned().zip(vs).collect();
        let args = args.iter().map(|a| frame_arg_of(ctx, x, &env, a)).collect::<Option<Vec<_>>>()?;
        (def.params.len() == args.len()).then(|| Says::Value(SpecVal::Seq(hi, h.to_string(), args, eb), start))
    });
    each.into_iter().chain(frame_out_callee_of(c, runs).map(|_| whole)).collect()
}

fn entail_below(
    c: &FnDecl,
    cenv_num: &HashMap<String, Row>,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (anm, bnd) in &c.below {
        if let Some(v) = cenv_num.get(anm) {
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
    if let ArgKind::BytesConst(cnt) = kind {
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
    byte_output(c, runs).is_some_and(|(_, _, _, value)| fn_trace_clean(c, value))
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

fn mut_callee_of<'a>(
    c: &'a FnDecl,
    cruns: &'a CalleeRuns,
) -> Option<(&'a str, &'a str, usize, &'a SExpr)> {
    if !(c.ensuresw.is_empty()
        && cruns.fixeds.is_empty()
        && c.out_bounds.is_empty())
    {
        return None;
    }
    let [(r_io, ro_io, n_io)] = cruns.inouts.as_slice() else { return None };
    let (out, r, n, value) = byte_output(c, cruns)?;
    if r_io == out && ro_io == r && *n_io == n && n > 0 {
        Some((out, r, n, value))
    } else {
        None
    }
}

fn frame_out_callee_of<'a>(
    c: &'a FnDecl,
    cruns: &'a CalleeRuns,
) -> Option<(&'a str, &'a str, usize, &'a SExpr)> {
    if !(cruns.inouts.is_empty()
        && c.ensuresw.is_empty()
        && cruns.fixeds.is_empty()
        && c.out_bounds.is_empty())
    {
        return None;
    }
    let (out, r, n, value) = byte_output(c, cruns)?;
    if n > 0 {
        Some((out, r, n, value))
    } else {
        None
    }
}

fn is_strided_le_bytes(ctx: &FnCtx<'_>, e: &SExpr) -> bool {
    let Some(items) = e.as_list() else { return false };
    if items.len() < 2 || items[0].as_atom() != Some("call") {
        return false;
    }
    let Some(g) = items[1].as_atom() else { return false };
    let Some(def) = ctx.defs.get(g) else { return false };
    matches!(each_of_strided(ctx, g, def.params.len()), Some((_, _, _, _, eb)) if eb != 1)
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
    c.args.iter().zip(c_arg_regs).all(|(a, ri)| match (&a.kind, frame_at_reg(ctx, st, ri)) {
        (ArgKind::BytesConst(ni), Some(cf)) => {
            let cf128 = cf as i128;
            cf128 + (*ni as i128) <= cw128 || hi128 <= cf128
        }
        _ => true,
    })
}

fn call_overlaps_frame_mut(ctx: &FnCtx<'_>, st: &SymState, cruns: &CalleeRuns) -> bool {
    cruns.outs.iter().any(|(_, rn, n)| {
        let Some(at) = frame_at_reg(ctx, st, rn) else { return false };
        let (lo, hi) = (r_const_i64(at), r_const(Int::from(at) + n));
        let one_value = |x: &Says| matches!(x, Says::Value(v, _) if !matches!(v, SpecVal::Seq(..)));
        st.mem.iter().any(|p| p.area == Area::Frame && !p.apart(&st.facts, &lo, &hi) && p.says.iter().any(one_value))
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
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => run_clean_bytes(ctx, st, rn, &a.kind, rmap),
            ArgKind::Inout(cnt_s) => {
                !st.marks[rn]
                    && cnt_s
                        .parse::<usize>()
                        .ok()
                        .and_then(|cnt| caller_mut_at(ctx, st, rn, cnt))
                        .is_some_and(|m| m.3)
            }
            _ => false,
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
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => {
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
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => {
                if !hidden.contains(&a.name) && !run_clean_bytes(ctx, st, rn, &a.kind, &cruns.rmap) {
                    return Err(reason("buffer"));
                }
            }
            ArgKind::Fixed(cnt_s) => {
                if !hidden.contains(&a.name) {
                    let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
                    if !frame_at_reg(ctx, st, rn).is_some_and(|at| quiet_frame(st, at, cnt)) {
                        return Err(reason("fixed buffer"));
                    }
                }
            }
            ArgKind::Inout(cnt_s) => {
                if !hidden.contains(&a.name) {
                    let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                    let quiet = match caller_mut_at(ctx, st, rn, cnt) {
                        Some((_, _, _, quiet)) => quiet,
                        None => frame_at_reg(ctx, st, rn).is_some_and(|at| quiet_frame(st, at, cnt)),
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

/// What a called function is given to read: one of the runs this function was itself given, whole or a part that is seen to lie
/// in it; and, of a fixed count, the value that stands there in the frame, or an array that this function may change and the
/// called one does not.
fn read_arg(ctx: &FnCtx<'_>, st: &SymState, kind: &ArgKind, rn: &str, runs: &CalleeRuns) -> Option<SpecVal> {
    let (len, _) = bytes_len_row(kind, &runs.rmap, &st.regs)?;
    if let Some(v) = find_run_slice(ctx, st, rn, &len) {
        return Some(v);
    }
    let ArgKind::BytesConst(n) = *kind else { return None };
    let here = frame_at_reg(ctx, st, rn)
        .filter(|&at| in_frame(ctx, st, at, n))
        .and_then(|at| value_at(ctx, &st.facts, Area::Frame, &r_const_i64(at), n, true, &st.mem));
    if let Some((v, _)) = here {
        return Some(v);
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
        if let ArgKind::Fixed(cnt_s) = &a.kind {
            let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
            if let Some((fp_j, _, fp_off)) = fixed_part(ctx, st, &c_arg_regs[i], cnt) {
                if (fp_off % 4) == 0 {
                    for kw in 0..(cnt / 4) {
                        st.tab.intern(WordNode::Input(fp_j, fp_off / 4 + kw));
                    }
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
    ctx: &FnCtx<'_>, st: &SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns,
) -> Result<HashMap<String, SpecVal>, String> {
    let mut env = HashMap::new();
    for (a, rn) in c.args.iter().zip(regs) {
        let val = match &a.kind {
            ArgKind::Out(_) => continue,
            ArgKind::Number => SpecVal::Row(st.regs[rn].clone()),
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => read_arg(ctx, st, &a.kind, rn, runs)
                .ok_or_else(|| format!("callee `{}` bytes arg `{}` does not match a caller buffer", c.name, a.name))?,
            ArgKind::Inout(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                let (_, _, mv, _) = caller_mut_at(ctx, st, rn, cnt).ok_or_else(|| {
                    format!("callee `{}` inout arg `{}` does not match a caller mutable run", c.name, a.name)
                })?;
                mv
            }
            _ => return Err(format!("callee `{}` return env arg `{}` unsupported", c.name, a.name)),
        };
        env.insert(a.name.clone(), val);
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
    if let Some(expr) = &c.returns {
        let val = eval_sexpr_assume(ctx, expr, cenv, st, Some(stream))?;
        let equal = match val {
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

const NO_DEFINITION: &str = "a called function's `ensures` that is not what a definition gives: not here yet";

impl<'a> Call<'a> {
    fn env(&self, st: &SymState) -> Result<HashMap<String, SpecVal>, String> {
        scalar_env(self.ctx, st, self.c, self.regs, self.runs)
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
        let (base, count) = (st.nvars + self.ctx.reg_names.len(), t.n / 4);
        let ids: Vec<usize> = (0..count).map(|k| st.tab.w_atom(&r_var(base + k))).collect();
        self.after(st);
        let says = std::iter::once(Says::Words(ids.clone())).chain(says).collect();
        let mut p = Piece::new(t.area, r_const_i64(t.at), r_const_u64(t.n as u64), says, self.quiet);
        p.bounds = bounds_at(self.c, self.runs, t.at);
        st.write(p);
        st.nvars += count;
        st.fresh_words(base, count);
        for p in promises.into_iter().rev() {
            st.known_calls.add(p.g, p.keys, KnownCall { bytes, ids: ids[p.lo..p.lo + p.n].to_vec() });
        }
    }

    /// The array that the called function changes, where it changes one: where it is, and what its contract says it holds then.
    fn array(&self, st: &SymState) -> Result<Option<(Area, i64, usize, &'a SExpr)>, String> {
        let whole_mut = self.runs.outs.iter().any(|(_, r, _)| {
            find_in_runs(&st.regs[r], &self.ctx.outs_list).is_some_and(|(w, _, _)| self.ctx.mut_run(w))
        });
        let local_mut = call_overlaps_frame_mut(self.ctx, st, self.runs);
        if let Some((_, r, n, value)) = mut_callee_of(self.c, self.runs) {
            if let Some((area, at, _, _)) = caller_mut_at(self.ctx, st, r, n) {
                return Ok(Some((area, at, n, value)));
            }
            if whole_mut {
                return Err("passing a byte-mode mutable run to a callee requires exact offset 0 and matching length".to_string());
            }
            if local_mut {
                return Err("passing a local mutable byte arena to a callee requires exact offset 0 and matching length".to_string());
            }
        } else if whole_mut {
            return Err("a `mut` array of bytes can be passed to a function only if its contract has one `mut [N]u8` and nothing else to write".to_string());
        } else if !self.runs.inouts.is_empty() && self.c.ensuresw.is_empty() && local_mut {
            return Err("a local array of bytes can be passed as `mut` only to a function whose contract has one `mut [N]u8` and nothing else to write".to_string());
        }
        Ok(None)
    }

    /// The called function changes an array of bytes, or fills one in the frame, and its contract says what that holds then.
    fn change_array(
        &self, st: &mut SymState, (area, at, n, value): (Area, i64, usize, &SExpr), stream: &mut ProofStream<'_>,
    ) -> Result<(), String> {
        if area == Area::Frame && !frame_read_disjoint(self.ctx, st, self.c, self.regs, at, n) {
            return Err("a called function's read-only frame argument overlaps its mutable byte arena".to_string());
        }
        let env = self.env(st)?;
        entail_below(self.c, self.nums, st, stream)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)?;
        let v = eval_mut(self.ctx, n, MutMode::Place(true), 200, &env, st, value, stream)?;
        st.lay(area, &r_const_i64(at), n, self.quiet, &v);
        Ok(())
    }

    /// The called function returns a number, and may write a list of bytes that its contract gives one by one.
    fn number(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let to = if self.runs.outs.is_empty() && self.c.ensures.is_empty() {
            None
        } else {
            let (_, r, n, list) = byte_output(self.c, self.runs)
                .ok_or("a called function's byte list must cover its output and depend only on its inputs")?;
            let (w, off, size) = find_in_runs(&st.regs[r], &self.ctx.outs_list)
                .ok_or("a called function's byte list needs a caller output buffer")?;
            let at = number(&off).ok_or("a called function's byte list needs a fixed output offset")?;
            let at = at
                .to_usize()
                .filter(|at| !self.ctx.mut_run(w) && at.checked_add(n).is_some_and(|end| end <= size))
                .ok_or("a called function's byte list extends outside the caller's output")?;
            Some((w, at, n, list))
        };
        let env = self.env(st)?;
        entail_below(self.c, self.nums, st, stream)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)?;
        if let Some((w, at, n, list)) = to {
            let rows = eval_slist(self.ctx, 100, n, &env, st, list, stream)?;
            if rows.len() != n {
                return Err("a called function's byte list differs in length from its output".to_string());
            }
            for (i, x) in rows.into_iter().enumerate() {
                st.write(Piece::new(Area::Out(w), r_const_u64((at + i) as u64), r_const_i64(1), vec![Says::Num(x)], false));
            }
        }
        Ok(())
    }

    /// What a call of a function that writes a run of bytes is taken by, where it can be. No proof is read here.
    fn byte_plan(&self, st: &SymState) -> Result<Plan<'a>, String> {
        let (ctx, c, runs) = (self.ctx, self.c, self.runs);
        if !(runs.fixeds.is_empty() && runs.inouts.is_empty() && c.ensuresw.is_empty() && c.result.is_none()) {
            return Err("the byte-output call rule does not cover fixed inputs, word clauses or a named result".to_string());
        }
        if runs.outs.len() != 1 || c.ensures.len() != 1 {
            return Err("a called function that writes for its caller, but not one run: not here yet".to_string());
        }
        let (_, r, n, value) = byte_output(c, runs).ok_or("a called function's `ensures` of a part of the run it writes: not here yet")?;
        let t = match (out_part(ctx, st, r, n), frame_at_reg(ctx, st, r)) {
            (Some((w, at)), _) => Target { area: Area::Out(w), at, n },
            (None, Some(at)) if in_frame(ctx, st, at, n) && at.rem_euclid(8) == 0 && n % 8 == 0 && n <= 2048 => Target { area: Area::Frame, at, n },
            _ => return Err(format!("the {n}-byte call output must cover whole 4-byte words of a writable run or whole 8-byte cells of the caller's frame")),
        };
        let env = callee_words(ctx, st, c, self.regs, runs, &[], &t)
            .ok_or("a called function is given a run of bytes that is no part of a run of bytes this function was given")?;
        let used = value.as_list().and_then(definition_use).ok_or(NO_DEFINITION)?;
        let p = call_promise(ctx, st, &env, (0, n / 4), used)?;
        let says = call_says(ctx, st, c, runs, &t, &p);
        Ok(Plan { t, promises: vec![p], bytes: true, says })
    }

    /// The called function writes a run of bytes: each word of it is a new unknown, and what the definition in its contract gives
    /// is known to be the bytes of these words. Where that is not to be had, an array in the frame takes the value.
    fn bytes(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let plan = match self.byte_plan(st) {
            Ok(plan) => plan,
            Err(why) => {
                let (_, r, n, value) = frame_out_callee_of(self.c, self.runs).ok_or_else(|| why.clone())?;
                let at = frame_at_reg(self.ctx, st, r)
                    .filter(|&at| {
                        in_frame(self.ctx, st, at, n)
                            && -(self.ctx.fn_decl.stack as i128) <= at as i128
                            && !is_strided_le_bytes(self.ctx, value)
                    })
                    .ok_or(why)?;
                return self.change_array(st, (Area::Frame, at, n, value), stream);
            }
        };
        entail_below(self.c, self.nums, st, stream)?;
        let env = if self.c.returns.is_some() { self.env(st)? } else { HashMap::new() };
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
            let used = bytes_of_what(e).and_then(definition_use).ok_or(NO_DEFINITION)?;
            promises.push(call_promise(self.ctx, st, &env, (first / 4, size / 4), used)?);
        }
        entail_below(self.c, self.nums, st, stream)?;
        self.after_words(st, Plan { t, promises, bytes: false, says: Vec::new() });
        Ok(())
    }

    /// The rule for a number and a list written out, or that for a run of bytes or of words described by a definition.
    fn run(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let (c, runs) = (self.c, self.runs);
        let listed = matches!(c.ensures.as_slice(), [(_, _, _, e)] if e.as_list().and_then(|v| v.first()?.as_atom()) == Some("list"))
            && !runs.outs.iter().any(|(_, r, _)| frame_at_reg(self.ctx, st, r).is_some());
        let reads_only = runs.outs.is_empty() && c.ensures.is_empty();
        if (reads_only || listed) && runs.fixeds.is_empty() && runs.inouts.is_empty() && c.ensuresw.is_empty() {
            return self.number(st, stream);
        }
        call_touch(self.ctx, st, c, self.regs, runs, self.sp);
        if runs.inouts.is_empty() && c.ensuresw.is_empty() {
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
    let changed = if is_tail { None } else { call.array(&st)? };
    check_call_stack(ctx, c, sp_c, extra, &cenv_num, &st.facts, stream)?;
    call_reg_bounds_ok(ctx, c, &c_arg_regs, sp_c, &st, stream)?;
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

    match changed {
        Some(array) => call.change_array(&mut st, array, stream)?,
        None => call.run(&mut st, stream)?,
    }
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
