//! Call verification: stack budgets, alignment/disjointness, feature needs, value arrays,
//! and the two kinds of call: of a function that writes one array for its caller, and of one that writes none.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_floor_pos, r_add, r_const, r_const_i64, r_const_u64, r_scale, r_scale_i64, r_sub, r_tighten, r_var, r_var_idx, rem_floor_pos,
    FactList, Int, Row, M64_U64, W32_U64,
};
use crate::expr::{
    as_num_with_row, byte_num, check_facts, entail, eval_mut, eval_sexpr_assume, eval_sexpr_num, flat_keys, is_native, is_word32_row, key_ok, pop_next, pop_words,
    quot_rem, row_plain_eq, suppose, weval, Followed, MutMode,
};
use crate::lists::{each_parts, in_order, indexed, lists_by, promised, Each, ANY};
use crate::memory::{as_at_entry, at_once, number, quiet_at, readable, still, stretches, value_at, whole_at, Area, Piece, Says};
use crate::outputs::at_places;
use crate::parser::{ArgKind, Extent, FnArg, FnDecl, Mode, ProofStream, ResultRange, SExpr};
use crate::state::{
    fn_trace_clean, sexpr_all_clean, sexpr_is_num, sexpr_names_ok, sexpr_num, FlatKey, FnCtx, RegionLen, SpecVal, SymState,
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

/// Where the array of that name begins, and how many bytes it has, by what the registers hold. (`Core.spanRow`)
fn span_row(contract: &FnDecl, c_regs: &[String], reg_map: &HashMap<String, Row>, nm: &str) -> Option<(Row, Row)> {
    let (a, r) = contract.args.iter().zip(c_regs).find(|(a, _)| a.name == nm)?;
    let len = match &a.kind {
        ArgKind::Number => return None,
        ArgKind::Array(_, Extent::Const(n)) => r_const(Int::from(*n)),
        ArgKind::Array(_, Extent::Given(len, each)) => r_scale(&Int::from(*each), &reg_map[*arg_reg_map(contract, c_regs).get(len.as_str())?]),
    };
    Some((reg_map[r].clone(), len))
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
    at_once(&st.facts, &r_sub(b, &bu)) && at_once(&st.facts, &r_sub(&r_add(&bu, &lu), &r_add(b, l)))
}

fn any_buf_sub_span(ctx: &FnCtx<'_>, st: &SymState, b: &Row, l: &Row) -> bool {
    ctx.fn_decl.args.iter().any(|a| sub_span_of(ctx, st, b, l, &a.name))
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

/// The contract says of each array that the function may write and each that it is given to read that they have no byte in common. (`Contract.exclusive`)
fn exclusive(c: &FnDecl) -> bool {
    let said = |x: &String, y: &String| c.disjoint.iter().any(|(a, b, n)| a == x && b == y && n.is_one());
    let arrays = |read: bool| c.args.iter().filter(move |a| matches!(&a.kind, ArgKind::Array(m, _) if (*m == Mode::Read) == read)).map(|a| &a.name);
    let once = c.args.iter().map(|a| &a.name).collect::<HashSet<_>>().len() == c.args.len();
    once && arrays(false).all(|x| arrays(true).all(|y| said(x, y) || said(y, x)))
}

/// Lean's `callDisjointOk`: the arguments that the called function's contract asks to be apart are. Where two arrays that this function is given may have bytes in common, that is
/// how it is known that the called one is given none twice.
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
    if !ctx.fn_decl.shared.is_empty() && !exclusive(c) {
        return Err("a called function that lets two arrays have bytes in common: not here yet".to_string());
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Call operand helpers
// ---------------------------------------------------------------------------

/// The register of each argument of a called function; and the arrays that it may write, and those that it may read too: the name, the register with the address, and
/// how many bytes, where that is a number that is written out.
struct CalleeRuns {
    rmap: HashMap<String, String>,
    outs: Vec<(String, String, Extent)>,
    inouts: Vec<(String, String, Extent)>,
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
    for (a, r) in c.args.iter().zip(c_arg_regs) {
        let ArgKind::Array(mode, bytes) = &a.kind else { continue };
        if matches!(bytes, Extent::Given(len, _) if !rmap.contains_key(len)) {
            return Err(format!("callee `{}`: the length of `{}` is no argument", c.name, a.name));
        }
        let run = (a.name.clone(), r.clone(), bytes.clone());
        if *mode == Mode::Inout {
            inouts.push(run.clone());
        }
        if *mode != Mode::Read {
            outs.push(run);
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

/// The part of the frame a called function is given, in whole words, each of them known.
fn frame_run(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(i64, Vec<usize>)> {
    let at = frame_at_reg(ctx, st, rname)?;
    if !in_frame(ctx, st, at, n) || n % 4 != 0 {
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

/// The words of the runs given to write that the called function is given too, and of the parts of the frame that it is given to read, are put into the table.
/// (`Core.callTouch`, `Core.callFrameTouch`)
fn call_touch(ctx: &FnCtx<'_>, st: &mut SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, sp: i64) {
    let given: HashSet<usize> = regs.iter().filter_map(|r| find_in_runs(ctx, &st.regs[r])).map(|(w, _)| w).collect();
    for w in (0..ctx.outs_list.len()).filter(|w| given.contains(w)) {
        st.touch(ctx, w);
    }
    let bytes = c.args.iter().zip(regs).filter_map(|(a, r)| match a.kind {
        ArgKind::Array(Mode::Read, Extent::Const(n)) => Some((r, n)),
        _ => None,
    });
    for (r, n) in bytes.chain(runs.inouts.iter().filter_map(|(_, r, e)| Some((r, e.fixed()?)))) {
        if let Some(at) = frame_at_reg(ctx, st, r) {
            let (lo, hi) = (Int::from(at), Int::from(at) + n);
            if sp <= at && !hi.is_positive() && n % 4 == 0 {
                st.touch_frame(ctx, &lo, &hi);
            }
        }
    }
}

/// A part of a run that this function may write, in whole words: the run, and the place in it.
fn out_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, i64)> {
    let (w, off) = find_in_runs(ctx, &st.regs[rname])?;
    let (at, size) = (number(&off)?.to_usize()?, ctx.out_size(w)?);
    let fits = at % 4 == 0 && n % 4 == 0 && 0 < n && at.checked_add(n)? <= size;
    fits.then_some((w, i64::try_from(at).ok()?))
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

/// So many bytes, by what the registers hold, and the register that says so, where one does.
fn bytes_len_row<'a>(bytes: &Extent, rmap: &'a HashMap<String, String>, regs: &HashMap<String, Row>) -> Option<(Row, Option<&'a String>)> {
    match bytes {
        Extent::Const(n) => Some((r_const(Int::from(*n)), None)),
        Extent::Given(len, each) => rmap.get(len).map(|r| (r_scale(&Int::from(*each), &regs[r]), Some(r))),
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

/// `len` bytes where the register points, as a run that this function was given or a part of one, where they are as they were at entry.
pub fn find_run_slice(ctx: &FnCtx<'_>, st: &SymState, rname: &str, len: &Row, quiet: bool) -> Option<SpecVal> {
    let addr = &st.regs[rname];
    let whole = ctx.regions_list.iter().find(|(base, n)| *addr == r_var(*base) && *len == n.row());
    if let Some((base, _)) = whole.filter(|(base, _)| still(ctx, st, *base, &r_const_i64(0), len, quiet)) {
        return Some(SpecVal::Buf(name_of_region(ctx, *base)?));
    }
    let (_, base, size, off) = region_of(ctx, addr)?;
    let end = r_add(&off, len);
    let within = st.facts.plain(&off) && st.facts.plain(len) && st.facts.plain(&r_sub(&size.row(), &end)) && still(ctx, st, base, &off, &end, quiet);
    if !within {
        return None;
    }
    Some(SpecVal::Slice(name_of_region(ctx, base)?, off, len.clone()))
}

/// Such a part of a run of bytes given to read, as it was at entry: the register its address was in then, the place, and the length. (`Core.regionPart`)
fn region_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, len: &Row) -> Option<(usize, Row, Row)> {
    let (_, base, size, off) = region_of(ctx, &st.regs[rname])?;
    let end = r_add(&off, len);
    let within = st.facts.plain(&off) && st.facts.plain(&r_sub(&size.row(), &end)) && still(ctx, st, base, &off, &end, false);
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
            ArgKind::Number => WVal::Num(st.regs[rn].clone()),
            ArgKind::Array(Mode::Out, _) => continue,
            ArgKind::Array(Mode::Inout, _) => WVal::of_ids(ids),
            ArgKind::Array(Mode::Read, bytes) => {
                let (len, _) = bytes_len_row(bytes, &runs.rmap, &st.regs)?;
                match region_part(ctx, st, rn, &len) {
                    Some((base, off, n)) => WVal::Span(base, off, n),
                    None => WVal::of_ids(&word_run(ctx, st, t, rn, bytes.fixed()?)?),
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

/// The words at entry that what a definition is used with speaks of, and that are no terms yet, are put into the table. (`Core.withUnread`)
pub(crate) fn put_unread(ctx: &FnCtx<'_>, st: &mut SymState, wenv: &HashMap<String, WVal>, args: &[SExpr]) {
    let Some(vs) = args.iter().map(|a| weval(ctx, &st.tab, st, wenv, a, 1000)).collect::<Option<Vec<_>>>() else { return };
    for v in &vs {
        for v in if let WVal::WBytes(l) | WVal::List(l) = v { l.as_slice() } else { std::slice::from_ref(v) } {
            if let WVal::PWord(r, k) = v {
                st.tab.intern(WordNode::Input(*r, *k));
            }
        }
    }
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
fn new_words(st: &mut SymState, count: usize, promises: Vec<CallPromise<'_>>) -> Vec<usize> {
    let base = st.nvars;
    let ids: Vec<usize> = (0..count).map(|k| st.tab.w_atom(&r_var(base + k))).collect();
    st.nvars += count;
    st.fresh_words(base, count);
    for p in promises.into_iter().rev() {
        st.known_calls.add(p.g, p.keys, ids[p.lo..p.lo + p.n].to_vec());
    }
    ids
}

/// The array that was written last, by its words too: new unknowns, of which it is known what they are. Where the array has a value, each is the read of four
/// bytes of that. (`Sym.nameWords`)
pub(crate) fn name_words(ctx: &FnCtx<'_>, st: &mut SymState, (area, at, n): (Area, &Int, usize), promises: Vec<CallPromise<'_>>) {
    let here = |r: &Row| number(r) == Some(at);
    let Some(mut p) = st.mem.first().filter(|p| p.area == area && here(&p.lo) && number(&p.len) == Some(&Int::from(n))).cloned() else { return };
    let first = st.nvars;
    let ids = new_words(st, n / 4, promises);
    let value = p.says.iter().find_map(|x| match x {
        Says::Value(v, start) if here(start) && ctx.has_len(v, n) => Some(v.clone()),
        _ => None,
    });
    if let Some(v) = value {
        st.spans.splice(0..0, (0..n / 4).map(|k| (first + k, v.clone(), r_const_u64(4 * k as u64), 4)));
    }
    p.says.push(Says::Words(ids));
    st.write(p);
}

/// What else is so of the array that a call has written, beside the words that it is, where one promise is of all of it: the list that its definition makes; and, in
/// the frame, what the definition gives, as one value. (`Core.callSays`)
fn call_says(ctx: &FnCtx<'_>, st: &SymState, t: &Target, promises: &[CallPromise<'_>]) -> Vec<Says> {
    let [p] = promises else { return Vec::new() };
    if p.lo != 0 || 4 * p.n != t.n {
        return Vec::new();
    }
    let Some(vs) = p.keys.iter().map(|k| key_to_spec_val(ctx, st, k)).collect::<Option<Vec<_>>>() else { return Vec::new() };
    let mut says: Vec<Says> = lists_by(ctx, p.g, &vs, t.n, t.at).into_iter().collect();
    if t.area == Area::Frame {
        says.push(Says::Value(SpecVal::MutCall(t.n as u128, p.g.to_string(), vs.into()), r_const_i64(t.at)));
    }
    says
}

/// Is each of the `n` bytes from the place `at` of the area on known as a part of a word now: of a word of the table, of a number of four bytes, or of an array as
/// it was at entry? (`Core.wordsStand`)
fn words_stand(st: &SymState, area: Area, at: i64, n: usize) -> bool {
    let is_word = |p: &Piece| {
        p.has_words() || (p.num().is_some() && number(&p.len) == Some(&Int::from(4))) || p.says.iter().any(|x| matches!(x, Says::Value(SpecVal::InRun(_), _)))
    };
    stretches(&st.facts, area, &st.mem, &r_const_i64(at), &r_const(Int::from(at) + n)).iter().all(|t| t.piece.is_some_and(is_word))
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

/// Are the `n` bytes where the register points known not to depend on what is kept out of the trace: in the frame, or in an array that this function may
/// change? (`Core.arrayQuiet`)
fn array_quiet(ctx: &FnCtx<'_>, st: &SymState, rn: &str, n: usize) -> bool {
    frame_at_reg(ctx, st, rn).is_some_and(|at| quiet_frame(st, at, n)) || caller_mut_at(ctx, st, rn, n).is_some_and(|m| m.3)
}

/// Is what stands in the array that a called function is given to read known not to depend on what is kept out of the trace, and neither its address nor its
/// length? (`Core.runClean`)
fn run_clean_bytes(ctx: &FnCtx<'_>, st: &SymState, rn: &str, bytes: &Extent, rmap: &HashMap<String, String>) -> bool {
    let Some((len, said_by)) = bytes_len_row(bytes, rmap, &st.regs) else { return false };
    if st.marks[rn] || said_by.is_some_and(|r| st.marks[r]) {
        return false;
    }
    match find_run_slice(ctx, st, rn, &len, true) {
        Some(SpecVal::Buf(b) | SpecVal::Slice(b, _, _)) => ctx.buf_clean.get(&b).copied().unwrap_or(false),
        Some(_) => false,
        None => bytes.fixed().is_some_and(|n| array_quiet(ctx, st, rn, n)) || entry_mut_at(ctx, st, rn, &len, true).is_some(),
    }
}

/// One part of the array that a called function writes for its caller, and what the contract says that it holds: the first byte, how many, and the promise.
type Part<'a> = (usize, usize, &'a SExpr);

/// What a called function writes for its caller, where that is one array: the register with its address, how many bytes it has, and each part of which the
/// contract says what it holds. (`Contract.writes`)
fn writes<'a>(c: &'a FnDecl, runs: &'a CalleeRuns) -> Option<(&'a str, usize, Vec<Part<'a>>)> {
    let [(run, r, ext)] = runs.outs.as_slice() else { return None };
    let n = ext.fixed()?;
    let part = |(x, lo, hi, value): &'a (String, SExpr, SExpr, SExpr)| {
        let (a, b) = (sexpr_num(lo)?, sexpr_num(hi)?);
        (x == run && a < b && b <= n).then_some((a, b - a, value))
    };
    let parts = c.ensures.iter().map(part).collect::<Option<Vec<_>>>()?;
    (c.result.is_none() && 0 < n).then_some((r, n, parts))
}

/// The promise that is of all `n` bytes of the array, where there is one and no other. (`Core.ofAll`)
fn of_all<'a>(n: usize, parts: &[Part<'a>]) -> Option<&'a SExpr> {
    match parts {
        [(0, m, value)] if *m == n => Some(value),
        _ => None,
    }
}

/// A called function writes one run, and what its contract says of all of it is `clean`. (`Contract.writesOnly`)
fn writes_only(c: &FnDecl, runs: &CalleeRuns, clean: impl Fn(&SExpr) -> bool) -> bool {
    match (runs.outs.as_slice(), c.ensures.as_slice()) {
        ([(_, _, ext)], [(_, lo, hi, value)]) => ext.fixed().is_some_and(|n| c.result.is_none() && sexpr_is_num(lo, 0) && sexpr_is_num(hi, n) && clean(value)),
        _ => false,
    }
}

/// The array that a called function may change: all of a run that this function may read and write, or `n` bytes of the frame. Where it is, what it holds as one
/// value, and whether that is known not to depend on values kept out of the trace. (`Core.callerMutAt`)
fn caller_mut_at(ctx: &FnCtx<'_>, st: &SymState, rn: &str, n: usize) -> Option<(Area, i64, SpecVal, bool)> {
    let (area, at) = match find_in_runs(ctx, &st.regs[rn]) {
        Some((w, off)) if readable(ctx, Area::Out(w)) && number(&off)?.is_zero() && ctx.out_size(w) == Some(n) => (Area::Out(w), 0),
        Some(_) => return None,
        None => (Area::Frame, frame_at_reg(ctx, st, rn).filter(|&at| in_frame(ctx, st, at, n))?),
    };
    let (v, quiet) = value_at(ctx, &st.facts, area, &r_const_i64(at), n, false, &st.mem)?;
    Some((area, at, v, quiet))
}

/// Where the `n` bytes lie that a called function is given to write: in a run given to write, or in the frame, above the stack pointer. (`Core.arrayPlace`)
fn array_place(ctx: &FnCtx<'_>, st: &SymState, r: &str, n: usize) -> Option<(Area, i64)> {
    let Some((w, off)) = find_in_runs(ctx, &st.regs[r]) else {
        return Some((Area::Frame, frame_at_reg(ctx, st, r).filter(|&at| in_frame(ctx, st, at, n))?));
    };
    let size = ctx.out_size(w)?;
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
            ArgKind::Array(Mode::Read, Extent::Const(ni)) => Some(*ni as i128),
            ArgKind::Array(Mode::Read, Extent::Given(alen, each)) => {
                rmap.get(alen.as_str()).and_then(|lr| number(&st.regs[*lr])).and_then(|v| v.to_u64()).map(|v| i128::from(v) * *each as i128)
            }
            _ => None,
        };
        match (ni, frame_at_reg(ctx, st, ri)) {
            (Some(ni), Some(cf)) => {
                let cf128 = cf as i128;
                cf128 + ni <= cw128 || hi128 <= cf128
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
            ArgKind::Array(Mode::Out, _) => false,
            ArgKind::Array(Mode::Read, bytes) => run_clean_bytes(ctx, st, rn, bytes, rmap),
            ArgKind::Array(Mode::Inout, bytes) => !st.marks[rn] && bytes.fixed().is_some_and(|n| array_quiet(ctx, st, rn, n)),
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
            ArgKind::Array(Mode::Read, bytes) if ctx.fn_decl.shared.is_empty() => {
                let (lrow, _) = bytes_len_row(bytes, rmap, &st.regs)?;
                match find_run_slice(ctx, st, rn, &lrow, false)? {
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
    // the parts before `first` are no expressions; a form that binds a name says where that and its body are
    let (first, binds) = match (items.first()?.as_atom()?, items.len()) {
        ("num" | "nil", _) => return Some(e.clone()),
        ("name", _) => {
            let x = items.get(1)?.as_atom()?;
            if bound.contains(&x) {
                return Some(e.clone());
            }
            let sub = call_arg_expr(ctx, st, c, c_arg_regs, rmap, x)?;
            let captured = matches!(sub.as_list(), Some([tag, y]) if tag.as_atom() == Some("name") && y.as_atom().is_some_and(|y| bound.contains(&y)));
            return (!captured).then_some(sub);
        }
        ("bin", 4) => (2, None),
        ("call", 2..) => (2, None),
        ("ifx" | "slice", 4) | ("index", 3) | ("list", _) | ("with", 2..) => (1, None),
        ("let", 4) => (1, Some((1, 3))),
        ("each", 5) => (1, Some((2, 1))),
        _ => return None,
    };
    let mut inner = bound.to_vec();
    if let Some((x, _)) = binds {
        inner.push(items[x].as_atom()?);
    }
    let part = |(i, a): (usize, &SExpr)| match binds {
        Some((x, _)) if i == x => Some(a.clone()),
        Some((_, body)) if i == body => subst_call_expr(ctx, st, c, c_arg_regs, rmap, &inner, a),
        _ if i < first => Some(a.clone()),
        _ => subst_call_expr(ctx, st, c, c_arg_regs, rmap, bound, a),
    };
    items.iter().enumerate().map(part).collect::<Option<Vec<_>>>().map(SExpr::List)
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
            ArgKind::Array(Mode::Out, _) => {}
            ArgKind::Array(Mode::Read, bytes) => {
                if !hidden.contains(&a.name) && !run_clean_bytes(ctx, st, rn, bytes, &cruns.rmap) {
                    return Err(reason("buffer"));
                }
            }
            ArgKind::Array(Mode::Inout, bytes) => {
                let dyn_ok = bytes_len_row(bytes, &cruns.rmap, &st.regs).is_some_and(|(len, _)| entry_mut_at(ctx, st, rn, &len, true).is_some());
                if !hidden.contains(&a.name) && !bytes.fixed().is_some_and(|n| array_quiet(ctx, st, rn, n)) && !dyn_ok {
                    return Err(reason("mutable buffer"));
                }
            }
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

fn may_share_reg(c: &FnDecl, runs: &CalleeRuns, x: &str, r: &str, any: bool) -> bool {
    c.shared.iter().any(|(w, y, a)| w == x && *a == any && runs.rmap.get(y).map(String::as_str) == Some(r))
}

fn out_mut_read_safe(ctx: &FnCtx<'_>, c: &FnDecl, st: &SymState, runs: &CalleeRuns, w: usize, off: &Row, r: &str, len: &Row) -> bool {
    runs.outs.iter().all(|(x, ro, lo)| match find_in_runs(ctx, &st.regs[ro]) {
        Some((w2, off2)) => {
            let lo_row = bytes_len_row(lo, &runs.rmap, &st.regs).map(|(r, _)| r);
            w2 != w
                || lo_row.as_ref().is_some_and(|lo_r| at_once(&st.facts, &r_sub(off, &r_add(&off2, lo_r))))
                || at_once(&st.facts, &r_sub(&off2, &r_add(off, len)))
                || may_share_reg(c, runs, x, r, true)
                || (may_share_reg(c, runs, x, r, false)
                    && row_plain_eq(&st.facts, &st.regs[ro], &st.regs[r])
                    && lo_row.as_ref().is_some_and(|lo_r| row_plain_eq(&st.facts, lo_r, len)))
        }
        None => frame_at_reg(ctx, st, ro).is_some(),
    })
}

/// The caller's readable mutable run `w` (and offset, and whether whole) containing `(rn, len)`, where those bytes are still as at entry (`quiet`: also without marks). (`Core.entryMutAt`)
fn entry_mut_at(ctx: &FnCtx<'_>, st: &SymState, rn: &str, len: &Row, quiet: bool) -> Option<(usize, Row, bool)> {
    let (w, off) = find_in_runs(ctx, &st.regs[rn])?;
    let o = ctx.outs_list.get(w)?;
    let olen = o.len.row();
    let hi = r_add(&off, len);
    (readable(ctx, Area::Out(w)) && at_once(&st.facts, &off) && at_once(&st.facts, len)
        && at_once(&st.facts, &r_sub(&olen, &hi)) && as_at_entry(st, w, o.len, &off, &hi, quiet))
    .then(|| {
        let whole = row_plain_eq(&st.facts, &off, &r_const_i64(0)) && row_plain_eq(&st.facts, len, &olen);
        (w, off, whole)
    })
}

fn made_items(vs: Vec<SpecVal>, eb: usize) -> SpecVal {
    let count = vs.len() as u128;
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
    SpecVal::Made(indexed(SpecVal::Items(vs), count, eb))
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
                if !st.facts.row_bounded_by(r, mv) { ok = false; break; }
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
                        && (w == 8 || st.facts.row_bounded_by(&r, &((Int::one() << (8 * w)) - 1)));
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
fn read_arg(ctx: &FnCtx<'_>, c: &FnDecl, st: &mut SymState, bytes: &Extent, rn: &str, runs: &CalleeRuns, alloc: bool) -> Option<SpecVal> {
    let (len, _) = bytes_len_row(bytes, &runs.rmap, &st.regs)?;
    if let Some(v) = find_run_slice(ctx, st, rn, &len, false) {
        return Some(v);
    }
    if let Some(n) = number(&len).and_then(|v| v.to_usize()) {
        if let Some(at) = frame_at_reg(ctx, st, rn).filter(|&at| in_frame(ctx, st, at, n)) {
            if let Some((v, _)) = value_at(ctx, &st.facts, Area::Frame, &r_const_i64(at), n, true, &st.mem) {
                return Some(v);
            }
            if let Some(v) = frame_arg(st, at, n, alloc) {
                return Some(v);
            }
        }
        if let Some((Area::Out(w), offc, v, _)) = caller_mut_at(ctx, st, rn, n) {
            if out_mut_read_safe(ctx, c, st, runs, w, &r_const_i64(offc), rn, &len) {
                return Some(v);
            }
        }
    }
    entry_mut_at(ctx, st, rn, &len, false)
        .filter(|(w, off, _)| out_mut_read_safe(ctx, c, st, runs, *w, off, rn, &len))
        .map(|(w, off, whole)| if whole { SpecVal::InRun(w) } else { SpecVal::InSlice(w, off, len) })
}

impl ResultRange {
    /// In certificate order, both for the producer of the result and its consumers.
    pub fn rows(self, value: &Row) -> impl Iterator<Item = Row> {
        let upper = self.hi.map(|hi| r_sub(&r_const_u64(hi - 1), value));
        let lower = (self.lo != 0).then(|| r_sub(value, &r_const_u64(self.lo)));
        upper.into_iter().chain(lower)
    }
}

/// What stands in the array that a called function may change, as one value: a value that is known of all of it, or, in the frame, what was stored there.
/// (`Core.changedArg`)
fn changed_arg(ctx: &FnCtx<'_>, st: &mut SymState, bytes: &Extent, rn: &str, runs: &CalleeRuns, alloc: bool) -> Option<SpecVal> {
    let (len, _) = bytes_len_row(bytes, &runs.rmap, &st.regs)?;
    if let Some(n) = number(&len).and_then(|v| v.to_usize()) {
        if let Some((_, _, v, _)) = caller_mut_at(ctx, st, rn, n) {
            return Some(v);
        }
        if let Some(at) = frame_at_reg(ctx, st, rn).filter(|&at| in_frame(ctx, st, at, n)) {
            if let Some(v) = frame_arg(st, at, n, alloc) {
                return Some(v);
            }
        }
    }
    entry_mut_at(ctx, st, rn, &len, false)
        .map(|(w, off, whole)| if whole { SpecVal::InRun(w) } else { SpecVal::InSlice(w, off, len) })
}

fn scalar_env_for<'a>(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    st: &mut SymState,
    args_regs: impl Iterator<Item = (&'a FnArg, &'a String)>,
    runs: &CalleeRuns,
    alloc: bool,
) -> Result<HashMap<String, SpecVal>, String> {
    let mut env = HashMap::new();
    for (a, rn) in args_regs {
        let val = match &a.kind {
            ArgKind::Number => Some(SpecVal::Row(st.regs[rn].clone())),
            ArgKind::Array(Mode::Out, _) => continue,
            ArgKind::Array(Mode::Read, bytes) => read_arg(ctx, c, st, bytes, rn, runs, alloc),
            ArgKind::Array(Mode::Inout, bytes) => changed_arg(ctx, st, bytes, rn, runs, alloc),
        };
        env.insert(a.name.clone(), val.ok_or_else(|| format!("what a called function is given as `{}` is not known as one array", a.name))?);
    }
    Ok(env)
}

fn scalar_env(
    ctx: &FnCtx<'_>, st: &mut SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, alloc: bool,
) -> Result<HashMap<String, SpecVal>, String> {
    scalar_env_for(ctx, c, st, c.args.iter().zip(regs), runs, alloc)
}

fn call_asks_ok(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    regs: &[String],
    runs: &CalleeRuns,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if c.asks.is_empty() {
        return Ok(());
    }
    if !c.asks_ok(ctx.defs) {
        return Err("a called function's contract uses definitions other than this statement's".to_string());
    }
    let used = c.args.iter().zip(regs).filter(|(a, _)| {
        c.asks.iter().any(|e| !sexpr_names_ok(e, &|x| x != a.name))
    });
    let mut s1 = st.clone();
    let env = scalar_env_for(ctx, c, &mut s1, used, runs, true)?;
    check_facts(ctx, &c.asks, &env, &mut s1, stream, true)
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
        let row = match eval_sexpr_assume(ctx, expr, cenv, st, Some(stream))? {
            SpecVal::Row(row) => row,
            used @ SpecVal::Call(..) => {
                // of a use of a definition the proof says whether it is held (in the row that it has already, else in the result's own) or opened
                let hi = c.ret_range.hi.map(Int::from);
                let row = as_num_with_row(ctx, used.clone(), hi.clone(), st, Some(stream), 64, true, &rv)?;
                st.defined_nat.insert(0, (used.clone(), hi));
                st.eqs.insert(0, (used, SpecVal::Row(row.clone())));
                row
            }
            _ => return Err("a function returns a number".to_string()),
        };
        // a number that has a name already, or is a constant, is what the register holds from here on; of any other the two are equal (`Core.Sym.returned`)
        if row == rv {
        } else if row.v.is_empty() || r_var_idx(&row).is_some() {
            st.facts.extend_rows(c.ret_range.rows(&row));
            st.regs.insert(reg, row);
        } else {
            st.facts.push(r_sub(&rv, &row));
            st.facts.push(r_sub(&row, &rv));
        }
    }
    Ok(())
}

/// The names of what was given, and the number returned by its names, where there is one. (`Contract.withResult`)
pub fn with_result(c: &FnDecl, result: &Row, mut given: HashMap<String, SpecVal>) -> HashMap<String, SpecVal> {
    if c.returns.is_some() || c.result.is_some() {
        for name in std::iter::once("result").chain(c.result.as_deref()) {
            given.insert(name.to_string(), SpecVal::Row(result.clone()));
        }
    }
    given
}

/// A call, with what every rule for it needs.
struct Call<'a> {
    ctx: &'a FnCtx<'a>,
    c: &'a FnDecl,
    regs: &'a [String],
    keeps: &'a HashSet<String>,
    runs: &'a CalleeRuns,
    sp: i64,
    /// What it writes depends on nothing that is kept out of the trace: its contract computes all of it from what its own trace may depend
    /// on, or from what this function gives it here and may show.
    quiet: bool,
}

/// How a call is taken by words: what it writes, what the contract promises of these words, and what else is so of the bytes written. (`Core.CallW`)
struct Plan<'a> {
    t: Target,
    promises: Vec<CallPromise<'a>>,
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

    /// The same after a function that writes words: each is a new unknown, and of each promise it is known what it says of them. (`Sym.afterCallW`)
    fn after_words(&self, st: &mut SymState, plan: Plan<'_>) {
        let Plan { t, promises, says } = plan;
        self.after(st);
        let ids = new_words(st, t.n / 4, promises);
        let says = std::iter::once(Says::Words(ids)).chain(says).collect();
        st.write(Piece::new(t.area, r_const_i64(t.at), r_const_u64(t.n as u64), says, self.quiet));
    }

    /// The called function writes the `n` bytes from the place `at` of an area on, and may read them. What it is given is known as values, and its contract says
    /// of each of the parts what it holds. Where these are not all of the array, a piece that says nothing of it is written first. (`Core.symCallArray`)
    fn by_value(&self, st: &mut SymState, (area, at, n): (Area, i64, usize), parts: &[Part<'_>], stream: &mut ProofStream<'_>) -> Result<(), String> {
        let env = self.env(st, true)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)?;
        if let Some(value) = of_all(n, parts) {
            return promised(self.ctx, &env, st, value, (area, at, n), self.quiet, stream);
        }
        st.write(Piece::new(area, r_const_i64(at), r_const_u64(n as u64), Vec::new(), false));
        for &(o, m, value) in parts {
            promised(self.ctx, &env, st, value, (area, at + o as i64, m), self.quiet, stream)?;
        }
        Ok(())
    }

    /// The called function writes nothing for its caller. (`Core.symCallPlain`)
    fn number(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let env = self.env(st, true)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)
    }

    /// The words that the called function finds where it writes, if it reads them too. A word of the frame of which nothing is known is a new unknown.
    /// (`Core.wordsFound`)
    fn words_found(&self, st: &mut SymState, t: &Target) -> Result<Vec<usize>, String> {
        if t.n % 4 != 0 {
            return Err("a called function is given an array to write that is not whole words".to_string());
        }
        if self.runs.inouts.is_empty() {
            return Ok(Vec::new());
        }
        match t.area {
            Area::Frame => Ok(frame_fill(st, t.at, t.n / 4)),
            Area::Out(_) => st.words_at(t.area, &Int::from(t.at), t.n / 4).ok_or_else(|| "a called function is given an array to change of which it is not known what words it holds".to_string()),
        }
    }

    /// How the call is taken by words, where it can be; else why not, and the state is not to be used. (No proof is read here.) What the function is given to read
    /// is known by its words, or lies in what this function was given to read; and what it promises of each part is what a definition gives. (`Core.callWords`)
    fn by_words(&self, st: &mut SymState, t: Target, parts: &[Part<'a>]) -> Result<Plan<'a>, String> {
        let (ctx, c) = (self.ctx, self.c);
        call_touch(ctx, st, c, self.regs, self.runs, self.sp);
        let ids = self.words_found(st, &t)?;
        let env = callee_words(ctx, st, c, self.regs, self.runs, &ids, &t)
            .ok_or("a called function is given a run that is no part of a run this function was given to read, or that what it writes overlaps")?;
        for (_, args) in parts.iter().filter_map(|(_, _, value)| value.definition_use()) {
            put_unread(ctx, st, &env, args);
        }
        let promise = |&(o, m, value): &Part<'a>| {
            if o % 4 != 0 || m % 4 != 0 {
                return Err("a called function's `ensures` speaks of what is not whole words of the array it writes".to_string());
            }
            let used = value.definition_use().ok_or("a called function's `ensures` that is not what a definition gives: not here yet")?;
            call_promise(ctx, st, &env, (o / 4, m / 4), used)
        };
        let promises = parts.iter().map(promise).collect::<Result<Vec<_>, String>>()?;
        let says = call_says(ctx, st, &t, &promises);
        Ok(Plan { t, promises, says })
    }

    /// The called function writes one array for its caller, and may read it. What the array holds afterwards is known as values, where all that the function is
    /// given is; and by its words, where these are known. Where both are, the proof says whether to go by words: one promise of all the array then gives both,
    /// and promises of its parts give the words alone. (`Core.symCallWrites`)
    /// Where the `len` bytes lie that a called function is given to write, when their count is not written out. (`Core.dynPlace`)
    fn dyn_place(&self, st: &SymState, r: &str, len: &Row, stream: &mut ProofStream<'_>) -> Result<(Area, Row), String> {
        let no = "a called function is given bytes to write that are not seen to lie in a run given to write, or in the frame in use";
        if let Some((w, off)) = find_in_runs(self.ctx, &st.regs[r]) {
            let caller_len = self.ctx.outs_list.get(w).ok_or(no)?.len.row();
            entail(&st.facts, &r_tighten(&off), stream)?;
            entail(&st.facts, &r_tighten(len), stream)?;
            entail(&st.facts, &r_tighten(&r_sub(&caller_len, &r_add(&off, len))), stream)?;
            return Ok((Area::Out(w), off));
        }
        let cw = frame_at_reg(self.ctx, st, r).filter(|&cw| self.sp <= cw).ok_or(no)?;
        entail(&st.facts, &r_tighten(len), stream)?;
        entail(&st.facts, &r_tighten(&r_sub(&r_const_i64(-cw), len)), stream)?;
        Ok((Area::Frame, r_const_i64(cw)))
    }

    fn frame_read_disjoint_dyn(&self, run: &str, st: &SymState, cw: i64, len: &Row) -> bool {
        let cw_r = r_const_i64(cw);
        self.c.args.iter().zip(self.regs).all(|(a, ri)| {
            let ArgKind::Array(Mode::Read, ext) = &a.kind else { return true };
            let Some(cf) = frame_at_reg(self.ctx, st, ri) else { return true };
            let Some((li_r, _)) = bytes_len_row(ext, &self.runs.rmap, &st.regs) else { return false };
            let cf_r = r_const_i64(cf);
            may_share_reg(self.c, self.runs, run, ri, true)
                || (may_share_reg(self.c, self.runs, run, ri, false) && row_plain_eq(&st.facts, &cw_r, &cf_r) && row_plain_eq(&st.facts, len, &li_r))
                || at_once(&st.facts, &r_sub(&cw_r, &r_add(&cf_r, &li_r)))
                || at_once(&st.facts, &r_sub(&cf_r, &r_add(&cw_r, len)))
        })
    }

    /// A call of a function that writes one array whose length is given with it (or whose `ensures` bounds are not constants). (`Core.symCallDyn`)
    fn dyn_array(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let no = "a called function that writes for its caller, but not one array of which its contract says by numbers what each part holds: not here yet";
        let [(run, r, ext)] = self.runs.outs.as_slice() else { return Err(no.to_string()) };
        let ensure_part = |lo: &SExpr, hi: &SExpr| -> Option<(usize, usize)> {
            let (a, b) = (sexpr_num(lo)?, sexpr_num(hi)?);
            (a < b).then_some((a, b - a))
        };
        if self.c.result.is_some()
            || !self.c.ensures.iter().all(|(x, lo, hi, v)| x == run && (each_parts(v).is_some() || ensure_part(lo, hi).is_some()))
        {
            return Err(no.to_string());
        }
        let (len_row, _) = bytes_len_row(ext, &self.runs.rmap, &st.regs).ok_or(no)?;
        let (area, lo) = self.dyn_place(st, r, &len_row, stream)?;
        if !self.runs.inouts.is_empty() && !readable(self.ctx, area) {
            return Err("a called function is given an array to change that this function is given only to write".to_string());
        }
        if area == Area::Frame && !self.frame_read_disjoint_dyn(run, st, number(&lo).and_then(|v| v.to_i64()).unwrap_or(0), &len_row) {
            return Err("a called function is given bytes of the frame to write that it is given to read too".to_string());
        }
        let env = self.env(st, true)?;
        self.after(st);
        assume_result(self.ctx, self.c, &env, st, stream)?;
        st.write(Piece::new(area, lo.clone(), len_row.clone(), Vec::new(), false));
        for (_, e_lo, e_hi, value) in &self.c.ensures {
            if let Some((of, [body, x, first, last])) = each_parts(value) {
                let elo = eval_sexpr_num(self.ctx, e_lo, &env, st, Some(stream))?;
                let ehi = eval_sexpr_num(self.ctx, e_hi, &env, st, Some(stream))?;
                let efirst = eval_sexpr_num(self.ctx, first, &env, st, Some(stream))?;
                let elast = eval_sexpr_num(self.ctx, last, &env, st, Some(stream))?;
                let (ef, el) = (r_scale(&Int::from(of), &efirst), r_scale(&Int::from(of), &elast));
                let same = [r_sub(&ef, &elo), r_sub(&elo, &ef), r_sub(&el, &ehi), r_sub(&ehi, &el)];
                let inside = [elo.clone(), r_sub(&ehi, &elo), r_sub(&len_row, &ehi)];
                for row in same.iter().filter(|r| number(r).is_none_or(|n| !n.is_zero()))
                    .chain(inside.iter().filter(|r| number(r).is_none_or(|n| n.is_negative())))
                {
                    entail(&st.facts, row, stream)?;
                }
                let x_nm = x.as_atom().ok_or("a called function's `ensures`: bad comprehension variable")?.to_string();
                let each = Rc::new(Each { env: in_order(&env), x: x_nm, body: body.clone(), count: ANY / of as u128, elem: of });
                st.write(Piece::new(area, r_add(&lo, &elo), r_sub(&ehi, &elo), vec![Says::Made(each, None, lo.clone())], self.quiet));
            } else if let Some((o, n)) = ensure_part(e_lo, e_hi) {
                let elo = r_const_u64(o as u64);
                let ehi = r_const_u64((o + n) as u64);
                let need = r_sub(&len_row, &ehi);
                if number(&need).is_none_or(|v| v.is_negative()) {
                    entail(&st.facts, &need, stream)?;
                }
                match eval_mut(self.ctx, n, MutMode::Place(true), 200, &env, st, value, stream)? {
                    Followed::Value(v) => {
                        let start = r_add(&lo, &elo);
                        st.write(Piece::new(area, start.clone(), r_const_u64(n as u64), vec![Says::Value(v, start)], self.quiet));
                    }
                    Followed::List(_) => {
                        return Err("a called function's `ensures` of an array whose length is given with it has to say each element by its number".to_string());
                    }
                }
            } else {
                return Err("a called function's `ensures` of an array whose length is given with it has to say each element by its number".to_string());
            }
        }
        Ok(())
    }

    fn array(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        let Some((r, n, parts)) = writes(self.c, self.runs) else {
            return self.dyn_array(st, stream);
        };
        let Some((area, at)) = array_place(self.ctx, st, r, n) else {
            let dyn_out = find_in_runs(self.ctx, &st.regs[r]).is_some_and(|(w, off)| {
                self.ctx.outs_list.get(w).is_some_and(|o| number(&off).is_none() || number(&o.len.row()).is_none())
            });
            if dyn_out {
                return self.dyn_array(st, stream);
            }
            return Err(format!("a called function is given {n} bytes to write that are not seen to lie in a run given to write, or in the frame in use"));
        };
        let changes = !self.runs.inouts.is_empty();
        if changes && !readable(self.ctx, area) {
            return Err("a called function is given an array to change that this function is given only to write".to_string());
        }
        if area == Area::Frame && !frame_read_disjoint(self.ctx, st, self.c, self.regs, at, n) {
            return Err("a called function is given bytes of the frame to write that it is given to read too".to_string());
        }
        let valued = self.env(&mut st.clone(), true);
        let by_words = if valued.is_ok() { pop_words(stream)? } else { true };
        let planned = if by_words && (valued.is_err() || !changes || words_stand(st, area, at, n)) {
            let mut own = st.clone();
            self.by_words(&mut own, Target { area, at, n }, &parts).map(|plan| (own, plan))
        } else {
            Err("not asked for".to_string())
        };
        match (planned, valued) {
            (Ok((own, plan)), Ok(_)) if of_all(n, &parts).is_some() => {
                *st = own;
                self.by_value(st, (area, at, n), &parts, stream)?;
                name_words(self.ctx, st, (area, &Int::from(at), n), plan.promises);
                Ok(())
            }
            (Ok((own, plan)), _) => {
                *st = own;
                let env = if self.c.returns.is_some() { self.env(st, false)? } else { HashMap::new() };
                self.after_words(st, plan);
                assume_result(self.ctx, self.c, &env, st, stream)
            }
            (Err(_), Ok(_)) => self.by_value(st, (area, at, n), &parts, stream),
            (Err(words), Err(value)) => Err(format!("{value}; and by its words: {words}")),
        }
    }

    /// The called function writes an array for its caller, or nothing. (`Core.symCall'`)
    fn run(&self, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
        if self.runs.outs.is_empty() && self.c.ensures.is_empty() {
            self.number(st, stream)
        } else {
            self.array(st, stream)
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
) -> Result<SymState, String> {
    let c_arg_regs = callee_arg_regs(ctx.is_arm, c);
    let c_keeps = callee_keeps_set(ctx.is_arm, c);
    let cruns = c_runs(c, &c_arg_regs)?;
    if st.marks[ctx.sp_reg] {
        return Err("call with stack pointer depending on values kept out of the trace".to_string());
    }

    needs_of(ctx, c)?;
    pop_next(stream);
    let cenv_num: HashMap<String, Row> = c
        .args
        .iter()
        .enumerate()
        .map(|(i, a)| (a.name.clone(), st.regs[&c_arg_regs[i]].clone()))
        .collect();
    let quiet = writes_only(c, &cruns, |e| fn_trace_clean(c, e) || call_expr_clean(ctx, &st, c, &c_arg_regs, &cruns.rmap, e));
    let call = Call { ctx, c, regs: &c_arg_regs, keeps: &c_keeps, runs: &cruns, sp: sp_c, quiet };
    check_call_stack(ctx, c, sp_c, extra, &cenv_num, &st.facts, stream)?;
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
    call_asks_ok(ctx, c, &c_arg_regs, &cruns, &st, stream)?;

    // Lean asks these after the call's own rule (`symCall`, then `callQuiet` in `symNextBody`), of the state before the
    // call, and none reads the proof: their answers are found here and given after that rule's
    let apart = check_call_disjoint(ctx, c, &c_arg_regs, &st);
    let quiet = check_call_quiet_with_hidden(ctx, &st, c, &c_arg_regs, &cruns, &c.hidden, callee_nm);
    let clean_ret = call_returns_clean(ctx, &st, c, &c_arg_regs, &cruns, callee_nm);
    // what it was given, by its names, where what it promises beside equations speaks of it (`Core.givenAtCall`)
    let given = if c.post_facts.is_empty() { HashMap::new() } else { call.env(&mut st, true)? };
    // where each array lies that it is given to write (`Core.runLies`)
    let size = |a: &FnArg| match a.kind { ArgKind::Array(Mode::Out | Mode::Inout, Extent::Const(n)) => Some(n), _ => None };
    let runs: HashMap<String, (Area, i64)> = c.args.iter().zip(&c_arg_regs).filter_map(|(a, r)| Some((a.name.clone(), array_place(ctx, &st, r, size(a)?)?))).collect();
    call.run(&mut st, stream)?;
    apart?;
    quiet?;
    if clean_ret {
        st.marks.insert(callee_ret_reg(ctx.is_arm, c), false);
    }
    if c.post_facts.is_empty() {
        return Ok(st);
    }
    let mut names = given;
    names.extend(at_places(ctx, &|run| runs.get(run).copied(), &c.places, &mut st, stream)?);
    let names = with_result(c, &st.regs[&callee_ret_reg(ctx.is_arm, c)], names);
    c.post_facts.iter().try_for_each(|pf| suppose(true, ctx, pf, &names, &mut st, stream))?;
    Ok(st)
}
