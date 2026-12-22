//! Call verification: stack budgets, alignment/disjointness, feature needs, value arrays,
//! and all five call categories (`symCallL`, `symCallPlain`, `symCallB`, `symCallF`, `symCallW`).

use std::collections::{HashMap, HashSet};

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_floor_pos, parse_int, r_add, r_const, r_const_i64, r_const_u64, r_high, r_scale,
    r_scale_i64, r_sub, r_var, r_var_idx, r_word, rem_floor_pos, FactList, Int, Row, M64_U64,
    W32_U64,
};
use crate::expr::{
    assume_facts_many, each_of_strided, entail, eval_place_mut, eval_sexpr_assume, eval_slist,
    flat_key, flat_keys, held_values, is_word32_row, is_wown, key_ok, linpre_row, nameval,
    parse_rec_body, r_same_row, rec_bound_facts, returns_record, run_at, same_key, sym_know, w_env,
    w_high_of, w_id_of, weval,
};
use crate::parser::{ArgKind, FnDecl, ProofStream, ResultRange, SExpr};
use crate::state::{
    fn_trace_clean, mut_all_clean, set_mut_put_clean, sexpr_all_clean, sexpr_has_or,
    sexpr_names_ok, FlatKey, FnCtx, FrameRun, MutKey, RangeState, RecField, SpecVal, SymState,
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

fn valarray_at(contract: &FnDecl, c_regs: &[String], nm: &str) -> Option<(String, String, usize, usize)> {
    let reg_by_name = arg_reg_map(contract, c_regs);
    for (i, a) in contract.args.iter().enumerate() {
        if a.name == nm {
            if let ArgKind::ValArray { len_name, chunk, elem } = &a.kind {
                let rl = *reg_by_name.get(len_name.as_str())?;
                return Some((c_regs[i].clone(), rl.to_string(), *chunk as usize, *elem as usize));
            }
            return None;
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

fn valarray_span_disjoint_ok(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_arg_regs: &[String],
    st: &SymState,
    va_name: &str,
    by: &Row,
    ly: &Row,
    lg: &Int,
) -> bool {
    let Some((rx, rl, ch, el)) = valarray_at(c, c_arg_regs, va_name) else {
        return false;
    };
    if ch == 0 || el == 0 {
        return false;
    }
    if ly.v.is_empty() && ly.c.is_zero() {
        return true;
    }
    for (x0, r0, l0, ch0, el0) in &ctx.val_arrays_list {
        if let Some(d) = row_const_diff(&st.regs[&rx], &r_var(*r0)) {
            if d >= 0 && (d % 4) == 0 {
                let du = d as usize;
                if let Some((va_rx, va_rl, va_ch, va_el)) = valarray_at(ctx.fn_decl, &ctx.arg_regs, x0) {
                    if (ctx.reg_to_idx[&va_rx], ctx.reg_to_idx[&va_rl], va_ch, va_el)
                        == (*r0, *l0, *ch0, *el0)
                        && ch == *ch0
                        && el == *el0
                        && (du % el) == 0
                        && st.facts.plain(&r_sub(
                            &r_var(*l0),
                            &r_add(&r_const_u64(((du / el) * ch) as u64), &st.regs[&rl]),
                        ))
                    {
                        if lg.is_one() && in_frame_span(ctx, st, by, ly) {
                            return true;
                        }
                        for (u, v, lp) in &ctx.fn_decl.disjoint {
                            if !lp.is_positive() || !rem_floor_pos(lp, lg).is_zero() {
                                continue;
                            }
                            if (u == x0 && sub_span_of(ctx, st, by, ly, v))
                                || (v == x0 && sub_span_of(ctx, st, by, ly, u))
                            {
                                return true;
                            }
                        }
                    }
                }
                break;
            }
        }
    }
    if lg.is_one() {
        let sp_diff = row_const_diff(&st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]);
        let cf = row_const_diff(&st.regs[&rx], &ctx.entry_regs[ctx.sp_reg]);
        if let (Some(sp_d), Some(cf_v)) = (sp_diff, cf) {
            if sp_d <= cf_v && cf_v <= 0 {
                let max_fit = ((-cf_v) as usize) / el;
                let fits_frame = st.facts.plain(&r_sub(
                    &r_const_u64(((max_fit + 1) * ch - 1) as u64),
                    &st.regs[&rl],
                ));
                if fits_frame && any_buf_sub_span(ctx, st, by, ly) {
                    return true;
                }
                if let Some(cf2) = row_const_diff(by, &ctx.entry_regs[ctx.sp_reg]) {
                    if fits_frame && sp_d <= cf2 && st.facts.plain(&r_sub(&r_const_i64(cf_v - cf2), ly)) {
                        return true;
                    }
                    if cf_v <= cf2 && cf2 <= 0 {
                        let max_below = ((cf2 - cf_v) as usize) / el;
                        if st.facts.plain(&r_sub(
                            &r_const_u64(((max_below + 1) * ch - 1) as u64),
                            &st.regs[&rl],
                        )) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

pub fn check_call_align_ld(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_arg_regs: &[String],
    st: &SymState,
) -> Result<(), String> {
    let c_reg_by_name = arg_reg_map(c, c_arg_regs);
    for (x, al) in &c.aligns {
        if !al.is_positive() {
            continue;
        }
        if let Some(&r) = c_reg_by_name.get(x.as_str()) {
            if !is_aligned(ctx, &st.regs[r], al) {
                return Err(format!("argument `{x}` is not shown to be {al}-byte aligned"));
            }
        }
    }
    for (x, y, lg) in &c.disjoint {
        if !lg.is_positive() {
            continue;
        }
        let sx = span_row(c, c_arg_regs, &st.regs, x);
        let sy = span_row(c, c_arg_regs, &st.regs, y);
        match (sx, sy) {
            (Some((bx, lx)), Some((by, ly))) => {
                if !disjoint_pair_ok(ctx, st, &bx, &lx, &by, &ly, lg) {
                    return Err(format!("arguments `{x}` and `{y}` are not shown to be {lg}-byte disjoint"));
                }
            }
            (None, Some((by, ly))) => {
                if c_reg_by_name.contains_key(x.as_str())
                    && c_reg_by_name.contains_key(y.as_str())
                    && !valarray_span_disjoint_ok(ctx, c, c_arg_regs, st, x, &by, &ly, lg)
                {
                    return Err(format!("arguments `{x}` and `{y}` are not shown to be {lg}-byte disjoint"));
                }
            }
            (Some((bx, lx)), None) => {
                if c_reg_by_name.contains_key(x.as_str())
                    && c_reg_by_name.contains_key(y.as_str())
                    && !valarray_span_disjoint_ok(ctx, c, c_arg_regs, st, y, &bx, &lx, lg)
                {
                    return Err(format!("arguments `{x}` and `{y}` are not shown to be {lg}-byte disjoint"));
                }
            }
            (None, None) => {
                if c_reg_by_name.contains_key(x.as_str()) && c_reg_by_name.contains_key(y.as_str()) {
                    return Err(format!(
                        "arguments `{x}` and `{y}` have extents not handled for {lg}-byte disjointness"
                    ));
                }
            }
        }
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
    regions: Vec<(String, String, Option<String>)>,
    vas: Vec<(String, String, String, usize, usize)>,
    tables: Vec<(String, String, usize, String)>,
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
    let mut regions = Vec::new();
    let mut vas = Vec::new();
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
                let Some(lrn) = rmap.get(alen) else {
                    return Err(format!("callee `{}` bytes arg `{}` names unknown length arg `{alen}`", c.name, a.name));
                };
                regions.push((a.name.clone(), rn, Some(lrn.clone())));
            }
            ArgKind::BytesConst(_) => {
                regions.push((a.name.clone(), rn, None));
            }
            ArgKind::ValArray { len_name, chunk, elem } => {
                if let Some(lrn) = rmap.get(len_name) {
                    vas.push((a.name.clone(), rn, lrn.clone(), *chunk as usize, *elem as usize));
                }
            }
            ArgKind::Number => {}
        }
    }
    let lanes_map: HashMap<&str, &str> = c.lanes.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
    let mut tables = Vec::new();
    for (fnm, frn, fcnt) in &fixeds {
        if let Some(&l_nm) = lanes_map.get(fnm.as_str()) {
            if let Some(lrn) = rmap.get(l_nm) {
                tables.push((fnm.clone(), frn.clone(), fcnt / 8, lrn.clone()));
            }
        }
    }
    Ok(CalleeRuns { rmap, outs, fixeds, inouts, regions, vas, tables })
}

fn frame_at_reg(ctx: &FnCtx<'_>, st: &SymState, rname: &str) -> Option<i64> {
    row_const_diff(&st.regs[rname], &ctx.entry_regs[ctx.sp_reg])
}

fn frame_word_row(st: &SymState, off: i64) -> Option<Row> {
    if let Some((r, _)) = st.stack_mem.get(&off) {
        return Some(r.clone());
    }
    if let Some((x, _)) = st.stack_mem.get(&(off - 4)) {
        if is_word32_row(st, &r_word(x)) {
            return Some(r_high(x));
        }
        return w_high_of(st, x);
    }
    None
}

fn frame_word_id(st: &SymState, off: i64) -> Option<usize> {
    if let Some(&id) = st.frame_w.get(&off) {
        return Some(id);
    }
    let fw = frame_word_row(st, off)?;
    st.tab.find(&WordNode::Atom(r_word(&fw)))
}

fn frame_run_ids(st: &SymState, c_off: i64, nw: usize) -> Option<Vec<usize>> {
    let mut ids = Vec::with_capacity(nw);
    for k in 0..nw {
        ids.push(frame_word_id(st, c_off + 4 * k as i64)?);
    }
    Some(ids)
}

fn frame_run(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize, sp_c: i64) -> Option<(i64, Vec<usize>)> {
    let c_off = frame_at_reg(ctx, st, rname)?;
    if !(sp_c <= c_off && (c_off as i128) + (n as i128) <= 0 && (n % 8) == 0) {
        return None;
    }
    let ids = frame_run_ids(st, c_off, n / 4)?;
    Some((c_off, ids))
}

fn frame_fill(st: &mut SymState, cw: i64, nw: usize) -> Vec<usize> {
    let mut ids = Vec::with_capacity(nw);
    for k in 0..nw {
        if let Some(tid) = frame_word_id(st, cw + 4 * k as i64) {
            ids.push(tid);
        } else {
            let v = st.nvars;
            st.nvars += 1;
            ids.push(st.tab.w_atom(&r_var(v)));
        }
    }
    ids
}

fn frame_touch_span(st: &mut SymState, c_off: i64, cnt: usize) {
    for k in 0..(cnt / 4) {
        let off = c_off + 4 * k as i64;
        if !st.frame_w.contains_key(&off) {
            if let Some(fw) = frame_word_row(st, off) {
                st.tab.w_atom(&fw);
            }
        }
    }
}

fn call_frame_touch(ctx: &FnCtx<'_>, st: &mut SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, sp: i64) {
    let bytes = c.args.iter().zip(regs).filter_map(|(a, r)| match a.kind {
        ArgKind::BytesConst(n) => Some((r, n)),
        _ => None,
    });
    fn span((_, r, n): &(String, String, usize)) -> (&String, usize) { (r, *n) }
    for (rn, cnt) in runs.fixeds.iter().map(span).chain(bytes).chain(runs.inouts.iter().map(span)) {
        if let Some(off) = frame_at_reg(ctx, st, rn) {
            if sp <= off && off as i128 + cnt as i128 <= 0 && cnt % 8 == 0 {
                frame_touch_span(st, off, cnt);
            }
        }
    }
}

fn find_frame_run<'a>(
    ctx: &FnCtx<'_>,
    st: &'a SymState,
    rname: &str,
    cnt: usize,
    sp_c: i64,
) -> Option<&'a FrameRun> {
    let cw = frame_at_reg(ctx, st, rname)?;
    if !(sp_c <= cw && (cw as i128) + (cnt as i128) <= 0 && cnt > 0) {
        return None;
    }
    st.frame_runs
        .iter()
        .find(|fr| fr.off == cw && fr.byte_len() == cnt)
}

fn call_touch(ctx: &FnCtx<'_>, st: &mut SymState, c_outs: &[(String, String, usize)]) {
    if c_outs.len() == 1 {
        let rn = &c_outs[0].1;
        if let Some((w, _, _)) = find_in_runs(&st.regs[rn], &ctx.outs_list) {
            if st.intact.contains(&w) {
                let (_, r_idx, n0) = ctx.outs_list[w];
                let combined = &ctx.word_runs[..ctx.fixeds_list.len() + ctx.inouts_list.len()];
                if let Some(j) = run_at(r_idx, combined) {
                    for k in 0..(n0 / 4) {
                        let id = st.tab.intern(WordNode::Input(j, k));
                        st.wrote_w.insert((w, k), id);
                    }
                }
                st.intact.remove(&w);
            }
        }
    }
}

fn out_words(
    ctx: &FnCtx<'_>,
    st: &SymState,
    rname: &str,
    n: usize,
    need_inout: bool,
    out_span: Option<(usize, usize, usize)>,
) -> Option<(usize, usize)> {
    let (w, off, n0) = find_in_runs(&st.regs[rname], &ctx.outs_list)?;
    if ctx.mut_run(w) {
        return None;
    }
    if !off.v.is_empty() {
        return None;
    }
    let c = off.c.to_usize()?;
    let (ref onm, br, _) = ctx.outs_list[w];
    if !((c % 4) == 0 && c + n <= n0 && (n % 4) == 0) {
        return None;
    }
    if need_inout && !ctx.inouts_list.iter().any(|x| x.0 == *onm && x.1 == br && x.2 == n0) {
        return None;
    }
    if let Some((w0, first0, nw0)) = out_span {
        if !(w != w0 || c + n <= first0 * 4 || (first0 + nw0) * 4 <= c) {
            return None;
        }
    }
    if st.wrote.iter().any(|(wnm, _, _)| wnm == onm) {
        return None;
    }
    Some((w, c / 4))
}

fn known_words(st: &SymState, w: usize, first: usize, nw: usize) -> Option<Vec<usize>> {
    (0..nw).map(|k| st.wrote_w.get(&(w, first + k)).copied()).collect()
}

fn call_run(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, usize, Vec<usize>)> {
    let (w, first) = out_words(ctx, st, rname, n, true, None)?;
    Some((w, first, known_words(st, w, first, n / 4)?))
}

fn call_run_write(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, usize, Vec<usize>)> {
    let (w, first) = out_words(ctx, st, rname, n, false, None)?;
    Some((w, first, Vec::new()))
}

fn written_out_run(
    ctx: &FnCtx<'_>,
    st: &SymState,
    out_span: Option<(usize, usize, usize)>,
    rname: &str,
    n: usize,
) -> Option<Vec<usize>> {
    let (w, first) = out_words(ctx, st, rname, n, true, out_span)?;
    known_words(st, w, first, n / 4)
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

pub(crate) fn check_const_extent(
    off: &Row,
    span: &Int,
    bound_row: &Row,
    facts: &FactList,
) -> Option<usize> {
    if !off.v.is_empty() || off.c.is_negative() {
        return None;
    }
    let end = &off.c + span;
    if !facts.plain(&r_sub(bound_row, &r_const(end))) {
        return None;
    }
    off.c.to_usize()
}

pub(crate) fn check_const_extent_usize(off: &Row, span: &Int, bound: usize) -> Option<usize> {
    if !off.v.is_empty() || off.c.is_negative() {
        return None;
    }
    let end = &off.c + span;
    if end > Int::from(bound) {
        return None;
    }
    off.c.to_usize()
}

pub fn find_run_slice(ctx: &FnCtx<'_>, st: &SymState, rname: &str, lrow: &Row) -> Option<SpecVal> {
    let addr = &st.regs[rname];
    for (bnm, bbase) in &ctx.buf_base {
        if addr == bbase && lrow == &ctx.buf_len[bnm] {
            return Some(SpecVal::Buf(bnm.clone()));
        }
    }
    for (bnm, bbase) in &ctx.buf_base {
        if let Some(b_idx) = r_var_idx(bbase) {
            if addr.coeff_is_one(b_idx) {
                let off = r_sub(addr, bbase);
                if st.facts.plain(&off)
                    && st.facts.plain(lrow)
                    && st.facts.plain(&r_sub(&ctx.buf_len[bnm], &r_add(&off, lrow)))
                {
                    return Some(SpecVal::Slice(bnm.clone(), off, lrow.clone()));
                }
            }
        }
    }
    None
}

fn fixed_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, n: usize) -> Option<(usize, usize, usize)> {
    let addr = &st.regs[rname];
    let span = Int::from(n);
    if let Some((j, off, n0)) = find_in_runs(addr, &ctx.fixeds_list) {
        if let Some(c) = check_const_extent_usize(&off, &span, n0) {
            return Some((j, ctx.fixeds_list[j].1, c));
        }
    }
    for (k, &(br, lr)) in ctx.regions_list.iter().enumerate() {
        if addr.coeff_is_one(br) {
            let off = r_sub(addr, &r_var(br));
            if let Some(c) = check_const_extent(&off, &span, &lr.row(), &st.facts) {
                return Some((ctx.fixeds_list.len() + ctx.inouts_list.len() + k, br, c));
            }
        }
    }
    None
}

fn region_part(ctx: &FnCtx<'_>, st: &SymState, rname: &str, lrow: &Row) -> Option<(usize, Row, Row)> {
    let addr = &st.regs[rname];
    for &(br, lr) in &ctx.regions_list {
        if addr.coeff_is_one(br) {
            let off = r_sub(addr, &r_var(br));
            if st.facts.plain(&off) && st.facts.plain(&r_sub(&lr.row(), &r_add(&off, lrow))) {
                return Some((br, off, lrow.clone()));
            }
        }
    }
    None
}

// A callee reads the same input regardless of the form of its output equation.
fn byte_input(
    ctx: &FnCtx<'_>, st: &SymState, kind: &ArgKind, rn: &str, runs: &CalleeRuns,
    sp: i64, output: Option<(i64, usize)>,
) -> Option<WVal> {
    let (len, _) = bytes_len_row(kind, &runs.rmap, &st.regs)?;
    if let Some((br, off, n)) = region_part(ctx, st, rn, &len) {
        return Some(WVal::Span(br, off, n));
    }
    let ArgKind::BytesConst(n) = *kind else { return None };
    if n == 0 { return None; }
    let (at, ids) = frame_run(ctx, st, rn, n, sp)?;
    if let Some((dst, size)) = output {
        if at as i128 + n as i128 > dst as i128 && dst as i128 + size as i128 > at as i128 {
            return None;
        }
    }
    Some(WVal::WBytes(ids))
}

pub fn need_covered(ctx: &FnCtx<'_>, st: &SymState, what: &str) -> bool {
    if ctx.fn_decl.needs.iter().any(|h| ctx.table.covers(h, what)) {
        return true;
    }
    for (w0, a0, k0) in &ctx.fn_decl.needsif {
        if ctx.table.covers(w0, what) {
            if let Some(v0) = ctx.entry_arg(a0) {
                if r_same_row(&st.facts, v0, &r_const(k0.clone())) {
                    return true;
                }
            }
        }
    }
    false
}

pub fn check_instr_need(ctx: &FnCtx<'_>, st: &SymState, need: Option<&str>) -> Result<(), String> {
    if let Some(what) = need {
        if !need_covered(ctx, st, what) {
            return Err(format!(
                "instruction needs `{what}` of the processor, which this function's contract does not cover"
            ));
        }
    }
    Ok(())
}

pub fn needs_of(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_rmap: &HashMap<String, String>,
    st: &SymState,
) -> Result<(), String> {
    for w in &c.needs {
        if !need_covered(ctx, st, w) {
            return Err(format!("callee `{}` needs CPU feature `{w}` not declared by caller", c.name));
        }
    }
    for (w, arg, k) in &c.needsif {
        if need_covered(ctx, st, w) {
            continue;
        }
        let Some(rn) = c_rmap.get(arg) else {
            return Err(format!("callee `{}` conditional feature `{w}` not covered by caller", c.name));
        };
        let rv = &st.regs[rn];
        if st.facts.plain(&r_sub(&r_const(k - 1), rv)) || st.facts.plain(&r_sub(rv, &r_const(k + 1))) {
            continue;
        }
        let mut ok_if = false;
        for (w0, a0, k0) in &ctx.fn_decl.needsif {
            if ctx.table.covers(w0, w) && k0 == k {
                if let Some(v0) = ctx.entry_arg(a0) {
                    if r_same_row(&st.facts, rv, v0) {
                        ok_if = true;
                        break;
                    }
                }
            }
        }
        if !ok_if {
            return Err(format!("callee `{}` conditional feature `{w}` not covered by caller", c.name));
        }
    }
    Ok(())
}

fn call_mbounds_ok(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_fixeds: &[(String, String, usize)],
    sp_c: i64,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (x, o, bd) in &c.mbounds {
        for (xnm, rn, n) in c_fixeds {
            if xnm != x {
                continue;
            }
            if *o < 0 || (*o as usize) + 8 > *n {
                return Err("a called function bounds bytes outside its fixed run".to_string());
            }
            if let Some((fp_j, _, c0)) = fixed_part(ctx, st, rn, *n) {
                if fp_j < ctx.fixeds_list.len() {
                    let x0 = &ctx.fixeds_list[fp_j].0;
                    if ctx
                        .fn_decl
                        .mbounds
                        .iter()
                        .any(|(x1, o1, bd1)| x1 == x0 && *o1 == (c0 as i64) + *o && bd1 <= bd)
                    {
                        continue;
                    }
                    return Err("a called function bounds a number in a fixed run not bounded in caller".to_string());
                }
            }
            if let Some(cf) = frame_at_reg(ctx, st, rn) {
                if sp_c <= cf + *o && cf + *o + 8 <= 0 {
                    if let Some((slot_r, _)) = st.stack_mem.get(&(cf + *o)) {
                        entail(&st.facts, &r_sub(&r_const(bd - Int::one()), slot_r), stream)?;
                        continue;
                    }
                }
            }
            return Err("a called function bounds a number in memory not known to lie below that bound".to_string());
        }
    }
    Ok(())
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

fn call_reg_bounds_ok(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_arg_regs: &[String],
    sp_c: i64,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (x, o, sz, bd) in &c.reg_bounds {
        let mut matched = false;
        for (i, a) in c.args.iter().enumerate() {
            if a.name != *x {
                continue;
            }
            let ArgKind::BytesConst(n) = a.kind else {
                continue;
            };
            matched = true;
            if !o.checked_add(*sz).is_some_and(|end| end <= n) {
                return Err("rbelow extends past its read-only fixed buffer".to_string());
            }
            let Some(rn) = c_arg_regs.get(i) else {
                return Err("rbelow parameter register missing".to_string());
            };
            if let Some((x0, c0)) = bytes_const_part(ctx, st, rn, n) {
                if let Some(off0) = c0.checked_add(*o) {
                    if ctx.fn_decl.reg_bounds.iter().any(|(x1, o1, sz1, bd1)| {
                        x1 == &x0 && *o1 == off0 && *sz1 == *sz && bd1 <= bd
                    }) {
                        continue;
                    }
                }
                return Err(
                    "a called function bounds a field in a read-only buffer not bounded in caller"
                        .to_string(),
                );
            }
            if let Some(cf) = frame_at_reg(ctx, st, rn) {
                if let (Ok(o_i), Ok(sz_i)) = (i64::try_from(*o), i64::try_from(*sz)) {
                    if let Some(off_i) = cf.checked_add(o_i) {
                        if sp_c <= off_i && off_i.checked_add(sz_i).is_some_and(|end| end <= 0) {
                            if st.frame_runs.iter().any(|fr| {
                                fr.elem_bytes == *sz
                                    && fr.bounds.iter().any(|(bo, bd1)| {
                                        i64::try_from(*bo)
                                            .ok()
                                            .and_then(|boi| fr.off.checked_add(boi))
                                            == Some(off_i)
                                            && bo.checked_add(fr.elem_bytes).is_some_and(|e| e <= fr.byte_len())
                                            && bd1 <= bd
                                    })
                            }) {
                                continue;
                            }
                            if *sz == 8 {
                                if let Some((slot_r, _)) = st.stack_mem.get(&off_i) {
                                    entail(&st.facts, &r_sub(&r_const(bd - Int::one()), slot_r), stream)?;
                                    continue;
                                }
                            } else if *sz == 1 {
                                if let Some(slot_r) = st.frame_b.get(&off_i) {
                                    entail(&st.facts, &r_sub(&r_const(bd - Int::one()), slot_r), stream)?;
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            return Err(
                "a called function bounds a field in memory not known to lie below that bound"
                    .to_string(),
            );
        }
        if !matched {
            return Err("rbelow names an unknown read-only fixed buffer".to_string());
        }
    }
    Ok(())
}

fn val_expr_match(
    ctx: &FnCtx<'_>,
    st_m: &SymState,
    e1: &SExpr,
    e2: &SExpr,
    env1: &HashMap<String, WVal>,
    env2: &HashMap<String, WVal>,
) -> bool {
    if let (Some(l1), Some(l2)) = (e1.as_list(), e2.as_list()) {
        if l1.len() >= 2
            && l2.len() >= 2
            && l1[0].as_atom() == Some("call")
            && l2[0].as_atom() == Some("call")
        {
            if let (Some(n1), Some(n2)) = (l1[1].as_atom(), l2[1].as_atom()) {
                if !is_wown(n1) && n1 != "len" {
                    if n1 != n2 || l1.len() != l2.len() {
                        return false;
                    }
                    return l1[2..]
                        .iter()
                        .zip(l2[2..].iter())
                        .all(|(a1, a2)| val_expr_match(ctx, st_m, a1, a2, env1, env2));
                }
            }
        }
    }
    let Some(v1) = weval(ctx, &st_m.tab, st_m, env1, e1, 1000) else { return false };
    let Some(v2) = weval(ctx, &st_m.tab, st_m, env2, e2, 1000) else { return false };
    let Some(k1) = flat_key(&st_m.tab, &v1) else { return false };
    let Some(k2) = flat_key(&st_m.tab, &v2) else { return false };
    same_key(&st_m.facts, &k1, &k2)
}

fn call_val_arrays_ok(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_vas: &[(String, String, String, usize, usize)],
    sp_c: i64,
    cw_opt: Option<(i64, usize)>,
    wenv_c: &HashMap<String, WVal>,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let c_vs_map: HashMap<&str, (&str, &SExpr)> = c
        .valspecs
        .iter()
        .map(|(nm, idx_nm, ex)| (nm.as_str(), (idx_nm.as_str(), ex)))
        .collect();
    let p_vs_map: HashMap<&str, (&str, &SExpr)> = ctx
        .fn_decl
        .valspecs
        .iter()
        .map(|(nm, idx_nm, ex)| (nm.as_str(), (idx_nm.as_str(), ex)))
        .collect();
    for (xnm, rn, lrn, ch, el) in c_vas {
        if !(*ch > 0 && *el > 0 && (*el % 4) == 0) {
            return Err("invalid value-array parameters".to_string());
        }
        entail(&st.facts, &st.regs[lrn], stream)?;
        let addr = &st.regs[rn];
        let mut matched_va = None;
        for (x0, r0, l0, ch0, el0) in &ctx.val_arrays_list {
            let d = r_sub(addr, &r_var(*r0));
            if d.v.is_empty() && !d.c.is_negative() {
                if let Some(d0) = d.c.to_usize() {
                    if (d0 % 4) == 0 {
                        matched_va = Some((x0.as_str(), *l0, *ch0, *el0, d0));
                        break;
                    }
                }
            }
        }
        if let Some((x0, l0, ch0, el0, d0)) = matched_va {
            if !(*ch == ch0 && *el == el0 && (d0 % *el) == 0) {
                return Err("called function value array does not align with caller value array".to_string());
            }
            let shift = d0 / *el;
            entail(
                &st.facts,
                &r_sub(&r_var(l0), &r_add(&r_const_u64((shift * *ch) as u64), &st.regs[lrn])),
                stream,
            )?;
            if let Some(&(idx_c, ex_c)) = c_vs_map.get(xnm.as_str()) {
                let Some(&(idx_0, ex_0)) = p_vs_map.get(x0) else {
                    return Err("caller value array missing valspec required by callee".to_string());
                };
                let u = st.nvars;
                let mut st_m = st.clone();
                st_m.nvars = u + 1;
                let mut f_new = FactList::new();
                f_new.push(r_var(u));
                f_new.push(r_scale_i64(*ch as i64, &r_var(u)));
                f_new.push(r_sub(
                    &st.regs[lrn],
                    &r_add(&r_scale_i64(*ch as i64, &r_var(u)), &r_const_u64(*ch as u64)),
                ));
                f_new.push(r_sub(
                    &r_var(l0),
                    &r_add(
                        &r_scale_i64(*ch as i64, &r_var(u)),
                        &r_const_u64(((shift + 1) * *ch) as u64),
                    ),
                ));
                f_new.extend_rows(st.facts.items.iter().cloned());
                st_m.facts = f_new;
                let mut e1_env = wenv_c.clone();
                e1_env.insert(idx_c.to_string(), WVal::Num(r_var(u)));
                let mut e2_env = w_env(ctx);
                e2_env.insert(idx_0.to_string(), WVal::Num(r_add(&r_const_u64(shift as u64), &r_var(u))));
                if !val_expr_match(ctx, &st_m, ex_c, ex_0, &e1_env, &e2_env) {
                    return Err("called function value-array entries do not match caller value array".to_string());
                }
            }
        } else {
            let Some(cf) = frame_at_reg(ctx, st, rn) else {
                return Err("called function value array is neither a value-array slice nor in stack frame".to_string());
            };
            if !(sp_c <= cf && cf <= 0) {
                return Err("called function value array is neither a value-array slice nor in stack frame".to_string());
            }
            let max_n = ((-cf) as usize) / *el;
            let count = if let Some(&(idx_c, ex_c)) = c_vs_map.get(xnm.as_str()) {
                let mut cnt = 0usize;
                let nw = *el / 4;
                for ii in 0..max_n.min(64) {
                    let off = cf + (*el as i64) * (ii as i64);
                    if off + (*el as i64) > 0 {
                        break;
                    }
                    let mut fids: Option<Vec<usize>> = None;
                    if (nw % 2) == 0 {
                        let mut frows = Vec::with_capacity(nw);
                        let mut ok_f = true;
                        for p in 0..(nw / 2) {
                            match st.stack_mem.get(&(off + 8 * p as i64)) {
                                Some((cell_r, _)) if is_word32_row(st, &r_word(cell_r)) => {
                                    frows.push(cell_r.clone());
                                    frows.push(r_high(cell_r));
                                }
                                _ => {
                                    ok_f = false;
                                    break;
                                }
                            }
                        }
                        if ok_f {
                            let tids: Option<Vec<usize>> = frows
                                .iter()
                                .map(|fr| st.tab.find(&WordNode::Atom(r_word(fr))))
                                .collect();
                            if tids.is_some() {
                                fids = tids;
                            }
                        }
                    }
                    if fids.is_none() && (0..nw).all(|k| st.frame_w.contains_key(&(off + 4 * k as i64))) {
                        fids = Some((0..nw).map(|k| st.frame_w[&(off + 4 * k as i64)]).collect());
                    }
                    let Some(fids) = fids else { break };
                    let mut ne = wenv_c.clone();
                    ne.insert(idx_c.to_string(), WVal::Int(Int::from(ii)));
                    let Some(WVal::List(ws)) = weval(ctx, &st.tab, st, &ne, ex_c, 1000) else { break };
                    if ws.len() != nw {
                        break;
                    }
                    let ok_match = ws.iter().zip(fids.iter()).all(|(w, &fid)| {
                        matches!(w, WVal::Word(ps) if w_id_of(&st.tab, ps) == Some(fid))
                    });
                    if !ok_match {
                        break;
                    }
                    cnt += 1;
                }
                cnt
            } else {
                max_n
            };
            let span_end = cf + (*el as i64) * (count as i64);
            let disjoint = match cw_opt {
                None => true,
                Some((cw, cw_n)) => span_end <= cw || cw + (cw_n as i64) <= cf,
            };
            if !(sp_c <= cf && span_end <= 0 && disjoint) {
                return Err("called function value array in frame overlaps output or exceeds frame".to_string());
            }
            entail(
                &st.facts,
                &r_sub(&r_const_u64(((count + 1) * *ch - 1) as u64), &st.regs[lrn]),
                stream,
            )?;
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
    clear_range: bool,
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
    st.spill.clear();
    if clear_range {
        st.range = None;
    }
    st.low_clean.retain(|r| c_keeps.contains(r));
    st.vec_intact.retain(|vr| c_kv.contains(vr));
}

fn key_to_spec_val(ctx: &FnCtx<'_>, st: &SymState, k: &FlatKey) -> Option<SpecVal> {
    match k {
        FlatKey::Num(r) => Some(SpecVal::Row(r.clone())),
        FlatKey::Span(b_reg, off, len) => {
            let bvar = r_var(*b_reg);
            let (bnm, _) = ctx.buf_base.iter().find(|(_, base)| **base == bvar)?;
            if *off == r_const_i64(0) && *len == ctx.buf_len[bnm] {
                Some(SpecVal::Buf(bnm.clone()))
            } else {
                Some(SpecVal::Slice(bnm.clone(), off.clone(), len.clone()))
            }
        }
        FlatKey::WBytes(ids) => st
            .frame_runs
            .iter()
            .find(|fr| {
                fr.byte_len() == 4 * ids.len()
                    && frame_run_ids(st, fr.off, fr.byte_len() / 4).as_deref() == Some(ids.as_slice())
            })
            .map(|fr| SpecVal::Seq(fr.len, fr.f.clone(), fr.args.clone(), fr.elem_bytes)),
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

fn out_bounds_for(out_bounds: &[(String, usize, usize, Int)], run: &str, eb: usize, n: usize) -> Vec<(usize, Int)> {
    out_bounds
        .iter()
        .filter_map(|(x, o, sz, bd)| {
            if x == run && *sz == eb && o.checked_add(eb).is_some_and(|end| end <= n) {
                Some((*o, bd.clone()))
            } else {
                None
            }
        })
        .collect()
}

fn out_range_of(
    ctx: &FnCtx<'_>,
    st: &SymState,
    w_idx: usize,
    first_w: usize,
    n: usize,
    g_nm: &str,
    keys: &[FlatKey],
    out_bounds: &[(String, usize, usize, Int)],
    run_o: &str,
) -> Option<RangeState> {
    if first_w != 0 || !ctx.val_arrays_list.is_empty() {
        return None;
    }
    let run_name = ctx.outs_list.get(w_idx)?.0.clone();
    let svals: Option<Vec<SpecVal>> = keys.iter().map(|k| key_to_spec_val(ctx, st, k)).collect();
    let svals = svals?;
    let (_, _, _, hi, eb) = each_of_strided(ctx, g_nm, svals.len())?;
    if hi * eb != n {
        return None;
    }
    Some(RangeState {
        run_name,
        lo_row: r_const_u64(hi as u64),
        f_name: g_nm.to_string(),
        args: svals,
        from_start: true,
        elem_bytes: eb,
        bounds: out_bounds_for(out_bounds, run_o, eb, n),
    })
}

fn frame_run_of(
    ctx: &FnCtx<'_>,
    st: &SymState,
    cw: i64,
    n: usize,
    g_nm: &str,
    keys: &[FlatKey],
    out_bounds: &[(String, usize, usize, Int)],
    run_o: &str,
) -> Option<FrameRun> {
    if !ctx.val_arrays_list.is_empty() {
        return None;
    }
    let svals: Option<Vec<SpecVal>> = keys.iter().map(|k| key_to_spec_val(ctx, st, k)).collect();
    let svals = svals?;
    let (params, x, body, hi, eb) = each_of_strided(ctx, g_nm, svals.len())?;
    if hi * eb != n {
        return None;
    }
    let bitems = body.as_list()?;
    if bitems.len() < 2 || bitems[0].as_atom() != Some("call") {
        return None;
    }
    let h_nm = bitems[1].as_atom()?;
    if is_wown(h_nm) || h_nm == "len" {
        return None;
    }
    let dh = ctx.defs.get(h_nm)?;
    let env: HashMap<String, SpecVal> = params
        .iter()
        .cloned()
        .zip(svals.into_iter())
        .collect();
    let fargs: Option<Vec<Option<SpecVal>>> = bitems[2..]
        .iter()
        .map(|a| frame_arg_of(ctx, x, &env, a))
        .collect();
    let fargs = fargs?;
    if dh.params.len() != fargs.len() {
        return None;
    }
    Some(FrameRun {
        off: cw,
        len: hi,
        f: h_nm.to_string(),
        args: fargs,
        elem_bytes: eb,
        bounds: out_bounds_for(out_bounds, run_o, eb, n),
    })
}

enum OutTarget {
    Run { w_idx: usize, first_w: usize, is_bytes: bool },
    Frame { cw: i64, is_bytes: bool, frame_run: Option<FrameRun> },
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
        .and_then(|vs| flat_keys(&st.tab, &vs))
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

fn after_call(
    ctx: &FnCtx<'_>,
    c: &FnDecl,
    c_keeps: &HashSet<String>,
    st: &mut SymState,
    sp_c: i64,
    tgt: OutTarget,
    m_words: usize,
    promises: Vec<CallPromise<'_>>,
    rec_fields: Vec<RecField>,
    clean_out: Option<(i64, usize, usize)>,
) {
    let old_nv = st.nvars;
    let base_v = old_nv + ctx.reg_names.len();
    let is_rec = !rec_fields.is_empty();
    let ids: Vec<usize> = (0..m_words).map(|k| st.tab.w_atom(&r_var(base_v + k))).collect();
    let is_bytes = match tgt {
        OutTarget::Run { w_idx, first_w, is_bytes } => {
            st.prune_below_sp(sp_c);
            st.intact.remove(&w_idx);
            for (k, &tid) in ids.iter().enumerate() {
                st.wrote_w.insert((w_idx, first_w + k), tid);
            }
            is_bytes
        }
        OutTarget::Frame { cw, is_bytes, frame_run } => {
            let n_bytes = (4 * m_words) as i64;
            st.prune_below_sp(sp_c);
            st.invalidate_frame_range(cw, n_bytes);
            let w32 = Int::from(W32_U64);
            for j in 0..(m_words / 2) {
                let cell_r = r_add(&r_var(base_v + 2 * j), &r_scale(&w32, &r_var(base_v + 2 * j + 1)));
                st.stack_mem.insert(cw + 8 * j as i64, (cell_r, true));
            }
            if let Some(fr) = frame_run {
                st.frame_runs.insert(0, fr);
            }
            is_bytes
        }
    };
    if let Some(iv) = clean_out {
        st.frame_runs_clean.insert(0, iv);
    }
    st.nvars = base_v + m_words + usize::from(is_rec);
    clobber_regs(ctx, c, c_keeps, st, old_nv, true);
    st.fresh_words(base_v, m_words);
    if is_rec {
        st.facts.extend_rows(rec_bound_facts(base_v, &rec_fields));
        let u = base_v + m_words;
        for p in promises.into_iter().rev() {
            st.known_use.add(p.g, p.keys, u);
        }
        st.known_record.insert(0, (u, rec_fields, ids));
    } else {
        let held = if is_bytes { &mut st.known_held_b } else { &mut st.known_held };
        for p in promises.into_iter().rev() {
            held.add(p.g, p.keys, ids[p.lo..p.lo + p.n].to_vec());
        }
    }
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

pub fn callee_keeps_set(is_arm: bool, c: &FnDecl) -> HashSet<String> {
    if let Some(ref ks) = c.keeps {
        ks.iter().cloned().collect()
    } else if is_arm {
        ARM_CALLEE_SAVED.iter().map(|s| (*s).to_string()).collect()
    } else {
        X86_CALLEE_SAVED.iter().map(|s| (*s).to_string()).collect()
    }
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

/// Unified call / tail-call verification (`symCallL`, `symCallPlain`, `symCallB`, `symCallF`, `symCallW`).
pub fn tail_frame_operands_ok(ctx: &FnCtx<'_>, c: &FnDecl, st: &SymState) -> Result<(), String> {
    let c_arg_regs = callee_arg_regs(ctx.is_arm, c);
    for (i, a) in c.args.iter().enumerate() {
        match &a.kind {
            ArgKind::Out(_) | ArgKind::Fixed(_) | ArgKind::Inout(_) => {
                if frame_at_reg(ctx, st, &c_arg_regs[i]).is_some() {
                    return Err(format!(
                        "tail callee `{}` operand `{}` points into caller stack frame",
                        c.name, a.name
                    ));
                }
            }
            ArgKind::ValArray { .. } => {
                return Err(format!("tail callee `{}` with valarray not allowed", c.name));
            }
            _ => {}
        }
    }
    Ok(())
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
        if let (Some(cw), Some(sp_c)) = (frame_at_reg(ctx, st, rn), ctx.cur_sp_off(st)) {
            if sp_c <= cw {
                let in_frq = st.frame_runs_clean.iter().any(|&(o, len, eb)| {
                    o <= cw && (cw as i128) + (*cnt as i128) <= (o as i128) + ((len * eb) as i128)
                });
                if in_frq {
                    return true;
                }
            }
        }
        if let Some((_, mv, bc)) = caller_mut_at(ctx, st, rn, *cnt) {
            return mut_all_clean(bc, &mv);
        }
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

fn call_clean_frame_out(
    ctx: &FnCtx<'_>,
    st: &SymState,
    c: &FnDecl,
    cruns: &CalleeRuns,
    sp_c: i64,
) -> Option<(i64, usize, usize)> {
    let (_, ro, n_o, eval_e) = byte_output(c, cruns)?;
    if !cruns.vas.is_empty() || ro == ctx.sp_reg || n_o == 0 || !fn_trace_clean(c, eval_e) {
        return None;
    }
    let cw = frame_at_reg(ctx, st, ro)?;
    if -(ctx.fn_decl.stack as i128) <= (cw as i128)
        && sp_c <= cw
        && (cw as i128) + (n_o as i128) <= 0
    {
        let (cnt, eb) = eval_e
            .as_list()
            .filter(|its| its.len() >= 2 && its[0].as_atom() == Some("call"))
            .and_then(|its| its[1].as_atom())
            .and_then(|g| ctx.defs.get(g).map(|d| (g, d.params.len())))
            .and_then(|(g, np)| each_of_strided(ctx, g, np))
            .filter(|&(_, _, _, hi, ebytes)| hi * ebytes == n_o)
            .map_or((n_o, 1), |(_, _, _, hi, ebytes)| (hi, ebytes));
        Some((cw, cnt, eb))
    } else {
        None
    }
}

fn caller_mut_at(
    ctx: &FnCtx<'_>,
    st: &SymState,
    rn: &str,
    cnt: usize,
) -> Option<(MutKey, SpecVal, bool)> {
    if let Some((w, off, n0)) = find_in_runs(&st.regs[rn], &ctx.outs_list) {
        if ctx.mut_run(w) && off.v.is_empty() && off.c == Int::from(0) && n0 == cnt {
            let (mv, bc) = st.muts.get(&MutKey::Out(w))?;
            return Some((MutKey::Out(w), mv.clone(), *bc));
        }
        return None;
    }
    let cw = frame_at_reg(ctx, st, rn)?;
    let sp_c = ctx.cur_sp_off(st)?;
    if -(ctx.fn_decl.stack as i128) <= (cw as i128)
        && sp_c <= cw
        && (cw as i128) + (cnt as i128) <= 0
        && cnt > 0
    {
        let (mv, bc) = st.muts.get(&MutKey::Frame(cw, cnt))?;
        Some((MutKey::Frame(cw, cnt), mv.clone(), *bc))
    } else {
        None
    }
}

fn mut_callee_of<'a>(
    c: &'a FnDecl,
    cruns: &'a CalleeRuns,
) -> Option<(&'a str, &'a str, usize, &'a SExpr)> {
    if !(c.ensuresw.is_empty()
        && cruns.fixeds.is_empty()
        && cruns.vas.is_empty()
        && c.mbounds.is_empty()
        && c.lanes.is_empty()
        && cruns.tables.is_empty()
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
        && cruns.vas.is_empty()
        && c.mbounds.is_empty()
        && c.lanes.is_empty()
        && cruns.tables.is_empty()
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
        frame_at_reg(ctx, st, rn)
            .is_some_and(|cw| st.muts.keys().any(|k| k.overlaps_frame(cw, *n as i64)))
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
                        .is_some_and(|(_, mv, bc)| mut_all_clean(bc, &mv))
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
                    let Some(cf) = frame_at_reg(ctx, st, rn) else {
                        return Err(reason("fixed buffer"));
                    };
                    if (cnt % 8) != 0
                        || (0..(cnt / 8)).any(|k| {
                            st.stack_mem
                                .get(&(cf + 8 * k as i64))
                                .map_or(true, |&(_, mk)| mk)
                        })
                    {
                        return Err(reason("fixed buffer"));
                    }
                }
            }
            ArgKind::Inout(cnt_s) => {
                if !hidden.contains(&a.name) {
                    let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                    if let Some((_, mv, bc)) = caller_mut_at(ctx, st, rn, cnt) {
                        if !mut_all_clean(bc, &mv) {
                            return Err(reason("mutable buffer"));
                        }
                    } else if let Some(cf) = frame_at_reg(ctx, st, rn) {
                        if (cnt % 8) != 0
                            || (0..(cnt / 8)).any(|k| {
                                st.stack_mem
                                    .get(&(cf + 8 * k as i64))
                                    .map_or(true, |&(_, mk)| mk)
                            })
                        {
                            return Err(reason("fixed buffer"));
                        }
                    } else {
                        return Err(reason("fixed buffer"));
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

fn bind_bytes_arg_spec(
    ctx: &FnCtx<'_>,
    st: &SymState,
    kind: &ArgKind,
    rn: &str,
    runs: &CalleeRuns,
    sp_c: i64,
) -> Option<SpecVal> {
    let (lrow, _) = bytes_len_row(kind, &runs.rmap, &st.regs)?;
    if let Some(match_b) = find_run_slice(ctx, st, rn, &lrow) {
        return Some(match_b);
    }
    if let ArgKind::BytesConst(cnt) = kind {
        if let Some(cw) = frame_at_reg(ctx, st, rn) {
            if sp_c <= cw && (cw as i128) + (*cnt as i128) <= 0 && *cnt > 0 {
                if let Some(fr) = st
                    .frame_runs
                    .iter()
                    .find(|fr| fr.off == cw && fr.byte_len() == *cnt && fr.elem_bytes != 1)
                {
                    return Some(SpecVal::Seq(fr.len, fr.f.clone(), fr.args.clone(), fr.elem_bytes));
                }
                if let Some((mv, _)) = st.muts.get(&MutKey::Frame(cw, *cnt)) {
                    return Some(mv.clone());
                }
                if let Some(fr) = st
                    .frame_runs
                    .iter()
                    .find(|fr| fr.off == cw && fr.byte_len() == *cnt)
                {
                    return Some(SpecVal::Seq(fr.len, fr.f.clone(), fr.args.clone(), fr.elem_bytes));
                }
            }
        }
        if let Some((MutKey::Out(w), mv, _)) = caller_mut_at(ctx, st, rn, *cnt) {
            if out_mut_read_safe(ctx, st, runs, w) {
                return Some(mv.clone());
            }
        }
    }
    None
}

fn check_frame_fixed_no_overlap(
    ctx: &FnCtx<'_>,
    st: &SymState,
    fixeds: &[(String, String, usize)],
    cw: i64,
    n_o_i: i64,
    err_msg: &str,
) -> Result<(), String> {
    for (_, frn, fcnt) in fixeds {
        if let Some(cf) = frame_at_reg(ctx, st, frn) {
            if !(cf + (*fcnt as i64) <= cw || cw + n_o_i <= cf) {
                return Err(err_msg.to_string());
            }
        }
    }
    Ok(())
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
    ctx: &FnCtx<'_>, st: &SymState, c: &FnDecl, regs: &[String], runs: &CalleeRuns, sp: i64,
) -> Result<HashMap<String, SpecVal>, String> {
    let mut env = HashMap::new();
    for (a, rn) in c.args.iter().zip(regs) {
        let val = match &a.kind {
            ArgKind::Out(_) => continue,
            ArgKind::Number => SpecVal::Row(st.regs[rn].clone()),
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => bind_bytes_arg_spec(ctx, st, &a.kind, rn, runs, sp)
                .ok_or_else(|| format!("callee `{}` bytes arg `{}` does not match a caller buffer", c.name, a.name))?,
            ArgKind::Inout(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                let (_, mv, _) = caller_mut_at(ctx, st, rn, cnt).ok_or_else(|| {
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
    clean_ret: bool,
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
            other => {
                let known = held_values(st).into_iter().find(|(call, _)| *call == other);
                st.defined_nat.insert(0, (other.clone(), c.ret_range.hi.map(Int::from)));
                st.eqs.insert(0, (other, SpecVal::Row(rv.clone())));
                known.map(|(_, row)| row)
            }
        };
        if let Some(row) = equal {
            st.facts.push(r_sub(&rv, &row));
            st.facts.push(r_sub(&row, &rv));
        }
    }
    st.marks.insert(reg, !clean_ret);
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

    needs_of(ctx, c, &cruns.rmap, &st)?;
    sym_know(&mut st, stream, 200)?;
    let pre_regs = st.regs.clone();
    let passes_mut = cruns.outs.iter().any(|(_, r, _)| {
        find_in_runs(&st.regs[r], &ctx.outs_list).is_some_and(|(w, _, _)| ctx.mut_run(w))
    });
    let overlaps_fmut = call_overlaps_frame_mut(ctx, &st, &cruns);
    let mut_call_plan = if let Some((_, ro, n_o, eval_e)) = mut_callee_of(c, &cruns) {
        if let Some((tgt, _, _)) = caller_mut_at(ctx, &st, ro, n_o) {
            if is_tail {
                return Err("passing a byte-mode mutable run to a tail callee: not here yet".to_string());
            }
            Some((tgt, ro, n_o, eval_e))
        } else if passes_mut {
            return Err("passing a byte-mode mutable run to a callee requires exact offset 0 and matching length".to_string());
        } else if overlaps_fmut {
            return Err("passing a local mutable byte arena to a callee requires exact offset 0 and matching length".to_string());
        } else {
            None
        }
    } else if passes_mut {
        return Err("a `mut` array of bytes can be passed to a function only if its contract has one `mut [N]u8` and nothing else to write".to_string());
    } else if !cruns.inouts.is_empty() && c.ensuresw.is_empty() && overlaps_fmut {
        return Err("a local array of bytes can be passed as `mut` only to a function whose contract has one `mut [N]u8` and nothing else to write".to_string());
    } else {
        None
    };

    let cenv_num: HashMap<String, Row> = c
        .args
        .iter()
        .enumerate()
        .map(|(i, a)| (a.name.clone(), st.regs[&c_arg_regs[i]].clone()))
        .collect();
    check_call_stack(ctx, c, sp_c, extra, &cenv_num, &st.facts, stream)?;
    call_mbounds_ok(ctx, c, &cruns.fixeds, sp_c, &st, stream)?;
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
    check_call_align_ld(ctx, c, &c_arg_regs, &st)?;
    if !is_tail && callee_nm == ctx.fn_decl.name {
        let Some(ref dnm) = ctx.fn_decl.decreases else {
            return Err("recursive call without `decreases`".to_string());
        };
        let Some(orig_d) = ctx.entry_arg(dnm) else {
            return Err("recursive call `decreases` names no argument".to_string());
        };
        entail(&st.facts, &r_sub(&r_sub(orig_d, &cenv_num[dnm]), &r_const_i64(1)), stream)?;
    }

    // Trace cleanliness check on callee arguments (`Core.lean:callQuiet` & `callReturnsClean`)
    // Mirror `quietAtCall`: drop any `frame_runs_clean` interval overlapping a frame `out` of `c`.
    let out_frame_spans: Vec<(i64, usize)> = cruns
        .outs
        .iter()
        .filter_map(|(_, rn, n)| frame_at_reg(ctx, &st, rn).map(|o| (o, *n)))
        .collect();
    st.frame_runs_clean.retain(|&(o, len, eb)| {
        let blen = len * eb;
        out_frame_spans.iter().all(|&(co, cn)| {
            (o as i128) + (blen as i128) <= (co as i128)
                || (co as i128) + (cn as i128) <= (o as i128)
        })
    });
    let clean_out = if is_tail {
        None
    } else {
        call_clean_frame_out(ctx, &st, c, &cruns, sp_c)
    };
    check_call_quiet_with_hidden(ctx, &st, c, &c_arg_regs, &cruns, &c.hidden, callee_nm)?;
    let clean_ret = call_returns_clean(ctx, &st, c, &c_arg_regs, &cruns, callee_nm);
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
        for pf in &c.post_facts {
            if sexpr_has_or(pf) && !sexpr_names_ok(pf, &clean_name) {
                return Err(
                    "a disjunctive `postfact` may only depend on values allowed in the trace"
                        .to_string(),
                );
            }
        }
    }

    let st_ref = &mut st;
    let body_res: Result<(), String> = (|st: &mut SymState| -> Result<(), String> {

    // Case 0: `symCallMut` (single byte-mode `&mut [u8; N]` helper on `.out w` or `.frame cw n`)
    if let Some((tgt, ro, n_o, eval_e)) = mut_call_plan {
        if let MutKey::Frame(cw, fn_n) = tgt {
            if fn_n != n_o || !frame_read_disjoint(ctx, st, c, &c_arg_regs, cw, n_o) {
                return Err("a called function's read-only frame argument overlaps its mutable byte arena".to_string());
            }
        }
        let cenv = scalar_env(ctx, st, c, &c_arg_regs, &cruns, sp_c)?;
        let clean_post = ro != ctx.sp_reg && fn_trace_clean(c, eval_e);
        entail_below(c, &cenv_num, st, stream)?;
        st.prune_below_sp(sp_c);
        match tgt {
            MutKey::Out(w) => {
                let w_name = ctx.outs_list[w].0.clone();
                st.wrote.retain(|(run, _, _)| *run != w_name);
                st.wrote_w.retain(|&(run, _), _| run != w);
                st.intact.remove(&w);
                if st.range.as_ref().is_some_and(|rg| rg.run_name == w_name) {
                    st.range = None;
                }
                st.muts.remove(&MutKey::Out(w));
            }
            MutKey::Frame(cw, fn_n) => {
                st.invalidate_frame_range(cw, fn_n as i64);
                st.spill.clear();
            }
        }
        let base_v = st.nvars;
        st.nvars += ctx.reg_names.len();
        clobber_regs(ctx, c, &c_keeps, st, base_v, false);
        assume_result(ctx, c, &cenv, st, clean_ret, stream)?;
        let mv_post = eval_place_mut(ctx, n_o, true, 200, &cenv, st, eval_e, stream)?;
        let mv_post_c = set_mut_put_clean(clean_post, &mv_post);
        st.muts.insert(tgt, (mv_post_c, clean_post));
        return Ok(());
    }

    // Case 1: `symCallL` (lane table)
    if !c.lanes.is_empty() {
        if !cruns.vas.is_empty() {
            return Err("callee with both lane table and valarray not handled".to_string());
        }
        call_frame_touch(ctx, st, c, &c_arg_regs, &cruns, sp_c);
        if !(cruns.inouts.is_empty()
            && c.ensures.is_empty()
            && cruns.regions.is_empty()
            && c.returns.is_none()
            && c.result.is_none())
        {
            return Err("lane-table callee with extra outputs not handled".to_string());
        }
        if cruns.outs.len() != 1 || cruns.tables.len() != 1 {
            return Err("lane-table callee must have one out and one table".to_string());
        }
        let (ref run_o, ref ro, n_o) = cruns.outs[0];
        let (ref tx, ref tr, cnt_t, ref lr_t) = cruns.tables[0];
        let nb_r = &st.regs[lr_t];
        let cw = frame_at_reg(ctx, st, ro);
        let ct = frame_at_reg(ctx, st, tr);
        if !nb_r.v.is_empty() || nb_r.c.is_negative() {
            return Err("lane-table callee block count or frame buffers not constant".to_string());
        }
        let (Some(cw), Some(ct), Some(nb)) = (cw, ct, nb_r.c.to_usize()) else {
            return Err("lane-table callee block count or frame buffers not constant".to_string());
        };
        let n_o_i = n_o as i64;
        let t_bytes = (8 * cnt_t) as i64;
        if !(sp_c <= cw
            && cw + n_o_i <= 0
            && (n_o % 8) == 0
            && sp_c <= ct
            && ct + t_bytes <= 0
            && (ct + t_bytes <= cw || cw + n_o_i <= ct))
        {
            return Err("lane-table callee table/output outside frame or overlapping".to_string());
        }
        check_frame_fixed_no_overlap(
            ctx,
            st,
            &cruns.fixeds,
            cw,
            n_o_i,
            "lane-table callee fixed input overlaps output in frame",
        )?;
        intern_fixed_inputs(ctx, st, c, &c_arg_regs)?;
        let mut lanes_val = Vec::with_capacity(cnt_t);
        for li in 0..cnt_t {
            let Some((a, _)) = st.stack_mem.get(&(ct + 8 * li as i64)).cloned() else {
                return Err("lane table cell missing in stack frame".to_string());
            };
            let mut lids: Option<Vec<usize>> = None;
            let lane_span = Int::from(64u64) * Int::from(nb);
            if let Some((mf_j, mf_off, mf_cnt)) = find_in_runs(&a, &ctx.fixeds_list) {
                if let Some(c0) = check_const_extent_usize(&mf_off, &lane_span, mf_cnt) {
                    if (c0 % 4) == 0 {
                        lids = Some(
                            (0..(16 * nb))
                                .map(|k| st.tab.intern(WordNode::Input(mf_j, c0 / 4 + k)))
                                .collect(),
                        );
                    }
                }
            }
            if lids.is_none() {
                for (kr, &(br, lr)) in ctx.regions_list.iter().enumerate() {
                    if a.coeff_is_one(br) {
                        let off = r_sub(&a, &r_var(br));
                        if let Some(c0) = check_const_extent(&off, &lane_span, &lr.row(), &st.facts) {
                            if (c0 % 4) == 0 {
                                let j = ctx.fixeds_list.len() + ctx.inouts_list.len() + kr;
                                lids = Some(
                                    (0..(16 * nb))
                                        .map(|k| st.tab.intern(WordNode::Input(j, c0 / 4 + k)))
                                        .collect(),
                                );
                                break;
                            }
                        }
                    }
                }
            }
            if lids.is_none() {
                let fo = r_sub(&a, &ctx.entry_regs[ctx.sp_reg]);
                if fo.v.is_empty() {
                    if let Some(fo_i) = fo.c.to_i64() {
                        let b_sz = (64 * nb) as i64;
                        if sp_c <= fo_i && fo_i + b_sz <= 0 && (fo_i + b_sz <= cw || cw + n_o_i <= fo_i) {
                            let mut frows = Vec::with_capacity(16 * nb);
                            let mut ok_fr = true;
                            for kw in 0..(16 * nb) {
                                match frame_word_row(st, fo_i + 4 * kw as i64) {
                                    Some(fw) => frows.push(fw),
                                    None => {
                                        ok_fr = false;
                                        break;
                                    }
                                }
                            }
                            if ok_fr {
                                lids = Some(frows.iter().map(|fr| st.tab.w_atom(fr)).collect());
                            }
                        }
                    }
                }
            }
            let Some(lids) = lids else {
                return Err("lane address in table does not point to known blocks".to_string());
            };
            let blocks: Vec<WVal> = (0..nb)
                .map(|b| {
                    WVal::List(
                        lids[16 * b..16 * (b + 1)]
                            .iter()
                            .map(|&tid| WVal::Word(vec![(tid, 1)]))
                            .collect(),
                    )
                })
                .collect();
            lanes_val.push(WVal::List(blocks));
        }
        let mut wenv_l: HashMap<String, WVal> = HashMap::new();
        wenv_l.insert(tx.clone(), WVal::List(lanes_val));
        for (i, a) in c.args.iter().enumerate() {
            let rn = &c_arg_regs[i];
            match &a.kind {
                ArgKind::Number => {
                    wenv_l.insert(a.name.clone(), WVal::Num(st.regs[rn].clone()));
                }
                ArgKind::Fixed(cnt_s) => {
                    let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
                    if a.name == *tx {
                        if rn != tr || cnt != 8 * cnt_t {
                            return Err("lane table argument mismatch".to_string());
                        }
                    } else if let Some((_, fp_r, fp_off)) = fixed_part(ctx, st, rn, cnt) {
                        wenv_l.insert(a.name.clone(), WVal::Part(fp_r, fp_off, cnt));
                    } else if let Some((_, fr_ids)) = frame_run(ctx, st, rn, cnt, sp_c) {
                        wenv_l.insert(a.name.clone(), WVal::WBytes(fr_ids));
                    } else {
                        return Err("lane-table callee fixed arg not in readable run or frame".to_string());
                    }
                }
                _ => {}
            }
        }
        let mut out_rows = Vec::new();
        let mut a_off = 0usize;
        for (erun, epart, eval_e) in &c.ensuresw {
            let Some((p_lo, m_bytes)) = *epart else {
                return Err("lane-table callee ensuresw does not partition output run".to_string());
            };
            if erun != run_o || p_lo != a_off || (m_bytes % 4) != 0 {
                return Err("lane-table callee ensuresw does not partition output run".to_string());
            }
            let mut use_hit = None;
            if let Some(items) = eval_e.as_list() {
                if items.len() == 3 && items[0].as_atom() == Some("call") && items[1].as_atom() == Some("bytes_of") {
                    if let Some(WVal::Use(h)) = nameval(ctx, st, &wenv_l, &items[2], 250, false) {
                        use_hit = st.known_use.by_val.get(&h).cloned();
                    }
                }
            }
            let nw = m_bytes / 4;
            let base_w = st.nvars;
            st.nvars += nw;
            let w_rows: Vec<Row> = (0..nw).map(|k| r_var(base_w + k)).collect();
            let w_ids: Vec<usize> = w_rows.iter().map(|wr| st.tab.w_atom(wr)).collect();
            st.fresh_words(base_w, nw);
            if let Some((ufn, uks)) = use_hit {
                st.known_held.add(&ufn, uks, w_ids);
            }
            out_rows.extend(w_rows);
            a_off += m_bytes;
        }
        if out_rows.len() * 4 != n_o {
            return Err("lane-table callee ensuresw word count mismatch".to_string());
        }
        entail_below(c, &cenv_num, st, stream)?;
        st.prune_below_sp(sp_c);
        st.invalidate_frame_range(cw, n_o_i);
        let w32 = Int::from(W32_U64);
        for j in 0..(out_rows.len() / 2) {
            let cell_r = r_add(&out_rows[2 * j], &r_scale(&w32, &out_rows[2 * j + 1]));
            st.stack_mem.insert(cw + 8 * j as i64, (cell_r, true));
        }
        let old_nv = st.nvars;
        st.nvars += ctx.reg_names.len();
        clobber_regs(ctx, c, &c_keeps, st, old_nv, true);
        return Ok(());
    }

    // A scalar call may also assign an explicit list to a caller output.
    let explicit = matches!(c.ensures.as_slice(), [(_, _, _, e)]
        if e.as_list().and_then(|v| v.first()?.as_atom()) == Some("list")) && out_frame_spans.is_empty();
    if ((cruns.outs.is_empty() && c.ensures.is_empty()) || explicit)
        && cruns.fixeds.is_empty() && cruns.inouts.is_empty() && c.ensuresw.is_empty()
    {
        if !cruns.vas.is_empty() {
            return Err("plain callee with valarray not handled".to_string());
        }
        let dst = if explicit {
            let (_, r, n, e) = byte_output(c, &cruns).ok_or("expected one complete byte list")?;
            let (w, offset, len) = find_in_runs(&st.regs[r], &ctx.outs_list).ok_or("expected a caller output buffer")?;
            if ctx.mut_run(w) {
                return Err("a called function's byte list extends outside the caller's output".to_string());
            }
            let first = offset.c.to_usize().filter(|_| offset.v.is_empty()).ok_or("expected a fixed output offset")?;
            let end = first.checked_add(n).filter(|&end| end <= len).ok_or("byte list outside output buffer")?;
            Some((w, first, end, e))
        } else {
            None
        };
        let cenv = scalar_env(ctx, st, c, &c_arg_regs, &cruns, sp_c)?;
        entail_below(c, &cenv_num, st, stream)?;
        st.prune_below_sp(sp_c);
        let base_v = st.nvars;
        st.nvars += ctx.reg_names.len();
        clobber_regs(ctx, c, &c_keeps, st, base_v, false);
        assume_result(ctx, c, &cenv, st, clean_ret, stream)?;
        if let Some((w, first, end, expr)) = dst {
            let rows = eval_slist(ctx, 100, end - first, &cenv, st, expr, stream)?;
            if rows.len() != end - first {
                return Err("byte list length differs from output length".to_string());
            }
            let name = &ctx.outs_list[w].0;
            let mut wrote: Vec<_> = rows.into_iter().enumerate()
                .map(|(i, x)| (name.clone(), r_const_u64((first + i) as u64), x)).collect();
            wrote.extend(st.wrote.drain(..).filter(|(run, off, _)| {
                run != name || (off.v.is_empty() && (off.c < Int::from(first) || off.c >= Int::from(end)))
            }));
            st.wrote = wrote;
            st.intact.remove(&w);
            st.wrote_w.retain(|&(run, _), _| run != w);
            st.range = None;
            st.spill.clear();
        }
        return Ok(());
    }

    // Case 3: `symCallB` (byte-level ensures writing into caller out run or stack frame, optionally also returning a scalar)
    if cruns.inouts.is_empty() && c.ensuresw.is_empty() {
        if !cruns.vas.is_empty()
            || !c.mbounds.is_empty()
            || !cruns.fixeds.is_empty()
            || c.result.is_some()
        {
            return Err("the byte-output call rule does not cover fixed inputs, memory bounds, value arrays or a named result".to_string());
        }
        call_touch(ctx, st, &cruns.outs);
        call_frame_touch(ctx, st, c, &c_arg_regs, &cruns, sp_c);
        let call_b_plan: Result<(bool, usize, usize, i64, &str, usize, CallPromise<'_>), String> = (|| {
            let (run_o, ro, n_o, eval_e) = byte_output(c, &cruns)
                .ok_or_else(|| "byte-output callee ensures must cover one full out run".to_string())?;
            let call_b_tgt = if let Some((w_idx, first_w, _)) = call_run_write(ctx, st, ro, n_o) {
                Some((true, w_idx, first_w, 0i64))
            } else if let Some(cw) = frame_at_reg(ctx, st, ro) {
                if sp_c <= cw
                    && (cw as i128) + (n_o as i128) <= 0
                    && cw.rem_euclid(8) == 0
                    && (n_o % 8) == 0
                    && n_o > 0
                    && n_o <= 2048
                {
                    Some((false, 0, 0, cw))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((is_run, w_idx, first_w, cw)) = call_b_tgt else {
                return Err(format!("the {n_o}-byte call output must cover whole 4-byte words of a writable run or whole 8-byte cells of the caller's frame"));
            };
            let mut wenv_b: HashMap<String, WVal> = HashMap::new();
            for (i, a) in c.args.iter().enumerate() {
                let rn = &c_arg_regs[i];
                match &a.kind {
                    ArgKind::Number => {
                        wenv_b.insert(a.name.clone(), WVal::Num(st.regs[rn].clone()));
                    }
                    ArgKind::Bytes(_) | ArgKind::BytesConst(_) => {
                        let output = (!is_run).then_some((cw, n_o));
                        let value = byte_input(ctx, st, &a.kind, rn, &cruns, sp_c, output)
                            .ok_or_else(|| format!("callee `{callee_nm}` bytes arg `{}` needs a separate readable run", a.name))?;
                        wenv_b.insert(a.name.clone(), value);
                    }
                    _ => {}
                }
            }
            let used = eval_e
                .as_list()
                .and_then(definition_use)
                .ok_or("a called function's `ensures` that is not what a definition gives: not here yet")?;
            Ok((is_run, w_idx, first_w, cw, run_o, n_o, call_promise(ctx, st, &wenv_b, (0, n_o / 4), used)?))
        })();
        match call_b_plan {
            Err(what) => {
                // Fallback: `symCallFrameInit` (general positive-length `&out [u8; N]` stack arena init)
                if let Some((_, ro, n_o, eval_e)) = frame_out_callee_of(c, &cruns) {
                    if let Some(cw) = frame_at_reg(ctx, st, ro) {
                        if -(ctx.fn_decl.stack as i128) <= (cw as i128)
                            && sp_c <= cw
                            && (cw as i128) + (n_o as i128) <= 0
                            && frame_read_disjoint(ctx, st, c, &c_arg_regs, cw, n_o)
                            && !is_strided_le_bytes(ctx, eval_e)
                        {
                            let cenv = scalar_env(ctx, st, c, &c_arg_regs, &cruns, sp_c)?;
                            entail_below(c, &cenv_num, st, stream)?;
                            st.prune_below_sp(sp_c);
                            st.invalidate_frame_range(cw, n_o as i64);
                            st.spill.clear();
                            let base_v = st.nvars;
                            st.nvars += ctx.reg_names.len();
                            clobber_regs(ctx, c, &c_keeps, st, base_v, false);
                            assume_result(ctx, c, &cenv, st, clean_ret, stream)?;
                            let mv_post = eval_place_mut(ctx, n_o, true, 200, &cenv, st, eval_e, stream)?;
                            let clean_post = clean_out.is_some();
                            let mv_post_c = set_mut_put_clean(clean_post, &mv_post);
                            st.muts.insert(MutKey::Frame(cw, n_o), (mv_post_c, clean_post));
                            return Ok(());
                        }
                    }
                }
                return Err(what);
            }
            Ok((is_run, w_idx, first_w, cw, run_o, n_o, promise)) => {
                let (g_nm, ks) = (promise.g, &promise.keys);
                entail_below(c, &cenv_num, st, stream)?;
                let cenv_ret = if c.returns.is_some() {
                    scalar_env(ctx, st, c, &c_arg_regs, &cruns, sp_c)?
                } else {
                    HashMap::new()
                };
                let promoted_svals: Option<Vec<SpecVal>> = if !is_run
                    && ctx.val_arrays_list.is_empty()
                    && -(ctx.fn_decl.stack as i128) <= (cw as i128)
                    && n_o == 4 * (n_o / 4)
                    && frame_out_callee_of(c, &cruns).is_some()
                {
                    ks.iter().map(|k| key_to_spec_val(ctx, st, k)).collect()
                } else {
                    None
                };
                let out_rg = if is_run {
                    out_range_of(ctx, st, w_idx, first_w, n_o, g_nm, ks, &c.out_bounds, run_o)
                } else {
                    None
                };
                let out_tgt = if is_run {
                    OutTarget::Run { w_idx, first_w, is_bytes: true }
                } else {
                    let fr = frame_run_of(ctx, st, cw, n_o, g_nm, ks, &c.out_bounds, run_o);
                    OutTarget::Frame { cw, is_bytes: true, frame_run: fr }
                };
                after_call(ctx, c, &c_keeps, st, sp_c, out_tgt, n_o / 4, vec![promise], Vec::new(), clean_out);
                if is_run {
                    st.range = out_rg;
                }
                assume_result(ctx, c, &cenv_ret, st, clean_ret, stream)?;
                if let Some(svals) = promoted_svals {
                    st.muts.insert(
                        MutKey::Frame(cw, n_o),
                        (SpecVal::MutCall(n_o, g_nm.to_string(), svals), clean_out.is_some()),
                    );
                }
                return Ok(());
            }
        }
    }

    // Case 4 & 5: `symCallF` (writes into caller stack frame) or `symCallW` (writes into caller out/inout run)
    let in_frame = cruns.outs.iter().any(|(_, rn, _)| frame_at_reg(ctx, st, rn).is_some());
    if !in_frame {
        call_touch(ctx, st, &cruns.outs);
    }
    call_frame_touch(ctx, st, c, &c_arg_regs, &cruns, sp_c);
    if cruns.outs.len() != 1 || c.ensuresw.is_empty() {
        return Err("a called function that writes for its caller, but not one run of words: not here yet".to_string());
    }
    let (ref run_o, ref ro, n_o) = cruns.outs[0];
    let is_inout = cruns.inouts.len() == 1 && cruns.inouts[0] == cruns.outs[0];
    if !(is_inout || cruns.inouts.is_empty()) {
        return Err("word-output callee inout mismatch".to_string());
    }
    if c.ensuresw.iter().any(|(erun, _, _)| erun != run_o) {
        return Err("a called function that writes for its caller, but not one run of words: not here yet".to_string());
    }
    intern_fixed_inputs(ctx, st, c, &c_arg_regs)?;

    let (cw_opt, w_idx, first_w, out_ids) = if in_frame {
        let Some(cw) = frame_at_reg(ctx, st, ro) else {
            return Err("word-output callee frame buffer outside frame or misaligned".to_string());
        };
        if !(sp_c <= cw && cw + (n_o as i64) <= 0 && (n_o % 8) == 0) {
            return Err("word-output callee frame buffer outside frame or misaligned".to_string());
        }
        check_frame_fixed_no_overlap(
            ctx,
            st,
            &cruns.fixeds,
            cw,
            n_o as i64,
            "word-output callee fixed input overlaps output in frame",
        )?;
        let ids = frame_fill(st, cw, n_o / 4);
        (Some((cw, n_o)), 0usize, 0usize, ids)
    } else {
        let cr = if is_inout {
            call_run(ctx, st, ro, n_o)
        } else {
            call_run_write(ctx, st, ro, n_o)
        };
        let Some((wi, fw, ids)) = cr else {
            return Err("word-output callee output run not valid words of caller output".to_string());
        };
        (None, wi, fw, ids)
    };

    let out_span = if in_frame { None } else { Some((w_idx, first_w, n_o / 4)) };
    let mut wenv_w: HashMap<String, WVal> = HashMap::new();
    for (i, a) in c.args.iter().enumerate() {
        let rn = &c_arg_regs[i];
        match &a.kind {
            ArgKind::Number => {
                wenv_w.insert(a.name.clone(), WVal::Num(st.regs[rn].clone()));
            }
            ArgKind::Fixed(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
                if let Some((_, fp_r, fp_off)) = fixed_part(ctx, st, rn, cnt) {
                    wenv_w.insert(a.name.clone(), WVal::Part(fp_r, fp_off, cnt));
                } else if let Some((_, fr_ids)) = frame_run(ctx, st, rn, cnt, sp_c) {
                    wenv_w.insert(a.name.clone(), WVal::WBytes(fr_ids));
                } else if let Some(wo_ids) = written_out_run(ctx, st, out_span, rn, cnt) {
                    wenv_w.insert(a.name.clone(), WVal::WBytes(wo_ids));
                } else {
                    return Err(format!("callee `{callee_nm}` fixed arg `{}` not in readable run or frame", a.name));
                }
            }
            ArgKind::Bytes(_) | ArgKind::BytesConst(_) => {
                let value = byte_input(ctx, st, &a.kind, rn, &cruns, sp_c, cw_opt)
                    .ok_or_else(|| format!("callee `{callee_nm}` bytes arg `{}` needs a separate readable run", a.name))?;
                wenv_w.insert(a.name.clone(), value);
            }
            ArgKind::Inout(_) => {
                wenv_w.insert(a.name.clone(), WVal::WBytes(out_ids.clone()));
            }
            _ => {}
        }
    }

    // its promise: the run is the bytes of a serialized record, or its parts are those of the words definitions give
    let no_definition = "a called function's `ensures` that is not what a definition gives: not here yet";
    let mut rec_fields: Vec<RecField> = Vec::new();
    let mut promises = Vec::with_capacity(c.ensuresw.len());
    let record = match c.ensuresw.as_slice() {
        [(_, None, e)] => bytes_of_what(e).filter(|its| its.len() == 4 && its[0].as_atom() == Some("let")),
        _ => None,
    };
    if let Some(its) = record {
        if !cruns.vas.is_empty() {
            return Err(no_definition.to_string());
        }
        let layout = "a called function's serialized record layout does not match the definition";
        let rec_x = its[1].as_atom().ok_or(layout)?;
        let used = its[2].as_list().and_then(definition_use).ok_or(no_definition)?;
        let fields = parse_rec_body(rec_x, &its[3]).ok_or(layout)?;
        let def = ctx.defs.get(used.0).ok_or(no_definition)?;
        let fnames: Vec<&str> = fields.iter().map(|rf| rf.name()).collect();
        let uniq: HashSet<&str> = fnames.iter().copied().collect();
        let total_w: usize = fields.iter().map(|rf| rf.nwords()).sum();
        if total_w != n_o / 4 || uniq.len() != fnames.len() || !returns_record(&fnames, &def.body) {
            return Err(layout.to_string());
        }
        promises.push(call_promise(ctx, st, &wenv_w, (0, n_o / 4), used)?);
        rec_fields = fields;
    } else {
        for (_, part, e) in &c.ensuresw {
            let (first, size) = part.unwrap_or((0, n_o));
            if first % 4 != 0 || size % 4 != 0 || size == 0 || first > n_o || size > n_o - first {
                return Err("a called function's `ensures` speaks of what is not whole words within the run it writes".to_string());
            }
            let used = bytes_of_what(e).and_then(definition_use).ok_or(no_definition)?;
            promises.push(call_promise(ctx, st, &wenv_w, (first / 4, size / 4), used)?);
        }
    }
    entail_below(c, &cenv_num, st, stream)?;
    call_val_arrays_ok(ctx, c, &cruns.vas, sp_c, cw_opt, &wenv_w, st, stream)?;

    let tgt = match cw_opt {
        Some((cw, _)) => OutTarget::Frame { cw, is_bytes: false, frame_run: None },
        None => OutTarget::Run { w_idx, first_w, is_bytes: false },
    };
    after_call(ctx, c, &c_keeps, st, sp_c, tgt, n_o / 4, promises, rec_fields, clean_out);
    Ok(())
    })(st_ref);
    body_res?;
    if c.post_facts.is_empty() {
        return Ok(vec![st]);
    }
    let cpost_env = call_post_env(ctx, c, &c_arg_regs, &pre_regs, &st);
    assume_facts_many(ctx, &c.post_facts, &cpost_env, vec![st], stream)
}
