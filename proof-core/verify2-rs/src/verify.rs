//! Top-level symbolic path verification engine (`explore`, `onward`, loop/join generalization,
//! return/tail-call verification, and multi-function contract checking) for `ode-verify2`.

use std::collections::{HashMap, HashSet};
use std::path::Path;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    parse_int, pow2, r_add, r_const, r_const_i64, r_const_u64, r_scale_i64, r_signed,
    r_sub, r_var, FactList, Int, Row, M64_U64,
};
use crate::calls::{
    callee_arg_regs, callee_keeps_set, callee_ret_reg, check_call_align_ld, check_call_stack,
    check_instr_need, do_sym_call, find_run_slice, needs_of,
};
use crate::expr::{
    as_num, assume_fact, cells_shown, check_ensuresw, check_fact, each_of, entail, entail_eq,
    eval_sexpr, expand_eq, lanes_shown, linpre_row, linpre_row_num, quot_rem, range_shown,
    refute_dead, suppose_lanes_cells, suppose_range, sym_know, sym_reveal_reg,
};
use crate::parser::{
    parse_proof, parse_statement, ArgKind, DefDecl, FnDecl, Place, ProofItem, ProofSection,
    ProofStream, Statement,
};
use crate::state::{FlagRel, FnCtx, LoopSeen, SpecVal, SymState, ARM_REGS, X86_REGS};
use crate::step::{
    aligned64, counted_from, eval_table_expr, eval_vec128, eval_vec512, find_in_runs,
    frame_span_goals, is_aligned, reg_name_from_bind, sym_spill_store, sym_store4, sym_store8_out,
    sym_store_words, sym_vec16, sym_vec4, sym_word_addr, vec_of, vec_of_512, TableVal,
};
use crate::table::{
    is_mask_placeholder, is_vec_placeholder, parse_row, vec_reg_index, wide_to_vec, BindVal,
    EffExpr, EffStmt, Table,
};
use crate::word::{KnownMap, WordTab};

const MAX_STEPS: usize = 100_000;
const MAX_CLEARS: usize = 16;

fn place_marked_set<'a>(ctx: &FnCtx<'_>, pl: &'a Place) -> &'a HashSet<String> {
    if ctx.result_pass {
        &pl.marked_result
    } else {
        &pl.marked
    }
}

fn place_marked_frame_set<'a>(ctx: &FnCtx<'_>, pl: &'a Place) -> &'a HashSet<i64> {
    if ctx.result_pass {
        &pl.marked_frame_result
    } else {
        &pl.marked_frame
    }
}

fn build_place_env(
    ctx: &FnCtx<'_>,
    pl: &Place,
    st: &SymState,
    kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    // (`Core.lean:placeEnv`. No name is given twice here: the parser refuses a place that does.)
    let mut penv = ctx.env.clone();
    for (nm, o) in &pl.frame_vars {
        let (v, _) = st
            .stack_mem
            .get(o)
            .ok_or_else(|| format!("at {kind} {} stack slot {o} is not initialized", pl.pc))?;
        penv.insert(nm.clone(), SpecVal::Row(v.clone()));
    }
    for (nm, rn) in &pl.names {
        let r = st
            .regs
            .get(rn)
            .ok_or_else(|| format!("at {kind} {} register `{rn}` is out of range", pl.pc))?;
        penv.insert(nm.clone(), SpecVal::Row(r.clone()));
    }
    Ok(penv)
}

fn check_arrive_join(
    ctx: &FnCtx<'_>,
    pl: &Place,
    first_j: &SymState,
    arr_st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for kr in &pl.keep {
        if arr_st.regs.get(kr) != first_j.regs.get(kr) {
            return Err(format!("at join place {} register {kr} does not match first arrival", pl.pc));
        }
    }
    for &r in ctx.reg_names {
        if !first_j.marks[r] && arr_st.marks[r] {
            return Err(format!(
                "at join place {} register {r} may depend on values kept out of the trace",
                pl.pc
            ));
        }
    }
    for (&o, &(ref fv, fmk)) in &first_j.stack_mem {
        match arr_st.stack_mem.get(&o) {
            Some((av, amk)) if av == fv => {
                if !fmk && *amk {
                    return Err(format!(
                        "at join place {} stack slot {o} may depend on values kept out of the trace",
                        pl.pc
                    ));
                }
            }
            _ => {
                return Err(format!("at join place {} stack slot {o} does not match first arrival", pl.pc));
            }
        }
    }
    for &(_, o) in &pl.frame_vars {
        match arr_st.stack_mem.get(&o) {
            Some((_, amk)) => {
                if first_j.gen_slot_marks.get(&o) == Some(&false) && *amk {
                    return Err(format!(
                        "at join place {} stack slot {o} may depend on values kept out of the trace",
                        pl.pc
                    ));
                }
            }
            None => {
                return Err(format!("at join place {} stack slot {o} is not initialized", pl.pc));
            }
        }
    }
    for &vr in &first_j.vec_intact {
        if !arr_st.vec_intact.contains(&vr) {
            return Err(format!("at join place {} callee-saved vector register v{vr} was modified", pl.pc));
        }
    }
    let penv = build_place_env(ctx, pl, arr_st, "join place")?;
    for fct in &pl.facts {
        check_fact(ctx, fct, &penv, arr_st, stream)?;
    }
    if !pl.lanes.is_empty() || !pl.cells.is_empty() {
        sym_know(arr_st, stream, 200)?;
        lanes_shown(ctx, pl, arr_st)?;
        cells_shown(ctx, pl, arr_st)?;
    }
    range_shown(ctx, pl, &penv, arr_st, stream)
}

fn build_join_first(
    ctx: &FnCtx<'_>,
    base_st: &SymState,
    st: &SymState,
    pl: &Place,
) -> Result<SymState, String> {
    if !pl.keep.contains(ctx.sp_reg)
        || pl.names.iter().any(|(_, rn)| !st.regs.contains_key(rn))
        || pl.frame_vars.iter().any(|(_, o)| !st.stack_mem.contains_key(o))
        || (!pl.cells.is_empty() && !ctx.val_arrays_list.is_empty())
    {
        return Err(format!("at join place {} invalid keep/name/slot/cell clause", pl.pc));
    }
    let bn = base_st.nvars;
    for kr in &pl.keep {
        let r = st
            .regs
            .get(kr)
            .ok_or_else(|| format!("at join place {} unknown kept register `{kr}`", pl.pc))?;
        if r.max_var() > bn {
            return Err(format!(
                "at join place {} kept register {kr} depends on a value not in scope",
                pl.pc
            ));
        }
    }
    let marked_frame = place_marked_frame_set(ctx, pl);
    let mut first_j = base_st.clone();
    for kr in &pl.keep {
        first_j.regs.insert(kr.clone(), st.regs[kr].clone());
    }
    first_j.stack_mem = st
        .stack_mem
        .iter()
        .filter(|(&o, (v, _))| !pl.is_dropped_frame(o) && v.max_var() <= bn)
        .map(|(&o, (v, mk))| (o, (v.clone(), *mk || marked_frame.contains(&o))))
        .collect();
    for &o in &pl.frame_keep {
        if !first_j.stack_mem.contains_key(&o) {
            return Err(format!(
                "at join place {} kept stack slot {o} depends on a value not in scope",
                pl.pc
            ));
        }
    }
    first_j.gen_slot_marks.clear();
    for o in pl.gen_frame_vars() {
        let mk = st.stack_mem.get(&o).map_or(true, |(_, m)| *m) || marked_frame.contains(&o);
        first_j.gen_slot_marks.insert(o, mk);
    }
    first_j.vec_intact = base_st
        .vec_intact
        .iter()
        .copied()
        .filter(|vr| st.vec_intact.contains(vr))
        .collect();
    let marked = place_marked_set(ctx, pl);
    for &r in ctx.reg_names {
        first_j.marks.insert(r.to_string(), st.marks[r] || marked.contains(r));
    }
    Ok(first_j)
}

fn generalize_state(ctx: &FnCtx<'_>, pl: &Place, src: &SymState) -> SymState {
    let mut g = src.clone();
    g.wrote.clear();
    g.wrote_w.clear();
    g.intact.clear();
    g.vec.clear();
    g.spill.clear();
    g.frame_w.clear();
    g.range = None;
    g.flags_zf = None;
    g.flags_cf = None;
    g.flag_mark_zf = true;
    g.flag_mark_cf = true;
    g.low_clean.clear();
    let base_v = g.nvars;
    let gslots = pl.gen_frame_vars();
    let f_base = base_v + ctx.reg_names.len();
    g.nvars = f_base + gslots.len();
    for (r_idx, &r) in ctx.reg_names.iter().enumerate() {
        if !pl.keep.contains(r) {
            let v = r_var(base_v + r_idx);
            g.facts.push(v.clone());
            g.facts.push(r_sub(&r_const_u64(M64_U64), &v));
            g.regs.insert(r.to_string(), v);
        }
    }
    g.stack_mem.retain(|&o, _| !pl.is_dropped_frame(o));
    for (k, &o) in gslots.iter().enumerate() {
        let v = r_var(f_base + k);
        g.facts.push(v.clone());
        g.facts.push(r_sub(&r_const_u64(M64_U64), &v));
        let mk = src.gen_slot_marks.get(&o).copied().unwrap_or(true);
        g.stack_mem.insert(o, (v, mk));
    }
    g
}

fn arrive_loop(
    ctx: &FnCtx<'_>,
    pl: &Place,
    seen: &LoopSeen,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for kr in &pl.keep {
        if st.regs.get(kr) != seen.first.regs.get(kr) {
            return Err(format!(
                "at place {} register {kr} does not hold what it held on first coming there",
                pl.pc
            ));
        }
    }
    for &r in ctx.reg_names {
        if !seen.first.marks[r] && st.marks[r] {
            return Err(format!(
                "at place {} register {r} may depend on values kept out of the trace",
                pl.pc
            ));
        }
    }
    for (&o, &(ref fv, fmk)) in &seen.first.stack_mem {
        match st.stack_mem.get(&o) {
            Some((av, amk)) if av == fv => {
                if !fmk && *amk {
                    return Err(format!(
                        "at place {} stack slot {o} may depend on values kept out of the trace",
                        pl.pc
                    ));
                }
            }
            _ => {
                return Err(format!(
                    "at place {} stack slot {o} does not hold what it held on first coming there",
                    pl.pc
                ));
            }
        }
    }
    for &(_, o) in &pl.frame_vars {
        match st.stack_mem.get(&o) {
            Some((_, amk)) => {
                if seen.first.gen_slot_marks.get(&o) == Some(&false) && *amk {
                    return Err(format!(
                        "at place {} stack slot {o} may depend on values kept out of the trace",
                        pl.pc
                    ));
                }
            }
            None => {
                return Err(format!("at place {} stack slot {o} is not initialized", pl.pc));
            }
        }
    }
    for &vr in &seen.first.vec_intact {
        if !st.vec_intact.contains(&vr) {
            return Err(format!("at place {} callee-saved vector register v{vr} was modified", pl.pc));
        }
    }
    let penv = build_place_env(ctx, pl, st, "place")?;
    for fct in &pl.facts {
        check_fact(ctx, fct, &penv, st, stream)?;
    }
    if !pl.lanes.is_empty() || !pl.cells.is_empty() {
        sym_know(st, stream, 200)?;
        lanes_shown(ctx, pl, st)?;
        cells_shown(ctx, pl, st)?;
    }
    range_shown(ctx, pl, &penv, st, stream)?;
    let (Some(ref dec_e), Some(ref orig_dec)) = (&pl.decreases, &seen.dec) else {
        return Err(format!("at place {} a loop back-edge requires a `decreases` measure", pl.pc));
    };
    let new_dec_v = eval_sexpr(ctx, dec_e, &penv, st, Some(stream))?;
    let new_dec = as_num(ctx, new_dec_v, &penv, st, Some(stream))?;
    entail(&st.facts, &r_sub(&r_sub(orig_dec, &new_dec), &r_const_i64(1)), stream)
}

fn check_return_body(
    ctx: &FnCtx<'_>,
    st_r: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (run_nm, part, val_e) in &ctx.fn_decl.ensuresw {
        check_ensuresw(ctx, st_r, run_nm, *part, val_e, stream)?;
    }
    for (run_nm, lo_e, hi_e, val_e) in &ctx.fn_decl.ensures {
        if !ctx.out_len.contains_key(run_nm) {
            return Err(format!("ensures names unknown out buffer `{run_nm}`"));
        }
        let rg = st_r
            .range
            .clone()
            .ok_or_else(|| format!("unsupported non-range ensures in verify2-rs: {val_e:?}"))?;
        let val_items = val_e
            .as_list()
            .ok_or_else(|| format!("unsupported non-range ensures in verify2-rs: {val_e:?}"))?;
        if !(val_items.len() >= 2
            && val_items[0].as_atom() == Some("call")
            && val_items[1].as_atom() == Some(rg.f_name.as_str()))
        {
            return Err(format!("unsupported non-range ensures in verify2-rs: {val_e:?}"));
        }
        let mut vs = Vec::with_capacity(val_items.len() - 2);
        for ae in &val_items[2..] {
            vs.push(eval_sexpr(ctx, ae, &ctx.env, st_r, Some(stream))?);
        }
        if vs != rg.args {
            return Err("ensures range arguments do not match loop place".to_string());
        }
        let Some((_, _, _, hi_n)) = each_of(ctx, &rg.f_name, vs.len()) else {
            return Err("ensures range is not an `(each ... 0 hi)` list".to_string());
        };
        let lo_raw = eval_sexpr(ctx, lo_e, &ctx.env, st_r, Some(stream))?;
        let top_raw = eval_sexpr(ctx, hi_e, &ctx.env, st_r, Some(stream))?;
        let lo_v = as_num(ctx, lo_raw, &ctx.env, st_r, Some(stream))?;
        let top_v = as_num(ctx, top_raw, &ctx.env, st_r, Some(stream))?;
        entail(&st_r.facts, &lo_v, stream)?;
        entail(&st_r.facts, &r_scale_i64(-1, &lo_v), stream)?;
        entail(&st_r.facts, &r_sub(&top_v, &r_const_u64(hi_n as u64)), stream)?;
        entail(&st_r.facts, &r_sub(&r_const_u64(hi_n as u64), &top_v), stream)?;
        let done_goal = if rg.from_start {
            r_sub(&rg.lo_row, &r_const_u64(hi_n as u64))
        } else {
            r_scale_i64(-1, &rg.lo_row)
        };
        entail(&st_r.facts, &done_goal, stream)?;
        if *run_nm != rg.run_name {
            return Err("ensures names a different out buffer than loop place".to_string());
        }
    }
    if let Some(ref rb) = ctx.fn_decl.ret_below {
        let ret_r = st_r.regs[&ctx.ret_reg].clone();
        entail(&st_r.facts, &r_sub(&r_const(rb - Int::one()), &ret_r), stream)?;
    }
    if let Some(ref ret_e) = ctx.fn_decl.returns {
        let want = eval_sexpr(ctx, ret_e, &ctx.env, st_r, Some(stream))?;
        let rv = SpecVal::Row(st_r.regs[&ctx.ret_reg].clone());
        expand_eq(ctx, &want, &rv, st_r, stream)?;
    }
    Ok(())
}

fn check_return_split(
    ctx: &FnCtx<'_>,
    st_r: &mut SymState,
    stream: &mut ProofStream<'_>,
    fuel: usize,
) -> Result<(), String> {
    if fuel > 0 && matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "split") {
        stream.pos += 1;
        let row = match stream.pop()? {
            ProofItem::Know(r) => r.clone(),
            _ => return Err("split expects a row (`k ...`)".to_string()),
        };
        if row.max_var() > st_r.nvars {
            return Err("split row references an unknown variable".to_string());
        }
        let mut st_pos = st_r.clone();
        st_pos.facts.push(row.clone());
        check_return_split(ctx, &mut st_pos, stream, fuel - 1)?;
        let mut st_neg = st_r.clone();
        st_neg.facts.push(r_sub(&r_const_i64(-1), &row));
        check_return_split(ctx, &mut st_neg, stream, fuel - 1)?;
        Ok(())
    } else {
        check_return_body(ctx, st_r, stream)
    }
}

fn result_follows_trace(ctx: &FnCtx<'_>) -> bool {
    ctx.fn_decl.result.is_some() && (ctx.result_pass || ctx.fn_decl.result_dep.is_none())
}

fn check_return_invariants(
    ctx: &FnCtx<'_>,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    entail_eq(&st.facts, &st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg], stream)?;
    if st.marks[ctx.sp_reg] {
        return Err("at return stack pointer may depend on values kept out of the trace".to_string());
    }
    if ctx.is_arm {
        entail_eq(&st.facts, &st.regs["x30"], &ctx.entry_regs["x30"], stream)?;
        if st.marks["x30"] {
            return Err("at return link register x30 may depend on values kept out of the trace".to_string());
        }
    }
    for r in &ctx.callee_saved {
        entail_eq(&st.facts, &st.regs[r], &ctx.entry_regs[r], stream)?;
    }
    for &vr in &ctx.callee_saved_vec {
        if !st.vec_intact.contains(&vr) {
            return Err(format!("at return callee-saved vector register v{vr} was modified"));
        }
    }
    if result_follows_trace(ctx) && st.marks[&ctx.ret_reg] {
        return Err("at return the returned value may depend on values kept out of the trace".to_string());
    }
    Ok(())
}

fn settle_stack_at(ctx: &FnCtx<'_>, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let sp_off_now = r_sub(&st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]);
    if !sp_off_now.v.is_empty() {
        let mut sm_keys: Vec<i64> = st.stack_mem.keys().copied().collect();
        sm_keys.sort_unstable();
        let sp_keys: Vec<Row> = st.spill.keys().cloned().collect();
        let cur_sig = (st.regs[ctx.sp_reg].clone(), sm_keys.clone(), sp_keys.clone());
        if st.stack_at.as_ref() != Some(&cur_sig) {
            let mut goals = vec![
                r_add(&sp_off_now, &r_const_i64(ctx.fn_decl.stack)),
                r_scale_i64(-1, &sp_off_now),
            ];
            for so in sm_keys {
                goals.push(r_sub(&r_const_i64(so), &sp_off_now));
            }
            for sp_k in sp_keys {
                goals.push(r_sub(&sp_k, &sp_off_now));
            }
            let missing: Vec<Row> = goals.into_iter().filter(|g| !st.facts.plain(g)).collect();
            for g in &missing {
                entail(&st.facts, g, stream)?;
            }
            st.facts.extend_rows(missing);
            st.frame_w.clear();
            st.stack_at = Some(cur_sig);
        }
    } else {
        st.stack_at = None;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn onward(
    ctx: &FnCtx<'_>,
    base_st: &SymState,
    seen: &[LoopSeen],
    jstack: &HashSet<u64>,
    jdone: &mut HashMap<u64, SymState>,
    mut st: SymState,
    pc: u64,
    stream: &mut ProofStream<'_>,
    fuel: usize,
) -> Result<(), String> {
    if let Some(pl) = ctx.proof.places.get(&pc) {
        if pl.is_join {
            if jstack.contains(&pc) {
                return Err(format!("at join place {pc} a path returns to it (add `decreases` for a loop)"));
            }
            if let Some(first_j) = jdone.get(&pc) {
                return check_arrive_join(ctx, pl, first_j, &mut st, stream);
            }
            let first_j = build_join_first(ctx, base_st, &st, pl)?;
            check_arrive_join(ctx, pl, &first_j, &mut st, stream)?;
            let mut gj = generalize_state(ctx, pl, &first_j);
            let penv2 = build_place_env(ctx, pl, &gj, "join place")?;
            for fct in &pl.facts {
                assume_fact(ctx, fct, &penv2, &mut gj, Some(stream))?;
            }
            suppose_lanes_cells(ctx, pl, &mut gj)?;
            suppose_range(ctx, pl, &penv2, &mut gj, stream)?;
            let mut next_jstack = jstack.clone();
            next_jstack.insert(pc);
            explore(ctx, base_st, seen, &next_jstack, jdone, gj, pc, stream, fuel)?;
            jdone.insert(pc, first_j);
            return Ok(());
        }
        // Loop place: check ALL active enclosing loop entries (`Core.lean:seen.find?`)!
        if let Some(entry) = seen.iter().rev().find(|e| e.pc == pc) {
            return arrive_loop(ctx, pl, entry, &mut st, stream);
        }
        // First arrival at this loop place: check invariants, generalize, push onto `seen`.
        if !pl.keep.contains(ctx.sp_reg)
            || pl.names.iter().any(|(_, rn)| !st.regs.contains_key(rn))
            || pl.frame_vars.iter().any(|(_, o)| !st.stack_mem.contains_key(o))
            || (!pl.cells.is_empty() && !ctx.val_arrays_list.is_empty())
        {
            return Err(format!("at place {pc} invalid keep/name/slot/cell clause"));
        }
        let penv = build_place_env(ctx, pl, &st, "place")?;
        for fct in &pl.facts {
            check_fact(ctx, fct, &penv, &mut st, stream)?;
        }
        if !pl.lanes.is_empty() || !pl.cells.is_empty() {
            sym_know(&mut st, stream, 200)?;
            lanes_shown(ctx, pl, &st)?;
            cells_shown(ctx, pl, &st)?;
        }
        range_shown(ctx, pl, &penv, &mut st, stream)?;

        let marked = place_marked_set(ctx, pl);
        let marked_frame = place_marked_frame_set(ctx, pl);
        let mut first_snap = st.clone();
        for &r in ctx.reg_names {
            first_snap.marks.insert(r.to_string(), st.marks[r] || marked.contains(r));
        }
        first_snap.gen_slot_marks.clear();
        for o in pl.gen_frame_vars() {
            let mk = st.stack_mem.get(&o).map_or(true, |(_, m)| *m) || marked_frame.contains(&o);
            first_snap.gen_slot_marks.insert(o, mk);
        }
        first_snap.stack_mem = st
            .stack_mem
            .iter()
            .filter(|(&o, _)| !pl.is_dropped_frame(o))
            .map(|(&o, (v, mk))| (o, (v.clone(), *mk || marked_frame.contains(&o))))
            .collect();

        let mut pst = generalize_state(ctx, pl, &first_snap);
        for &r in ctx.reg_names {
            pst.marks.insert(r.to_string(), first_snap.marks[r]);
        }
        let penv2 = build_place_env(ctx, pl, &pst, "place")?;
        for fct in &pl.facts {
            assume_fact(ctx, fct, &penv2, &mut pst, Some(stream))?;
        }
        suppose_lanes_cells(ctx, pl, &mut pst)?;
        suppose_range(ctx, pl, &penv2, &mut pst, stream)?;

        let dec_val = if let Some(ref dec_e) = pl.decreases {
            let dv = eval_sexpr(ctx, dec_e, &penv2, &mut pst, Some(stream))?;
            let dr = as_num(ctx, dv, &penv2, &mut pst, Some(stream))?;
            entail(&pst.facts, &dr, stream)?;
            Some(dr)
        } else {
            None
        };

        let mut next_seen = seen.to_vec();
        next_seen.push(LoopSeen { pc, dec: dec_val, first: first_snap });
        let inner_base = pst.clone();
        let empty_jstack = HashSet::new();
        let mut inner_jdone = HashMap::new();
        return explore(ctx, &inner_base, &next_seen, &empty_jstack, &mut inner_jdone, pst, pc, stream, fuel);
    }

    explore(ctx, base_st, seen, jstack, jdone, st, pc, stream, fuel)
}

#[allow(clippy::too_many_arguments)]
fn explore(
    ctx: &FnCtx<'_>,
    base_st: &SymState,
    seen: &[LoopSeen],
    jstack: &HashSet<u64>,
    jdone: &mut HashMap<u64, SymState>,
    mut st: SymState,
    mut pc: u64,
    stream: &mut ProofStream<'_>,
    mut fuel: usize,
) -> Result<(), String> {
    'step: loop {
        if fuel == 0 {
            return Err("a path longer than the verifier goes".to_string());
        }
        fuel -= 1;

        let Some(&(nxt, ref need_opt, ref row_text)) = ctx.fn_decl.instrs.get(&pc) else {
            return Err(format!("pc {pc} has no instruction"));
        };

        // Consume any `clear` trace-reveal items attached to `pc`
        for _ in 0..MAX_CLEARS {
            match stream.peek() {
                Some(ProofItem::Clear(at_pc, reg_nm, ex)) if *at_pc == pc => {
                    let reg_nm = reg_nm.clone();
                    let ex = ex.clone();
                    stream.pos += 1;
                    sym_reveal_reg(ctx, &mut st, &reg_nm, &ex, stream)?;
                }
                _ => break,
            }
        }

        // Run any non-generalizing `check` blocks attached to `pc`
        if let Some(chks) = ctx.proof.checks.get(&pc) {
            for chk in chks {
                let mut chk_st = st.clone();
                let mut cenv = ctx.env.clone();
                for (nm, o) in &chk.frame_vars {
                    let (v, _) = chk_st
                        .stack_mem
                        .get(o)
                        .ok_or_else(|| format!("at check {pc} stack slot {o} is not initialized"))?;
                    cenv.insert(nm.clone(), SpecVal::Row(v.clone()));
                }
                for (nm, rn) in &chk.names {
                    let r = chk_st
                        .regs
                        .get(rn)
                        .ok_or_else(|| format!("at check {pc} register {rn} is out of range"))?;
                    cenv.insert(nm.clone(), SpecVal::Row(r.clone()));
                }
                for fct in &chk.facts {
                    check_fact(ctx, fct, &cenv, &mut chk_st, stream)?;
                }
            }
        }

        let ins_toks = parse_row(row_text)?;
        let Some((row, bind)) = ctx.table.find(&ins_toks) else {
            return Err(format!("no table row matches `{row_text}`"));
        };
        check_instr_need(ctx, &st, need_opt.as_deref())?;

        let mut next_pc = nxt;
        for stmt in &row.effect {
            match stmt {
                EffStmt::Nothing => {}
                EffStmt::Touch(args) => {
                    for arg in args {
                        let (_, ma) = eval_table_expr(ctx, arg, &bind, &mut st, stream)?;
                        if ma {
                            return Err("prefetch address depends on values kept out of the trace".to_string());
                        }
                    }
                }
                EffStmt::Set(lhs, rhs) => {
                    // Conditional select (`cmov*` / `csel`)
                    if row.effect.len() == 1 {
                        if let (EffExpr::Name(lhs_nm), EffExpr::Call(rf, rargs)) = (lhs, rhs) {
                            if rf == "select" && rargs.len() == 3 {
                                if let (
                                    EffExpr::Name(cond_nm),
                                    EffExpr::Name(ra_tok),
                                    EffExpr::Name(rb_tok),
                                ) = (&rargs[0], &rargs[1], &rargs[2])
                                {
                                    if !ctx.fn_decl.trace_exprs.is_empty() {
                                        return Err("conditional select cannot be used with computed `trace depends on` values".to_string());
                                    }
                                    let (cond_flag, want) = match cond_nm.as_str() {
                                        "zf" => ("zf", true),
                                        "nzf" => ("zf", false),
                                        "cf" => ("cf", true),
                                        "ncf" => ("cf", false),
                                        "hi" => ("hi", true),
                                        "nhi" => ("hi", false),
                                        _ => return Err(format!("unknown select condition `{cond_nm}`")),
                                    };
                                    let dst = reg_name_from_bind(&bind, lhs_nm);
                                    let ra = reg_name_from_bind(&bind, ra_tok);
                                    let rb = reg_name_from_bind(&bind, rb_tok);
                                    let (mk_flag, frel) = if cond_flag == "hi" {
                                        let mk = st.flag_mark_zf || st.flag_mark_cf;
                                        match (&st.flags_zf, &st.flags_cf) {
                                            (Some(FlagRel::Eq(za, zb)), Some(FlagRel::Lt(ca, cb)))
                                                if za == ca && zb == cb =>
                                            {
                                                (mk, FlagRel::Lt(zb.clone(), za.clone()))
                                            }
                                            _ => return Err("select on `hi`/`nhi` without matching cmp flags".to_string()),
                                        }
                                    } else {
                                        let mk = st.flag_mark(cond_flag);
                                        let f = st
                                            .flag_rel(cond_flag)
                                            .cloned()
                                            .ok_or_else(|| format!("select on unset flag `{cond_flag}`"))?;
                                        (mk, f)
                                    };
                                    let mk_out = mk_flag || st.marks[&ra] || st.marks[&rb];
                                    let mut live_sel: Vec<(Row, Vec<Row>, Option<Row>)> = Vec::new();
                                    let mut assume_sel = |f_is_true: bool, w_facts: Vec<Row>, stream: &mut ProofStream<'_>| -> Result<(), String> {
                                        let chosen_val = if f_is_true == want { st.regs[&ra].clone() } else { st.regs[&rb].clone() };
                                        if w_facts.iter().any(|r| r.v.is_empty() && r.c.is_negative()) {
                                            return Ok(());
                                        }
                                        if w_facts.iter().all(|r| r.v.is_empty()) {
                                            live_sel.push((chosen_val, Vec::new(), None));
                                            return Ok(());
                                        }
                                        let (tag_w, _) = stream.pop_tag(None)?;
                                        let tag_w = tag_w.to_string();
                                        if tag_w == "live" {
                                            live_sel.push((chosen_val, w_facts, None));
                                            Ok(())
                                        } else if tag_w == "dead" {
                                            refute_dead(&st.facts, &w_facts, stream)
                                        } else {
                                            Err(format!("expected `live`/`dead`, got `{tag_w}`"))
                                        }
                                    };
                                    match frel {
                                        FlagRel::Eq(a_row, b_row) => {
                                            let diff_ab = r_sub(&a_row, &b_row);
                                            let diff_ba = r_sub(&b_row, &a_row);
                                            if !st.neq.contains(&diff_ab) && !st.neq.contains(&diff_ba) {
                                                assume_sel(true, vec![diff_ab.clone(), diff_ba.clone()], stream)?;
                                            }
                                            if diff_ab.v.is_empty() {
                                                if !diff_ab.c.is_zero() {
                                                    let chosen = if !want { st.regs[&ra].clone() } else { st.regs[&rb].clone() };
                                                    live_sel.push((chosen, Vec::new(), None));
                                                }
                                            } else if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "neq") {
                                                stream.pos += 1;
                                                let chosen = if !want { st.regs[&ra].clone() } else { st.regs[&rb].clone() };
                                                live_sel.push((chosen, Vec::new(), Some(diff_ab)));
                                            } else {
                                                assume_sel(false, vec![r_sub(&diff_ab, &r_const_i64(1))], stream)?;
                                                assume_sel(false, vec![r_sub(&diff_ba, &r_const_i64(1))], stream)?;
                                            }
                                        }
                                        FlagRel::Lt(a_row, b_row) => {
                                            assume_sel(true, vec![r_sub(&r_sub(&b_row, &a_row), &r_const_i64(1))], stream)?;
                                            assume_sel(false, vec![r_sub(&a_row, &b_row)], stream)?;
                                        }
                                    }
                                    let Some((last_val, last_wf, last_nq)) = live_sel.pop() else {
                                        return Ok(());
                                    };
                                    for (val, wf, nq) in live_sel {
                                        let mut st_w = st.clone();
                                        st_w.facts.extend_rows(wf);
                                        if let Some(d) = nq {
                                            st_w.neq.push(d);
                                        }
                                        st_w.regs.insert(dst.clone(), val);
                                        st_w.marks.insert(dst.clone(), mk_out);
                                        settle_stack_at(ctx, &mut st_w, stream)?;
                                        onward(ctx, base_st, seen, jstack, jdone, st_w, nxt, stream, fuel)?;
                                    }
                                    st.facts.extend_rows(last_wf);
                                    if let Some(d) = last_nq {
                                        st.neq.push(d);
                                    }
                                    st.regs.insert(dst.clone(), last_val);
                                    st.marks.insert(dst.clone(), mk_out);
                                    settle_stack_at(ctx, &mut st, stream)?;
                                    if ctx.proof.places.contains_key(&nxt) {
                                        return onward(ctx, base_st, seen, jstack, jdone, st, nxt, stream, fuel);
                                    }
                                    pc = nxt;
                                    continue 'step;
                                }
                            }
                        }
                    }

                    // Vector / 512-bit / mask / above128 assignments
                    if let EffExpr::Name(lhs_nm) = lhs {
                        if lhs_nm == "above128" {
                            if !matches!(rhs, EffExpr::Name(rn) if rn == "unknown") {
                                return Err("`above128` assignment not handled".to_string());
                            }
                            for (&r, v) in st.vec.iter_mut() {
                                if r < 16 && v.len() > 4 {
                                    v.truncate(4);
                                }
                            }
                            st.vec_intact.retain(|&r| r >= 16);
                            continue;
                        }
                        if is_vec_placeholder(lhs_nm) {
                            let vr = vec_of(&bind, lhs_nm).ok_or("vector register assignment out of range")?;
                            let lanes = eval_vec128(ctx, rhs, &bind, &mut st, stream)?;
                            if lanes.len() != 4 {
                                return Err("128-bit vector assignment did not yield 4 words".to_string());
                            }
                            st.vec.insert(vr, lanes);
                            st.vec_intact.remove(&vr);
                            continue;
                        }
                        if wide_to_vec(lhs_nm).is_some() || is_mask_placeholder(lhs_nm) {
                            let vr = vec_of_512(&bind, lhs_nm).ok_or("512-bit/mask register assignment out of range")?;
                            let lanes = eval_vec512(ctx, rhs, &bind, &mut st, stream)?;
                            if lanes.len() != 16 {
                                return Err("512-bit vector assignment did not yield 16 lanes".to_string());
                            }
                            st.vec.insert(vr, lanes);
                            st.vec_intact.remove(&vr);
                            continue;
                        }
                    }
                    if let EffExpr::Call(lf, largs) = lhs {
                        match lf.as_str() {
                            "mem128" => {
                                let lanes = sym_vec4(&bind, &st, rhs).ok_or("128-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                sym_store_words(ctx, &mut st, &addr, &lanes, 4)?;
                                continue;
                            }
                            "mem128a" => {
                                let lanes = sym_vec4(&bind, &st, rhs).ok_or("aligned 128-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                if !is_aligned(ctx, &addr, &Int::from(16)) {
                                    return Err("the aligned 16-byte store's address is not known to be 16-byte aligned".to_string());
                                }
                                sym_store_words(ctx, &mut st, &addr, &lanes, 4)?;
                                continue;
                            }
                            "mem512" => {
                                let lanes = sym_vec16(&bind, &st, rhs).ok_or("512-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                sym_store_words(ctx, &mut st, &addr, &lanes, 16)?;
                                continue;
                            }
                            "mem512a" => {
                                let lanes = sym_vec16(&bind, &st, rhs).ok_or("aligned 512-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                if aligned64(&addr) {
                                    sym_spill_store(ctx, &bind, &mut st, largs, lanes, stream)?;
                                } else if is_aligned(ctx, &addr, &Int::from(64)) {
                                    sym_store_words(ctx, &mut st, &addr, &lanes, 16)?;
                                } else {
                                    return Err("the aligned 64-byte store's address is not known to be 64-byte aligned".to_string());
                                }
                                continue;
                            }
                            _ => {}
                        }
                    }

                    // Scalar / flag / scalar-memory assignments
                    let mut low_is_clean = false;
                    if let EffExpr::Call(rf, rargs) = rhs {
                        if rf == "setlow8" && rargs.len() == 2 {
                            let (_, mb_low) = eval_table_expr(ctx, &rargs[1], &bind, &mut st, stream)?;
                            low_is_clean = !mb_low;
                        }
                    }
                    let (val_tv, mk) = eval_table_expr(ctx, rhs, &bind, &mut st, stream)?;
                    match lhs {
                        EffExpr::Name(lhs_nm) => {
                            let rname = reg_name_from_bind(&bind, lhs_nm);
                            if rname == "zf" {
                                st.flags_zf = match val_tv {
                                    TableVal::Flag(f) => Some(f),
                                    TableVal::Unknown => None,
                                    _ => return Err("non-flag value assigned to zf".to_string()),
                                };
                                st.flag_mark_zf = mk;
                            } else if rname == "cf" {
                                st.flags_cf = match val_tv {
                                    TableVal::Flag(f) => Some(f),
                                    TableVal::Unknown => None,
                                    _ => return Err("non-flag value assigned to cf".to_string()),
                                };
                                st.flag_mark_cf = mk;
                            } else {
                                let val = val_tv.into_row("register set")?;
                                st.regs.insert(rname.clone(), val);
                                st.marks.insert(rname.clone(), mk);
                                if low_is_clean {
                                    st.low_clean.insert(rname);
                                } else {
                                    st.low_clean.remove(&rname);
                                }
                            }
                        }
                        EffExpr::Call(lf, largs) if lf == "mem32" => {
                            let val = val_tv.into_row("mem32 store")?;
                            let (vb, mb) = eval_table_expr(ctx, &largs[0], &bind, &mut st, stream)?;
                            let (vd, md) = eval_table_expr(ctx, &largs[1], &bind, &mut st, stream)?;
                            if mb || md {
                                return Err("mem32 store address depends on values kept out of the trace".to_string());
                            }
                            let addr = r_add(&r_signed(&vb.into_row("mem32")?), &r_signed(&vd.into_row("mem32")?));
                            sym_store4(ctx, &mut st, &addr, &val, stream)?;
                        }
                        EffExpr::Call(lf, largs) if lf == "mem64" => {
                            let val = val_tv.into_row("mem64 store")?;
                            let (vb, mb) = eval_table_expr(ctx, &largs[0], &bind, &mut st, stream)?;
                            let (vd, md) = eval_table_expr(ctx, &largs[1], &bind, &mut st, stream)?;
                            if mb || md {
                                return Err("mem64 store address depends on values kept out of the trace".to_string());
                            }
                            let mut addr = r_add(&r_signed(&vb.into_row("mem64")?), &r_signed(&vd.into_row("mem64")?));
                            if largs.len() == 3 {
                                let EffExpr::Number(n) = largs[2] else {
                                    return Err("mem64 3-arg store expects constant offset".to_string());
                                };
                                addr = r_add(&addr, &r_const_u64(n));
                            }
                            let off_row = r_sub(&addr, &ctx.entry_regs[ctx.sp_reg]);
                            if off_row.v.is_empty() {
                                let o = off_row.c.to_i64().ok_or("mem64 stack offset out of i64")?;
                                st.spill.clear();
                                st.stack_mem.insert(o, (val, mk));
                                st.frame_w.retain(|&c, _| c + 4 <= o || o + 8 <= c);
                                st.min_sp = st.min_sp.min(o);
                            } else if let Some((w, off, cnt)) = find_in_runs(&addr, &ctx.outs_list) {
                                sym_store8_out(ctx, &mut st, w, cnt, &off, &val, stream)?;
                            } else {
                                return Err("mem64 store address does not fall in stack frame or output buffer".to_string());
                            }
                        }
                        EffExpr::Call(lf, largs) if lf == "mem8" => {
                            let val = val_tv.into_row("mem8 store")?;
                            let (vb, mb) = eval_table_expr(ctx, &largs[0], &bind, &mut st, stream)?;
                            let (vd, md) = eval_table_expr(ctx, &largs[1], &bind, &mut st, stream)?;
                            if mb || md {
                                return Err("mem8 store address depends on values kept out of the trace".to_string());
                            }
                            let addr = r_add(&vb.into_row("mem8")?, &vd.into_row("mem8")?);
                            let mut matched_out: Option<(String, Row)> = None;
                            for (onm, obase) in &ctx.out_base {
                                if counted_from(obase, &addr) {
                                    matched_out = Some((onm.clone(), r_sub(&addr, obase)));
                                    break;
                                }
                            }
                            let Some((onm, off)) = matched_out else {
                                if addr == st.regs[ctx.sp_reg] {
                                    let fo = r_sub(&addr, &ctx.entry_regs[ctx.sp_reg]);
                                    for g in frame_span_goals(ctx, &st, &addr, 1) {
                                        entail(&st.facts, &g, stream)?;
                                    }
                                    let mut sm_keys: Vec<i64> = st.stack_mem.keys().copied().collect();
                                    sm_keys.sort_unstable();
                                    for so in sm_keys {
                                        entail(&st.facts, &r_sub(&r_const_i64(so - 1), &fo), stream)?;
                                    }
                                    st.spill.clear();
                                    st.frame_w.clear();
                                    st.range = None;
                                    continue;
                                }
                                return Err("mem8 store address does not fall in any output buffer".to_string());
                            };
                            entail(&st.facts, &off, stream)?;
                            entail(&st.facts, &r_sub(&r_const_u64((ctx.out_len[&onm] - 1) as u64), &off), stream)?;
                            entail(&st.facts, &val, stream)?;
                            entail(&st.facts, &r_sub(&r_const_u64(255), &val), stream)?;
                            let mut kept_w = Vec::with_capacity(st.wrote.len() + 1);
                            kept_w.push((onm.clone(), off.clone(), val));
                            for (w_nm, o_prev, v_prev) in st.wrote.drain(..) {
                                if w_nm != onm {
                                    kept_w.push((w_nm, o_prev, v_prev));
                                } else {
                                    let d = r_sub(&o_prev, &off);
                                    if !d.v.is_empty() {
                                        return Err("mem8 store at offset not known apart from an earlier write".to_string());
                                    }
                                    if !d.c.is_zero() {
                                        kept_w.push((w_nm, o_prev, v_prev));
                                    }
                                }
                            }
                            if let Some(ref rg) = st.range {
                                if rg.run_name == onm {
                                    let g = if rg.from_start {
                                        r_sub(&off, &rg.lo_row)
                                    } else {
                                        r_sub(&r_sub(&rg.lo_row, &off), &r_const_i64(1))
                                    };
                                    entail(&st.facts, &g, stream)?;
                                }
                            }
                            st.wrote = kept_w;
                        }
                        _ => return Err(format!("unsupported lhs {lhs:?} in verify2-rs")),
                    }
                }
                EffStmt::Jump(tgt_expr, cond) => {
                    let tval_str = match tgt_expr {
                        EffExpr::Name(nm) => match bind.get(nm) {
                            Some(BindVal::Num(s)) => s.clone(),
                            Some(BindVal::Reg(s)) => s.clone(),
                            _ => nm.clone(),
                        },
                        EffExpr::Number(n) => n.to_string(),
                        _ => return Err(format!("invalid jump target {tgt_expr:?}")),
                    };
                    // Tail call (`jmp callee` / `b callee`)
                    let tail_callee: Option<&FnDecl> = if cond.is_none() {
                        if tval_str == ctx.fn_decl.name && ctx.fn_decl.decreases.is_some() {
                            Some(ctx.fn_decl)
                        } else {
                            ctx.proven.get(&tval_str)
                        }
                    } else {
                        None
                    };
                    if let Some(c) = tail_callee {
                        if (c.machine == "arm64") != ctx.is_arm {
                            return Err(format!("tail callee `{tval_str}` targets a different machine"));
                        }
                        let c_arg_regs = callee_arg_regs(ctx.is_arm, c);
                        let c_keeps = callee_keeps_set(ctx.is_arm, c);
                        let c_ret_reg = callee_ret_reg(ctx.is_arm, c);
                        if c_ret_reg != ctx.ret_reg {
                            return Err(format!(
                                "tail callee `{tval_str}` returns in `{c_ret_reg}`, expected `{}`",
                                ctx.ret_reg
                            ));
                        }
                        entail_eq(&st.facts, &st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg], stream)?;
                        if st.marks[ctx.sp_reg] {
                            return Err("at tail call stack pointer may depend on values kept out of the trace".to_string());
                        }
                        if ctx.is_arm {
                            entail_eq(&st.facts, &st.regs["x30"], &ctx.entry_regs["x30"], stream)?;
                            if st.marks["x30"] {
                                return Err("at tail call link register x30 may depend on values kept out of the trace".to_string());
                            }
                        }
                        for r in &ctx.callee_saved {
                            if !c_keeps.contains(r) {
                                return Err(format!("tail callee `{tval_str}` does not preserve `{r}`"));
                            }
                            entail_eq(&st.facts, &st.regs[r], &ctx.entry_regs[r], stream)?;
                        }
                        let c_kv_set: HashSet<usize> = if let Some(ref kv) = c.keeps_vec {
                            kv.iter().filter_map(|v| vec_reg_index(v)).collect()
                        } else if ctx.is_arm {
                            (8..16).collect()
                        } else {
                            HashSet::new()
                        };
                        for &vr in &ctx.callee_saved_vec {
                            if !st.vec_intact.contains(&vr) || !c_kv_set.contains(&vr) {
                                return Err(format!("at tail call callee-saved vector register v{vr} not preserved"));
                            }
                        }
                        if !ctx.fn_decl.ensuresw.is_empty() || !c.ensuresw.is_empty() || !c.ensures.is_empty() {
                            if tval_str == ctx.fn_decl.name {
                                return Err("word/byte tail self-recursion not handled".to_string());
                            }
                            do_sym_call(ctx, c, &tval_str, &mut st, 0, 0, true, stream)?;
                            for (run_nm, part, val_e) in &ctx.fn_decl.ensuresw {
                                check_ensuresw(ctx, &mut st, run_nm, *part, val_e, stream)?;
                            }
                            return Ok(());
                        }
                        let c_rmap_t: HashMap<String, String> = c
                            .args
                            .iter()
                            .enumerate()
                            .map(|(i, a)| (a.name.clone(), c_arg_regs[i].clone()))
                            .collect();
                        needs_of(ctx, c, &c_rmap_t, &st)?;
                        sym_know(&mut st, stream, 200)?;
                        let mut cenv: HashMap<String, SpecVal> = HashMap::new();
                        let mut cenv_num: HashMap<String, Row> = HashMap::new();
                        for (idx, a) in c.args.iter().enumerate() {
                            let areg = &c_arg_regs[idx];
                            cenv_num.insert(a.name.clone(), st.regs[areg].clone());
                            if let ArgKind::Bytes(alen) = &a.kind {
                                if st.marks[areg] {
                                    return Err(format!(
                                        "tail callee `{tval_str}` pointer arg `{}` may depend on values kept out of trace",
                                        a.name
                                    ));
                                }
                                let Some(lrn) = c_rmap_t.get(alen) else { continue };
                                let Some(match_b) = find_run_slice(ctx, &st, areg, lrn) else {
                                    return Err(format!(
                                        "tail callee `{tval_str}` bytes arg `{}` does not match a caller buffer",
                                        a.name
                                    ));
                                };
                                let bnm = match &match_b {
                                    SpecVal::Buf(b) | SpecVal::Slice(b, _, _) => b.as_str(),
                                    _ => unreachable!(),
                                };
                                if !c.hidden.contains(&a.name) && (st.marks[lrn] || !ctx.buf_clean[bnm]) {
                                    return Err(format!(
                                        "tail callee `{tval_str}` exposes buffer `{bnm}` kept out of caller trace"
                                    ));
                                }
                                cenv.insert(a.name.clone(), match_b);
                            } else {
                                cenv.insert(a.name.clone(), SpecVal::Row(st.regs[areg].clone()));
                                if !c.hidden.contains(&a.name) && st.marks[areg] {
                                    return Err(format!(
                                        "tail callee `{tval_str}` trace arg `{}` may depend on values kept out of trace",
                                        a.name
                                    ));
                                }
                            }
                        }
                        check_call_stack(ctx, c, 0, 0, &cenv_num, &st.facts, stream)?;
                        for (anm, bnd) in &c.atleast {
                            if let Some(v) = cenv_num.get(anm) {
                                entail(&st.facts, &r_sub(v, &r_const(bnd.clone())), stream)?;
                            }
                        }
                        for (k, terms) in &c.linpre {
                            let row = linpre_row_num(k, terms, &cenv_num)?;
                            entail(&st.facts, &row, stream)?;
                        }
                        check_call_align_ld(ctx, c, &c_arg_regs, &st)?;
                        if tval_str == ctx.fn_decl.name {
                            let dnm = ctx.fn_decl.decreases.as_ref().unwrap();
                            let Some(SpecVal::Row(orig_d)) = ctx.env.get(dnm) else {
                                return Err("decreases arg not scalar".to_string());
                            };
                            entail(&st.facts, &r_sub(&r_sub(orig_d, &cenv_num[dnm]), &r_const_i64(1)), stream)?;
                        }
                        for (anm, bnd) in &c.below {
                            if let Some(SpecVal::Row(v)) = cenv.get(anm) {
                                entail(&st.facts, &r_sub(&r_const(bnd - Int::one()), v), stream)?;
                            }
                        }
                        for req in &c.requires {
                            check_fact(ctx, req, &cenv, &mut st, stream)?;
                        }
                        if ctx.fn_decl.returns.is_some() || ctx.fn_decl.ret_below.is_some() {
                            let old_nv = st.nvars;
                            st.nvars += ctx.reg_names.len();
                            let ret_idx = ctx.reg_to_idx[&c_ret_reg];
                            let rv = r_var(old_nv + ret_idx);
                            for (r_idx, &r) in ctx.reg_names.iter().enumerate() {
                                if r != ctx.sp_reg && !c_keeps.contains(r) {
                                    let rv_i = r_var(old_nv + r_idx);
                                    st.facts.push(rv_i.clone());
                                    st.facts.push(r_sub(&r_const_u64(M64_U64), &rv_i));
                                }
                            }
                            if c_ret_reg == ctx.sp_reg || c_keeps.contains(&c_ret_reg) {
                                st.facts.push(rv.clone());
                                st.facts.push(r_sub(&r_const_u64(M64_U64), &rv));
                            }
                            if let Some(ref rb) = c.ret_below {
                                st.facts.push(r_sub(&r_const(rb - Int::one()), &rv));
                            }
                            if let Some(ref c_ret_e) = c.returns {
                                let got_val = eval_sexpr(ctx, c_ret_e, &cenv, &mut st, Some(stream))?;
                                match got_val {
                                    SpecVal::Row(gr) => {
                                        st.facts.push(r_sub(&rv, &gr));
                                        st.facts.push(r_sub(&gr, &rv));
                                    }
                                    other => st.eqs.insert(0, (other, SpecVal::Row(rv.clone()))),
                                }
                            } else if ctx.fn_decl.returns.is_some() {
                                return Err(format!("tail callee `{tval_str}` has no returns clause"));
                            }
                            if let Some(ref rb) = ctx.fn_decl.ret_below {
                                entail(&st.facts, &r_sub(&r_const(rb - Int::one()), &rv), stream)?;
                            }
                            if let Some(ref f_ret_e) = ctx.fn_decl.returns {
                                let want = eval_sexpr(ctx, f_ret_e, &ctx.env, &mut st, Some(stream))?;
                                expand_eq(ctx, &want, &SpecVal::Row(rv), &mut st, stream)?;
                            }
                        }
                        return Ok(());
                    }

                    // Internal jump
                    let target: u64 = parse_int(&tval_str)?
                        .to_u64()
                        .ok_or_else(|| format!("bad jump target `{tval_str}`"))?;
                    let Some((ref cond_flag, want)) = *cond else {
                        next_pc = target;
                        break;
                    };
                    let frel = if cond_flag == "hi" {
                        if st.flag_mark_zf || st.flag_mark_cf {
                            return Err("jump on a flag that may depend on values kept out of the trace".to_string());
                        }
                        match (&st.flags_zf, &st.flags_cf) {
                            (Some(FlagRel::Eq(za, zb)), Some(FlagRel::Lt(ca, cb)))
                                if za == ca && zb == cb =>
                            {
                                FlagRel::Lt(zb.clone(), za.clone())
                            }
                            _ => return Err("jump on `hi` without matching cmp flags".to_string()),
                        }
                    } else {
                        if st.flag_mark(cond_flag) {
                            return Err("jump on a flag that may depend on values kept out of the trace".to_string());
                        }
                        st.flag_rel(cond_flag)
                            .cloned()
                            .ok_or_else(|| format!("jump on unset flag `{cond_flag}`"))?
                    };
                    let mut live_ways: Vec<(u64, Vec<Row>, Option<Row>)> = Vec::new();
                    let mut assume_way = |f_is_true: bool, w_facts: Vec<Row>, stream: &mut ProofStream<'_>| -> Result<(), String> {
                        let dest = if f_is_true == want { target } else { nxt };
                        if w_facts.iter().any(|r| r.v.is_empty() && r.c.is_negative()) {
                            return Ok(());
                        }
                        if w_facts.iter().all(|r| r.v.is_empty()) {
                            live_ways.push((dest, Vec::new(), None));
                            return Ok(());
                        }
                        let (tag_w, _) = stream.pop_tag(None)?;
                        let tag_w = tag_w.to_string();
                        if tag_w == "live" {
                            live_ways.push((dest, w_facts, None));
                            Ok(())
                        } else if tag_w == "dead" {
                            refute_dead(&st.facts, &w_facts, stream)
                        } else {
                            Err(format!("expected `live`/`dead`, got `{tag_w}`"))
                        }
                    };
                    match frel {
                        FlagRel::Eq(a, b) => {
                            let diff_ab = r_sub(&a, &b);
                            let diff_ba = r_sub(&b, &a);
                            if !st.neq.contains(&diff_ab) && !st.neq.contains(&diff_ba) {
                                assume_way(true, vec![diff_ab.clone(), diff_ba.clone()], stream)?;
                            }
                            if diff_ab.v.is_empty() {
                                if !diff_ab.c.is_zero() {
                                    let dest = if !want { target } else { nxt };
                                    live_ways.push((dest, Vec::new(), None));
                                }
                            } else if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "neq") {
                                stream.pos += 1;
                                let dest = if !want { target } else { nxt };
                                live_ways.push((dest, Vec::new(), Some(diff_ab)));
                            } else {
                                assume_way(false, vec![r_sub(&diff_ab, &r_const_i64(1))], stream)?;
                                assume_way(false, vec![r_sub(&diff_ba, &r_const_i64(1))], stream)?;
                            }
                        }
                        FlagRel::Lt(a, b) => {
                            assume_way(true, vec![r_sub(&r_sub(&b, &a), &r_const_i64(1))], stream)?;
                            assume_way(false, vec![r_sub(&a, &b)], stream)?;
                        }
                    }
                    let Some((last_dest, last_wf, last_nq)) = live_ways.pop() else {
                        return Ok(());
                    };
                    for (dest, wf, nq) in live_ways {
                        let mut st_w = st.clone();
                        st_w.facts.extend_rows(wf);
                        if let Some(d) = nq {
                            st_w.neq.push(d);
                        }
                        settle_stack_at(ctx, &mut st_w, stream)?;
                        onward(ctx, base_st, seen, jstack, jdone, st_w, dest, stream, fuel)?;
                    }
                    st.facts.extend_rows(last_wf);
                    if let Some(d) = last_nq {
                        st.neq.push(d);
                    }
                    settle_stack_at(ctx, &mut st, stream)?;
                    if ctx.proof.places.contains_key(&last_dest) {
                        return onward(ctx, base_st, seen, jstack, jdone, st, last_dest, stream, fuel);
                    }
                    pc = last_dest;
                    continue 'step;
                }
                EffStmt::Call(tgt_expr, _link) => {
                    let callee_nm = match tgt_expr {
                        EffExpr::Name(nm) => match bind.get(nm) {
                            Some(BindVal::Num(s)) | Some(BindVal::Reg(s)) => s.clone(),
                            _ => nm.clone(),
                        },
                        EffExpr::Number(n) => n.to_string(),
                        _ => return Err(format!("invalid call target {tgt_expr:?}")),
                    };
                    let c = if callee_nm == ctx.fn_decl.name && ctx.fn_decl.decreases.is_some() {
                        ctx.fn_decl
                    } else if let Some(pc_decl) = ctx.proven.get(&callee_nm) {
                        pc_decl
                    } else {
                        return Err(format!("callee `{callee_nm}` has not been verified"));
                    };
                    if (c.machine == "arm64") != ctx.is_arm {
                        return Err(format!("callee `{callee_nm}` targets a different machine"));
                    }
                    let sp_off = r_sub(&st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]);
                    if !sp_off.v.is_empty() {
                        return Err("non-constant stack pointer at call".to_string());
                    }
                    let sp_c = sp_off.c.to_i64().ok_or("stack pointer offset out of i64")?;
                    if ctx.is_arm && (sp_c.rem_euclid(16) != 0) {
                        return Err("stack pointer is not 16-byte aligned at AArch64 call".to_string());
                    }
                    do_sym_call(
                        ctx,
                        c,
                        &callee_nm,
                        &mut st,
                        sp_c,
                        if ctx.is_arm { 0 } else { 8 },
                        false,
                        stream,
                    )?;
                }
                EffStmt::Return(link_opt) => {
                    if ctx.is_arm {
                        if link_opt.as_deref() != Some("x30") {
                            return Err("a return on AArch64 must return via x30".to_string());
                        }
                    } else if link_opt.is_some() {
                        return Err("a return by register on x86-64 is not handled".to_string());
                    }
                    check_return_invariants(ctx, &st, stream)?;
                    check_return_split(ctx, &mut st, stream, 8)?;
                    return Ok(());
                }
            }
        }

        settle_stack_at(ctx, &mut st, stream)?;

        // If `next_pc` is a place/join, dispatch through `onward`; otherwise continue the loop flat!
        if ctx.proof.places.contains_key(&next_pc) {
            return onward(ctx, base_st, seen, jstack, jdone, st, next_pc, stream, fuel);
        }
        pc = next_pc;
    }
}

fn verify_fn_pass(
    table: &Table,
    defs: &HashMap<String, DefDecl>,
    pieces: &[(u64, Vec<u8>)],
    proven: &HashMap<String, FnDecl>,
    fn_decl: &FnDecl,
    proof: &ProofSection,
    hidden_override: Option<HashSet<String>>,
    result_pass: bool,
) -> Result<(), String> {
    let is_arm = fn_decl.machine == "arm64";
    let reg_names = if is_arm { ARM_REGS } else { X86_REGS };
    // What `Reader.lean` refuses as it reads the lines of this function's proof (`regOn`): a register
    // that the function's machine has none of (`x9` on x86-64, though AArch64 has one of that number).
    let mut said: Vec<(u64, &String)> = Vec::new();
    for (pc, pl) in &proof.places {
        said.extend(pl.names.iter().map(|(_, r)| (*pc, r)));
        said.extend(pl.keep.iter().chain(&pl.marked).chain(&pl.marked_result).map(|r| (*pc, r)));
    }
    for (pc, checks) in &proof.checks {
        said.extend(checks.iter().flat_map(|c| c.names.iter().map(|(_, r)| (*pc, r))));
    }
    said.extend(proof.items.iter().filter_map(|it| match it {
        ProofItem::Clear(pc, r, _) => Some((*pc, r)),
        _ => None,
    }));
    said.sort();
    if let Some((_, r)) = said.iter().find(|(_, r)| !reg_names.contains(&r.as_str())) {
        return Err(format!("no register {r} on {}", if is_arm { "arm64" } else { "x86-64" }));
    }
    let arg_regs = callee_arg_regs(is_arm, fn_decl);
    let callee_saved = callee_keeps_set(is_arm, fn_decl);
    let sp_reg = if is_arm { "sp" } else { "rsp" };
    let ret_reg = callee_ret_reg(is_arm, fn_decl);
    let hidden = hidden_override.unwrap_or_else(|| fn_decl.hidden.clone());

    if arg_regs.len() < fn_decl.args.len() {
        return Err(format!("function `{}` has more args than argregs", fn_decl.name));
    }

    let reg_to_idx: HashMap<String, usize> = reg_names
        .iter()
        .enumerate()
        .map(|(i, &r)| (r.to_string(), i))
        .collect();

    let mut init_nvars = 0usize;
    let mut facts = FactList::new();
    let mut init_fresh = |lo: u64, hi: u64, facts: &mut FactList| -> Row {
        let idx = init_nvars;
        init_nvars += 1;
        let v = r_var(idx);
        facts.push(r_sub(&v, &r_const_u64(lo)));
        facts.push(r_sub(&r_const_u64(hi), &v));
        v
    };

    let mut regs: HashMap<String, Row> = HashMap::new();
    let mut entry_regs: HashMap<String, Row> = HashMap::new();
    for &r in reg_names {
        let v = init_fresh(0, M64_U64, &mut facts);
        regs.insert(r.to_string(), v.clone());
        entry_regs.insert(r.to_string(), v);
    }
    facts.push(r_sub(&regs[sp_reg], &r_const_i64(fn_decl.stack)));
    if !is_arm {
        facts.push(r_sub(&r_const_u64(M64_U64 - 8), &regs[sp_reg]));
    }

    // Reserve one slot after registers (dataVar, matching Core.lean Sym.init)
    let data_var_row = init_fresh(0, M64_U64, &mut facts);
    let data_bytes: &[u8] = match fn_decl.piece {
        Some(k) => pieces
            .get(k)
            .map(|(_, bs)| bs.as_slice())
            .ok_or_else(|| format!("missing data piece {k}"))?,
        None => &[],
    };
    if !data_bytes.is_empty() {
        facts.push(r_sub(&r_const_u64(M64_U64 - data_bytes.len() as u64), &data_var_row));
    }

    let mut marks: HashMap<String, bool> = reg_names.iter().map(|&r| (r.to_string(), true)).collect();
    marks.insert(sp_reg.to_string(), false);
    if is_arm {
        marks.insert("x30".to_string(), false);
    }

    let arg_reg_idx_by_name: HashMap<String, usize> = fn_decl
        .args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let r = &arg_regs[i];
            let idx = *reg_to_idx
                .get(r)
                .ok_or_else(|| format!("unknown arg register `{r}`"))?;
            Ok((a.name.clone(), idx))
        })
        .collect::<Result<_, String>>()?;

    let mut env: HashMap<String, SpecVal> = HashMap::new();
    let mut buf_base: HashMap<String, Row> = HashMap::new();
    let mut buf_len: HashMap<String, Row> = HashMap::new();
    let mut buf_clean: HashMap<String, bool> = HashMap::new();
    let mut out_base: HashMap<String, Row> = HashMap::new();
    let mut out_len: HashMap<String, usize> = HashMap::new();
    let mut outs_list: Vec<(String, usize, usize)> = Vec::new();
    let mut fixeds_list: Vec<(String, usize, usize)> = Vec::new();
    let mut inouts_list: Vec<(String, usize, usize)> = Vec::new();
    let mut regions_list: Vec<(usize, usize)> = Vec::new();
    let mut val_arrays_list: Vec<(String, usize, usize, usize, usize)> = Vec::new();

    for (idx, a) in fn_decl.args.iter().enumerate() {
        let areg = &arg_regs[idx];
        let ridx = reg_to_idx[areg];
        match &a.kind {
            ArgKind::Bytes(alen) => {
                env.insert(a.name.clone(), SpecVal::Buf(a.name.clone()));
                buf_base.insert(a.name.clone(), regs[areg].clone());
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
                if let Some(&lidx) = arg_reg_idx_by_name.get(alen) {
                    regions_list.push((ridx, lidx));
                }
            }
            ArgKind::Out(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad out len: {e}"))?;
                env.insert(a.name.clone(), SpecVal::Out(a.name.clone()));
                out_base.insert(a.name.clone(), regs[areg].clone());
                out_len.insert(a.name.clone(), cnt);
                outs_list.push((a.name.clone(), ridx, cnt));
                buf_clean.insert(a.name.clone(), true);
            }
            ArgKind::Inout(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                env.insert(a.name.clone(), SpecVal::Row(regs[areg].clone()));
                out_base.insert(a.name.clone(), regs[areg].clone());
                out_len.insert(a.name.clone(), cnt);
                outs_list.push((a.name.clone(), ridx, cnt));
                inouts_list.push((a.name.clone(), ridx, cnt));
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
            }
            ArgKind::Fixed(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
                env.insert(a.name.clone(), SpecVal::Row(regs[areg].clone()));
                fixeds_list.push((a.name.clone(), ridx, cnt));
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
            }
            ArgKind::ValArray { len_name, chunk, elem } => {
                env.insert(a.name.clone(), SpecVal::Row(regs[areg].clone()));
                if let Some(&lidx) = arg_reg_idx_by_name.get(len_name) {
                    val_arrays_list.push((a.name.clone(), ridx, lidx, *chunk as usize, *elem as usize));
                }
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
            }
            ArgKind::Number => {
                env.insert(a.name.clone(), SpecVal::Row(regs[areg].clone()));
            }
        }
        if !hidden.contains(&a.name) || !matches!(a.kind, ArgKind::Number) {
            marks.insert(areg.clone(), false);
        }
    }

    let mut word_runs = fixeds_list.clone();
    word_runs.extend_from_slice(&inouts_list);
    for &(r, _) in &regions_list {
        word_runs.push((String::new(), r, 0));
    }
    for (nm, r, _, _, _) in &val_arrays_list {
        word_runs.push((nm.clone(), *r, 0));
    }

    let lanes_map: HashMap<&str, &str> = fn_decl.lanes.iter().map(|(a, b)| (a.as_str(), b.as_str())).collect();
    let mut tables_by_j: HashMap<usize, (String, usize, usize, usize)> = HashMap::new();
    for (j_f, (fnm, fr, fcnt)) in fixeds_list.iter().enumerate() {
        if let Some(&l_nm) = lanes_map.get(fnm.as_str()) {
            if let Some(&l_idx) = arg_reg_idx_by_name.get(l_nm) {
                tables_by_j.insert(j_f, (fnm.clone(), *fr, fcnt / 8, l_idx));
            }
        }
    }

    let callee_saved_vec: Vec<usize> = if let Some(ref kv) = fn_decl.keeps_vec {
        kv.iter().filter_map(|v| vec_reg_index(v)).collect()
    } else if is_arm {
        (8..16).collect()
    } else {
        Vec::new()
    };

    let m64_plus_1 = pow2(64);
    for a in &fn_decl.args {
        match &a.kind {
            ArgKind::Bytes(alen) => {
                let len_row = match env.get(alen) {
                    Some(SpecVal::Row(r)) => r.clone(),
                    _ => r_const(parse_int(alen)?),
                };
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&buf_base[&a.name], &len_row)));
                buf_len.insert(a.name.clone(), len_row);
            }
            ArgKind::Out(cnt_s) => {
                let cnt = parse_int(cnt_s)?;
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&out_base[&a.name], &r_const(cnt))));
            }
            ArgKind::Fixed(cnt_s) | ArgKind::Inout(cnt_s) => {
                let cnt = parse_int(cnt_s)?;
                let Some(SpecVal::Row(base_r)) = env.get(&a.name) else { unreachable!() };
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(base_r, &r_const(cnt))));
            }
            _ => {}
        }
    }

    let arg_names: Vec<&str> = fn_decl.args.iter().map(|a| a.name.as_str()).collect();
    if let Some(ref dnm) = fn_decl.decreases {
        if !arg_names.contains(&dnm.as_str()) || hidden.contains(dnm) {
            return Err("`decreases` argument must be a parameter listed in `trace depends on`".to_string());
        }
    }
    if let Some(ref sl) = fn_decl.stacklin {
        if sl.div <= 0 || !arg_names.contains(&sl.arg.as_str()) || hidden.contains(&sl.arg) {
            return Err("stacklin argument must be a parameter listed in `trace depends on` with positive divisor".to_string());
        }
    }
    if let Some(ref sb) = fn_decl.stackbits {
        if sb.div <= 0 || !arg_names.contains(&sb.arg.as_str()) || hidden.contains(&sb.arg) {
            return Err("stackbits argument must be a parameter listed in `trace depends on` with positive divisor".to_string());
        }
    }
    if fn_decl.stack > 0 {
        facts.push(r_sub(&regs[sp_reg], &r_const_i64(fn_decl.stack)));
    }

    for (aname, bound) in &fn_decl.below {
        if let Some(SpecVal::Row(v)) = env.get(aname) {
            facts.push(r_sub(&r_const(bound - Int::one()), v));
        }
    }
    for (aname, bound) in &fn_decl.atleast {
        if let Some(SpecVal::Row(v)) = env.get(aname) {
            facts.push(r_sub(v, &r_const(bound.clone())));
        }
    }

    let mut align_vars: HashMap<usize, Vec<Int>> = HashMap::new();
    for (aname, al) in &fn_decl.aligns {
        if let Some(&ridx) = arg_reg_idx_by_name.get(aname) {
            align_vars.entry(ridx).or_default().push(al.clone());
        }
    }
    if is_arm {
        let sp_idx = reg_to_idx[sp_reg];
        align_vars.entry(sp_idx).or_default().push(Int::from(16));
    }

    for (k, terms) in &fn_decl.linpre {
        facts.push(linpre_row(k, terms, &env)?);
    }

    let mut state = SymState {
        nvars: init_nvars,
        regs,
        marks,
        low_clean: HashSet::new(),
        flags_zf: None,
        flags_cf: None,
        flag_mark_zf: true,
        flag_mark_cf: true,
        facts,
        eqs: Vec::new(),
        neq: Vec::new(),
        wrote: Vec::new(),
        range: None,
        byte_cache: HashMap::new(),
        div_cache: HashMap::new(),
        or_cache: HashMap::new(),
        stack_mem: HashMap::new(),
        gen_slot_marks: HashMap::new(),
        min_sp: 0,
        tab: WordTab::new(),
        vec: HashMap::new(),
        vec_intact: callee_saved_vec.iter().copied().collect(),
        wrote_w: HashMap::new(),
        intact: (0..outs_list.len()).collect(),
        frame_w: HashMap::new(),
        spill: HashMap::new(),
        word32_vars: HashSet::new(),
        term_val_to_var: HashMap::new(),
        var_to_term: HashMap::new(),
        known_load: HashMap::new(),
        known_load_of: HashMap::new(),
        known_div_rem: HashMap::new(),
        known_block: Vec::new(),
        known_held: KnownMap::new(),
        known_held_b: KnownMap::new(),
        known_use: KnownMap::new(),
        known_record: Vec::new(),
        stack_at: None,
    };

    for &(_, vr, vl, vch, vel) in &val_arrays_list {
        let (q_va, _) = quot_rem(&r_var(vl), &Int::from(vch), &mut state, true, false);
        state.facts.push(r_sub(
            &r_const_u64(M64_U64),
            &r_add(&r_var(vr), &r_scale_i64(vel as i64, &q_va)),
        ));
    }
    let slot_sz = if is_arm { 0 } else { 8 };
    let max_64_sub_64 = pow2(64) - Int::from(64);
    for &(_, _, cnt8, l_idx) in tables_by_j.values() {
        if cnt8 > 0 && fn_decl.stack + slot_sz > 0 {
            state.facts.push(r_sub(&r_const(max_64_sub_64.clone()), &r_scale_i64(64, &r_var(l_idx))));
        }
    }

    let ctx = FnCtx {
        table,
        defs,
        proven,
        fn_decl,
        proof,
        is_arm,
        reg_names,
        arg_regs,
        callee_saved,
        callee_saved_vec,
        sp_reg,
        ret_reg,
        reg_to_idx,
        entry_regs,
        data_var_row,
        data_bytes,
        env,
        buf_base,
        buf_len,
        buf_clean,
        out_base,
        out_len,
        outs_list,
        fixeds_list,
        inouts_list,
        regions_list,
        val_arrays_list,
        word_runs,
        tables_by_j,
        arg_reg_idx_by_name,
        align_vars,
        hidden,
        result_pass,
    };

    for req in &fn_decl.requires {
        assume_fact(&ctx, req, &ctx.env, &mut state, None)?;
    }

    let mut stream = ProofStream::new(&proof.items);
    let base_st = state.clone();
    let empty_jstack = HashSet::new();
    let mut jdone = HashMap::new();
    explore(&ctx, &base_st, &[], &empty_jstack, &mut jdone, state, 0, &mut stream, MAX_STEPS)?;
    if !stream.finished() {
        return Err("the proof says more than is asked of it".to_string());
    }
    Ok(())
}

pub fn verify_statement(
    table: &Table,
    stmt: &Statement,
    proofs: &HashMap<String, ProofSection>,
) -> Result<usize, String> {
    let mut proven: HashMap<String, FnDecl> = HashMap::new();
    for fn_decl in &stmt.fns {
        if proven.contains_key(&fn_decl.name) {
            return Err(format!("two functions are named `{}`", fn_decl.name));
        }
        for w in &fn_decl.needs {
            if !table.has_feature(w) {
                return Err(format!("unknown processor feature `{w}` (in `{}`)", fn_decl.name));
            }
        }
        for (w, _, _) in &fn_decl.needsif {
            if !table.has_feature(w) {
                return Err(format!("unknown processor feature `{w}` (in `{}`)", fn_decl.name));
            }
        }
        for (_, need_opt, row_text) in fn_decl.instrs.values() {
            if let Some(ref w) = need_opt {
                if !table.has_feature(w) {
                    return Err(format!("unknown processor feature `{w}` (in `{}`)", fn_decl.name));
                }
            }
            let ins_toks = parse_row(row_text)?;
            let Some((row, _)) = table.find(&ins_toks) else {
                return Err(format!("no table row matches `{row_text}` (in `{}`)", fn_decl.name));
            };
            if !row.way_needs.contains(need_opt) {
                let fdesc = match need_opt {
                    Some(w) => format!("`{w}`"),
                    None => "none".to_string(),
                };
                return Err(format!(
                    "instruction `{row_text}` has feature {fdesc}, which no encoding of its row carries (in `{}`)",
                    fn_decl.name
                ));
            }
        }
        let Some(proof) = proofs.get(&fn_decl.name) else {
            return Err(format!("no proof section `for {}`", fn_decl.name));
        };
        verify_fn_pass(table, &stmt.defs, &stmt.pieces, &proven, fn_decl, proof, None, false)
            .map_err(|e| format!("{e} (in `{}`)", fn_decl.name))?;
        if let Some(ref rh) = fn_decl.result_dep {
            if !rh.iter().all(|x| fn_decl.hidden.contains(x)) {
                return Err(format!(
                    "result depends on: arguments kept out of the result must be a subset of those kept out of the trace (in `{}`)",
                    fn_decl.name
                ));
            }
            if fn_decl.result.is_none() {
                return Err(format!("result depends on requires a named return value (in `{}`)", fn_decl.name));
            }
            let rh_set: HashSet<String> = rh.iter().cloned().collect();
            verify_fn_pass(
                table,
                &stmt.defs,
                &stmt.pieces,
                &proven,
                fn_decl,
                proof,
                Some(rh_set),
                true,
            )
            .map_err(|e| format!("for `result depends on`: {e} (in `{}`)", fn_decl.name))?;
        }
        proven.insert(fn_decl.name.clone(), fn_decl.clone());
    }
    Ok(stmt.fns.len())
}

pub fn verify_files(table_path: &Path, statement_path: &Path, proof_path: &Path) -> Result<usize, String> {
    let table = Table::read(table_path)?;
    let stmt = parse_statement(statement_path)?;
    let proofs = parse_proof(proof_path)?;
    verify_statement(&table, &stmt, &proofs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::{parse_proof_str, parse_statement_str};

    fn x86_table() -> Table {
        Table::read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core/x86.tab")).unwrap()
    }

    fn arm_table() -> Table {
        Table::read(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../arm64/arm64.tab")).unwrap()
    }

    #[test]
    fn nested_loop_outer_backedge_x86_and_tampered_decreases() {
        let stmt_txt = "\
fn nested
i 0 7 .mov 64 (.reg .r9) (.imm 0x0)
i 7 10 .cmp 64 (.reg .r9) (.reg .rdi)
i 10 12 .jae 0x20
i 12 15 .mov 64 (.reg .r8) (.reg .r9)
i 15 18 .cmp 64 (.reg .r8) (.reg .rdi)
i 18 20 .jae 0x1A
i 20 24 .add 64 (.reg .r8) (.imm 0x1)
i 24 26 .jmp 0xF
i 26 30 .add 64 (.reg .r9) (.imm 0x1)
i 30 32 .jmp 0x7
i 32 35 .mov 64 (.reg .rax) (.reg .r9)
i 35 36 .ret
arg a0 number
returns (name a0)
stack 0
";
        let pf_txt = "\
for nested
place 7
name r9 r9
fact (bin <= (name r9) (name a0))
keep rax rcx rdx rbx rsp rbp rsi rdi r10 r11 r12 r13 r14 r15
decreases (bin - (name a0) (name r9))
place 15
name r9 r9
name r8 r8
fact (bin <= (name r9) (name a0))
fact (bin <= (bin + (name r9) (num 1)) (name a0))
fact (bin <= (name r9) (name r8))
fact (bin <= (name r8) (name a0))
keep rax rcx rdx rbx rsp rbp rsi rdi r9 r10 r11 r12 r13 r14 r15
decreases (bin - (name a0) (name r8))
t live
t live
t live
t live
r -1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1
r 18446744073709551615 0 0 0 0 0 0 0 -1
r -18446744073709551615 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1
s 0 1 1 1 1
s 2 1 3 1 1
q
r -1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1
r 18446744073709551615 0 0 0 0 0 0 0 -1
r -18446744073709551615 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1
s 0 1 1 1 1
s 2 1 3 1 1
q
";
        let tab = x86_table();
        let st = parse_statement_str(stmt_txt).unwrap();
        let pf = parse_proof_str(pf_txt).unwrap();
        assert_eq!(verify_statement(&tab, &st, &pf).unwrap(), 1);

        // Negative control 1: tampered outer decreases (constant 0 never drops) -> MUST REFUSE!
        let bad_dec = pf_txt.replace(
            "decreases (bin - (name a0) (name r9))",
            "decreases (num 0)",
        );
        let pf_bad = parse_proof_str(&bad_dec).unwrap();
        assert!(verify_statement(&tab, &st, &pf_bad).is_err());

        // Negative control 2: trailing unconsumed proof item -> MUST REFUSE!
        let extra_pf = format!("{pf_txt}t live\n");
        let pf_extra = parse_proof_str(&extra_pf).unwrap();
        let err = verify_statement(&tab, &st, &pf_extra).unwrap_err();
        assert!(err.contains("more than is asked"), "unexpected error: {err}");

        // Negative control 3: hidden `a0` branched on -> MUST REFUSE!
        let hidden_stmt = stmt_txt.replace("arg a0 number\n", "arg a0 number\nhidden a0\n");
        let st_hidden = parse_statement_str(&hidden_stmt).unwrap();
        let err = verify_statement(&tab, &st_hidden, &pf).unwrap_err();
        assert!(err.contains("trace"), "unexpected error: {err}");

        // Negative control 4: forged `r` starting row -> MUST REFUSE!
        let forged_pf = pf_txt.replacen("r -1 ", "r -99 ", 1);
        let pf_forged = parse_proof_str(&forged_pf).unwrap();
        assert!(verify_statement(&tab, &st, &pf_forged).is_err());
    }

    #[test]
    fn nested_loop_outer_backedge_arm64_and_tampered_decreases() {
        let stmt_txt = "\
fn nested
machine arm64
i 0 4 .movi .x8 0x0
i 4 8 .cmp .x8 .x0
i 8 12 .bhs 0x28
i 12 16 .mov .x9 .x8
i 16 20 .cmp .x9 .x0
i 20 24 .bhs 0x20
i 24 28 .addi .x9 .x9 0x1
i 28 32 .b 0x10
i 32 36 .addi .x8 .x8 0x1
i 36 40 .b 0x4
i 40 44 .mov .x0 .x8
i 44 48 .ret
arg a0 number
returns (name a0)
stack 0
";
        let pf_txt = "\
for nested
place 4
name x8 x8
fact (bin <= (name x8) (name a0))
keep x0 x1 x2 x3 sp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x4
decreases (bin - (name a0) (name x8))
place 16
name x8 x8
name x9 x9
fact (bin <= (name x8) (name a0))
fact (bin <= (bin + (name x8) (num 1)) (name a0))
fact (bin <= (name x8) (name x9))
fact (bin <= (name x9) (name a0))
keep x0 x1 x2 x3 sp x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x4
decreases (bin - (name a0) (name x9))
t live
t live
t live
t live
r -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1
r 18446744073709551615 -1
r -18446744073709551615 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1
s 0 1 1 1 1
s 2 1 3 1 1
q
r -1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1
r 18446744073709551615 -1
r -18446744073709551615 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1
s 0 1 1 1 1
s 2 1 3 1 1
q
";
        let tab = arm_table();
        let st = parse_statement_str(stmt_txt).unwrap();
        let pf = parse_proof_str(pf_txt).unwrap();
        assert_eq!(verify_statement(&tab, &st, &pf).unwrap(), 1);

        let bad_dec = pf_txt.replace(
            "decreases (bin - (name a0) (name x8))",
            "decreases (num 0)",
        );
        let pf_bad = parse_proof_str(&bad_dec).unwrap();
        assert!(verify_statement(&tab, &st, &pf_bad).is_err());
    }

    #[test]
    fn refuses_write_only_out_read_and_result_trace_leak() {
        let tab = x86_table();
        // Pure write-only `out` read via mov32 must be refused.
        let out_read = "\
fn bad_out
machine x86-64
arg dst out 16
i 0 4 .mov 32 (.reg .rax) (.mem .rdi 0)
i 4 8 .ret
";
        let pf_empty = "for bad_out\n";
        let st = parse_statement_str(out_read).unwrap();
        let pf = parse_proof_str(pf_empty).unwrap();
        let err = verify_statement(&tab, &st, &pf).unwrap_err();
        assert!(err.contains("write"), "unexpected error: {err}");

        // `result r` (no `resultdep`) requires returned register to not depend on `hidden` arg.
        let leak_ret = "\
fn leak
machine x86-64
arg s number
hidden s
result r
i 0 4 .mov 64 (.reg .rax) (.reg .rdi)
i 4 8 .ret
";
        let st_leak = parse_statement_str(leak_ret).unwrap();
        let pf_leak = parse_proof_str("for leak\n").unwrap();
        let err = verify_statement(&tab, &st_leak, &pf_leak).unwrap_err();
        assert!(err.contains("trace"), "unexpected error: {err}");

        // With `resultdep` (empty hidden-for-result -> result allowed to depend on `s`), passes!
        let ok_ret = "\
fn ok_res
machine x86-64
arg s number
hidden s
result r
resultdep
i 0 4 .mov 64 (.reg .rax) (.reg .rdi)
i 4 8 .ret
";
        let st_ok = parse_statement_str(ok_ret).unwrap();
        let pf_ok = parse_proof_str("for ok_res\n").unwrap();
        assert_eq!(verify_statement(&tab, &st_ok, &pf_ok).unwrap(), 1);
    }

    #[test]
    fn refuses_unaligned_mem128a_store() {
        let tab = x86_table();
        let stmt_txt = "\
fn bad_align
machine x86-64
arg dst out 16
arg src fixed 16
i 0 4 .xloadu 0 .rsi 0
i 4 8 .xstorent .rdi 0 0
i 8 12 .ret
";
        let st = parse_statement_str(stmt_txt).unwrap();
        let pf = parse_proof_str("for bad_align\n").unwrap();
        let err = verify_statement(&tab, &st, &pf).unwrap_err();
        assert!(err.contains("16-byte aligned"), "unexpected error: {err}");

        // With `align dst 16`, it passes!
        let aligned_stmt = stmt_txt.replace("arg src fixed 16\n", "arg src fixed 16\nalign dst 16\n");
        let st_ok = parse_statement_str(&aligned_stmt).unwrap();
        assert_eq!(verify_statement(&tab, &st_ok, &pf).unwrap(), 1);
    }
}

