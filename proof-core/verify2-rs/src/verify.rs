//! Top-level symbolic path verification engine (`explore`, `onward`, loop/join generalization,
//! return/tail-call verification, and multi-function contract checking) for `ode-verify2`.

use std::collections::{HashMap, HashSet};
use std::path::Path;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    parse_int, pow2, r_add, r_const, r_const_i64, r_const_u64, r_prim_neq, r_scale, r_scale_i64,
    r_signed, r_sub, r_tighten, r_var, r_var_idx, FactList, Int, Row, M64_U64, W32_U64,
};
use crate::assumed;
use crate::blake3::contract_id;
use crate::calls::{
    callee_arg_regs, callee_keeps_set, callee_keeps_vec_set, callee_ret_reg, check_instr_need,
    do_sym_call, ret_post_env, tail_frame_operands_ok, validate_calling_conv,
};
use crate::expr::{
    assume_facts_many, cells_shown, check_ensure_bytes_w, check_ensure_mut, check_ensuresw,
    check_fact, each_of_strided, entail, entail_eq, eval_sexpr, eval_sexpr_assume, eval_sexpr_num,
    eval_slist, expand_eq, filled_bytes, has_seq_held, is_each_def, is_word32_row, linpre_row,
    mut_shown, refute_dead, resolve_each_call, suppose_cells,
    suppose_mut, suppose_wrote, sym_reveal_reg, w_env, weval, wrote_at, wrote_at_with, wrote_shown, DEEP,
};
use crate::parser::{
    parse_proof, parse_statement, ArgKind, DefDecl, FnDecl, Place, ProofItem, ProofSection,
    ProofStream, SExpr, Statement,
};
use crate::state::{
    fn_env_arg, sexpr_has_or, sexpr_names_ok, FlagRel, FnCtx, FrameRun, LoopSeen, MutKey,
    RangeState, RegionLen, SpecVal, SymState, WVal, ARM_REGS, X86_REGS,
};
use crate::step::{
    aligned64, below_ranges, counted_from, eval_table_expr, eval_vec128, eval_vec512, find_in_runs,
    frame_span_goals, is_aligned, note_word, reg_name_from_bind, sym_spill_store, sym_store4, sym_store8_out,
    sym_store_words, sym_vec16, sym_vec4, sym_word_addr, vec_of, vec_of_512, TableVal,
};
use crate::table::{
    is_mask_placeholder, is_vec_placeholder, parse_row, wide_to_vec, BindVal,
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

fn build_env_from_bindings(
    ctx: &FnCtx<'_>,
    names: &[(String, String)],
    frame_vars: &[(String, i64)],
    st: &SymState,
    pc: u64,
    kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    // (`Core.lean:placeEnv`. No name is given twice here: the parser refuses a place that does.)
    let mut penv = ctx.env.clone();
    for (nm, o) in frame_vars {
        let (v, _) = st
            .stack_mem
            .get(o)
            .ok_or_else(|| format!("at {kind} {pc} stack slot {o} is not initialized"))?;
        penv.insert(nm.clone(), SpecVal::Row(v.clone()));
    }
    for (nm, rn) in names {
        let r = st
            .regs
            .get(rn)
            .ok_or_else(|| format!("at {kind} {pc} register `{rn}` is out of range"))?;
        penv.insert(nm.clone(), SpecVal::Row(r.clone()));
    }
    Ok(penv)
}

fn build_place_env(
    ctx: &FnCtx<'_>,
    pl: &Place,
    st: &SymState,
    kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    build_env_from_bindings(ctx, &pl.names, &pl.frame_vars, st, pl.pc, kind)
}

fn check_place_clauses(ctx: &FnCtx<'_>, pl: &Place, st: &SymState, kind: &str) -> Result<(), String> {
    let issue = if !pl.keep.contains(ctx.sp_reg) {
        "keep must include the stack pointer"
    } else if pl.names.iter().any(|(_, rn)| !st.regs.contains_key(rn))
        || pl.frame_vars.iter().any(|(_, o)| !st.stack_mem.contains_key(o)) {
        "invalid name or slot clause"
    } else { return Ok(()); };
    Err(format!("at {kind} {} {issue}", pl.pc))
}

fn snapshot_marks(
    ctx: &FnCtx<'_>,
    pl: &Place,
    src: &SymState,
    into: &mut SymState,
    stack_filter: impl Fn(i64, &Row) -> bool,
) {
    let marked = place_marked_set(ctx, pl);
    let marked_frame = place_marked_frame_set(ctx, pl);
    for &r in ctx.reg_names {
        into.marks.insert(r.to_string(), src.marks[r] || marked.contains(r));
    }
    into.gen_slot_marks.clear();
    for o in pl.gen_frame_vars() {
        let mk = src.stack_mem.get(&o).map_or(true, |(_, m)| *m) || marked_frame.contains(&o);
        into.gen_slot_marks.insert(o, mk);
    }
    into.stack_mem = src
        .stack_mem
        .iter()
        .filter(|(&o, (v, _))| !pl.is_dropped_frame(o) && stack_filter(o, v))
        .map(|(&o, (v, mk))| (o, (v.clone(), *mk || marked_frame.contains(&o))))
        .collect();
    into.frame_runs_clean = src
        .frame_runs_clean
        .iter()
        .copied()
        .filter(|&(o, len, eb)| !pl.is_dropped_frame_run(o, len * eb))
        .collect();
}

fn plain_eq(facts: &FactList, a: &Row, b: &Row) -> bool {
    a == b || (facts.plain(&r_sub(a, b)) && facts.plain(&r_sub(b, a)))
}

fn norm_row_const(facts: &FactList, r: &Row) -> Row {
    facts.const_of(r).map_or_else(|| r.clone(), r_const)
}

/// Whether `st` holds everything that `first` holds of what was written: in the frame (its cells apart, as these have
/// marks), and in the runs given to write.
fn written_matches(first: &SymState, st: &SymState) -> bool {
    let same = |a: &Row, b: &Row| plain_eq(&st.facts, a, b);
    first.frame_w.iter().all(|(o, id)| st.frame_w.get(o) == Some(id))
        && first.frame_b.iter().all(|(o, x)| st.frame_b.get(o) == Some(x))
        && first.frame_runs.iter().all(|fr| st.frame_runs.contains(fr))
        && first.wrote.iter().all(|(w1, o1, v1)| st.wrote.iter().any(|(w2, o2, v2)| w1 == w2 && same(o1, o2) && same(v1, v2)))
        && first.ranges.iter().all(|r1| {
            st.ranges.iter().any(|r2| same(&r1.lo_row, &r2.lo_row) && *r1 == RangeState { lo_row: r1.lo_row.clone(), ..r2.clone() })
        })
        && first.wrote_w.iter().all(|(at, id)| st.wrote_w.get(at) == Some(id))
        && first.intact.is_subset(&st.intact)
        && first.muts.iter().all(|(run, held)| st.muts.get(run) == Some(held))
}

/// What is known of a mutable array stays known at a place: of one in the frame unless the place drops a slot of it,
/// of a run given to write as `carries` says.
fn keeps_mut(ctx: &FnCtx<'_>, pl: &Place, k: &MutKey) -> bool {
    match *k {
        MutKey::Out(w) => pl.carries(&ctx.outs_list[w].0),
        MutKey::Frame(o, n) => !pl.is_dropped_frame_run(o, n),
    }
}

/// What the place says is so of this state. Gives what the place's names stand for.
fn place_shown(
    ctx: &FnCtx<'_>,
    pl: &Place,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    let penv = build_place_env(ctx, pl, st, kind)?;
    for fct in &pl.facts {
        check_fact(ctx, fct, &penv, st, stream)?;
    }
    if !pl.cells.is_empty() {
        cells_shown(ctx, pl, st)?;
    }
    for pw in &pl.wrote {
        wrote_shown(ctx, pw, &penv, st, stream)?;
    }
    mut_shown(ctx, kind, pl, &penv, st, stream)?;
    Ok(penv)
}

fn check_arrival(
    ctx: &FnCtx<'_>,
    pl: &Place,
    first: &SymState,
    arr_st: &mut SymState,
    stream: &mut ProofStream<'_>,
    kind: &str,
) -> Result<HashMap<String, SpecVal>, String> {
    for kr in &pl.keep {
        if arr_st.regs.get(kr) != first.regs.get(kr) {
            return Err(format!("at {kind} {} register {kr} does not hold what it held on first coming there", pl.pc));
        }
    }
    for &r in ctx.reg_names {
        if !first.marks[r] && arr_st.marks[r] {
            return Err(format!(
                "at {kind} {} register {r} may depend on values kept out of the trace",
                pl.pc
            ));
        }
    }
    for (&o, &(ref fv, fmk)) in &first.stack_mem {
        match arr_st.stack_mem.get(&o) {
            Some((av, amk)) if av == fv => {
                if !fmk && *amk {
                    return Err(format!(
                        "at {kind} {} stack slot {o} may depend on values kept out of the trace",
                        pl.pc
                    ));
                }
            }
            _ => {
                return Err(format!(
                    "at {kind} {} stack slot {o} does not hold what it held on first coming there",
                    pl.pc
                ));
            }
        }
    }
    for iv in &first.frame_runs_clean {
        if !arr_st.frame_runs_clean.contains(iv) {
            return Err(format!(
                "at {kind} {} a trace-clean local buffer may depend on values kept out of the trace",
                pl.pc
            ));
        }
    }
    if !written_matches(first, arr_st) {
        return Err(format!("at {kind} {} something written before the {kind} was modified", pl.pc));
    }
    for &(_, o) in &pl.frame_vars {
        match arr_st.stack_mem.get(&o) {
            Some((_, amk)) => {
                if first.gen_slot_marks.get(&o) == Some(&false) && *amk {
                    return Err(format!(
                        "at {kind} {} stack slot {o} may depend on values kept out of the trace",
                        pl.pc
                    ));
                }
            }
            None => {
                return Err(format!("at {kind} {} stack slot {o} is not initialized", pl.pc));
            }
        }
    }
    for &vr in &first.vec_intact {
        if !arr_st.vec_intact.contains(&vr) {
            return Err(format!("at {kind} {} callee-saved vector register v{vr} was modified", pl.pc));
        }
    }
    for (&vr, f_ids) in &first.vec {
        if arr_st.vec.get(&vr) != Some(f_ids) {
            return Err(format!(
                "at {kind} {} vector register {vr} does not hold what it held on first coming there",
                pl.pc
            ));
        }
    }
    if !first.tab.extends(&arr_st.tab) {
        return Err(format!("at {kind} {} the table of words changed across arrivals", pl.pc));
    }
    place_shown(ctx, pl, arr_st, stream, kind)
}

fn spec_val_scoped(nvars: usize, sv: &SpecVal) -> bool {
    match sv {
        SpecVal::Row(r) | SpecVal::Bit(r) => r.max_var() <= nvars,
        SpecVal::Bool(_) | SpecVal::Buf(_) | SpecVal::InRun(_) => true,
        SpecVal::Slice(_, o, l) => o.max_var() <= nvars && l.max_var() <= nvars,
        SpecVal::Seq(_, _, args, _) => args
            .iter()
            .all(|a| a.as_ref().map_or(true, |v| spec_val_scoped(nvars, v))),
        SpecVal::Call(_, args) => args.iter().all(|v| spec_val_scoped(nvars, v)),
        SpecVal::Put(base, o, v, _) => {
            spec_val_scoped(nvars, base) && o.max_var() <= nvars && v.max_var() <= nvars
        }
        SpecVal::MutCall(_, _, args) => args.iter().all(|v| spec_val_scoped(nvars, v)),
    }
}

fn frame_run_scoped(nvars: usize, fr: &FrameRun) -> bool {
    fr.args
        .iter()
        .all(|a| a.as_ref().map_or(true, |v| spec_val_scoped(nvars, v)))
}

fn range_scoped(nvars: usize, rg: &RangeState) -> bool {
    rg.lo_row.max_var() <= nvars && rg.args.iter().all(|v| spec_val_scoped(nvars, v))
}

fn build_join_first(
    ctx: &FnCtx<'_>,
    base_st: &SymState,
    st: &SymState,
    pl: &Place,
) -> Result<SymState, String> {
    check_place_clauses(ctx, pl, st, "join place")?;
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
    let mut first_j = base_st.clone();
    for kr in &pl.keep {
        first_j.regs.insert(kr.clone(), st.regs[kr].clone());
    }
    snapshot_marks(ctx, pl, st, &mut first_j, |_, v| v.max_var() <= bn);
    for &o in &pl.frame_keep {
        if !first_j.stack_mem.contains_key(&o) {
            return Err(format!(
                "at join place {} kept stack slot {o} depends on a value not in scope",
                pl.pc
            ));
        }
    }
    let first_tab = if pl.keep_vec.is_empty() {
        base_st.tab.clone()
    } else {
        let t = st.tab.prefix_bounded(bn);
        if !base_st.tab.extends(&t) || !t.all_ok(bn) {
            return Err(format!(
                "at join place {} vector word table depends on a value not in scope",
                pl.pc
            ));
        }
        t
    };
    let mut kept_vec = HashMap::new();
    for &vr in &pl.keep_vec {
        let ids = st.vec.get(&vr).ok_or_else(|| {
            format!("at join place {} vector register {vr} is not initialized", pl.pc)
        })?;
        if (ids.len() != 4 && ids.len() != 16) || ids.iter().any(|&id| id >= first_tab.arr.len()) {
            return Err(format!(
                "at join place {} vector register {vr} depends on a value not in scope",
                pl.pc
            ));
        }
        kept_vec.insert(vr, ids.clone());
    }
    first_j.frame_runs = st
        .frame_runs
        .iter()
        .filter(|fr| !pl.is_dropped_frame_run(fr.off, fr.byte_len()) && frame_run_scoped(bn, fr))
        .cloned()
        .collect();
    let stays = |run: &str| pl.carries(run) && ctx.mut_run_for(run).is_none();
    let norm = |r: &Row| norm_row_const(&st.facts, r);
    first_j.wrote = st
        .wrote
        .iter()
        .filter(|(run, _, _)| stays(run))
        .map(|(run, o, v)| (run.clone(), norm(o), norm(v)))
        .filter(|(_, o, v)| o.max_var() <= bn && v.max_var() <= bn)
        .collect();
    first_j.ranges = st
        .ranges
        .iter()
        .filter(|rg| stays(&rg.run_name))
        .map(|rg| RangeState { lo_row: norm(&rg.lo_row), ..rg.clone() })
        .filter(|rg| range_scoped(bn, rg))
        .collect();
    // A branch makes terms of its own: the words of a run are those known in `base`.
    first_j.wrote_w.retain(|&(w, k), id| pl.carries(&ctx.outs_list[w].0) && st.wrote_w.get(&(w, k)) == Some(id));
    first_j.intact.retain(|&w| pl.carries(&ctx.outs_list[w].0) && st.intact.contains(&w));
    first_j.muts = st.muts.clone();
    first_j.muts.retain(|k, held| keeps_mut(ctx, pl, k) && spec_val_scoped(bn, &held.0));
    first_j.frame_w.retain(|o, id| !pl.is_dropped_frame(*o) && st.frame_w.get(o) == Some(id));
    first_j.frame_b = st.frame_b.clone();
    first_j.frame_b.retain(|o, x| !pl.is_dropped_frame(*o) && x.max_var() <= bn);
    first_j.frame_runs_clean = st
        .frame_runs_clean
        .iter()
        .copied()
        .filter(|&(o, len, eb)| {
            !pl.is_dropped_frame_run(o, len * eb)
                && first_j
                    .frame_runs
                    .iter()
                    .any(|fr| fr.off == o && fr.len == len && fr.elem_bytes == eb)
        })
        .collect();
    first_j.tab = first_tab;
    first_j.vec = kept_vec;
    first_j.vec_intact = base_st
        .vec_intact
        .iter()
        .copied()
        .filter(|vr| st.vec_intact.contains(vr))
        .collect();
    Ok(first_j)
}

fn generalize_state(ctx: &FnCtx<'_>, pl: &Place, src: &SymState) -> SymState {
    let mut g = src.clone();
    g.spill.clear();
    g.clobber_flags();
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
    g.frame_runs.retain(|fr| !pl.is_dropped_frame_run(fr.off, fr.byte_len()));
    g.frame_runs_clean.retain(|&(o, len, eb)| !pl.is_dropped_frame_run(o, len * eb));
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
    let penv = check_arrival(ctx, pl, &seen.first, st, stream, "place")?;
    let (Some(ref dec_e), Some(ref orig_dec)) = (&pl.decreases, &seen.dec) else {
        return Err(format!("at place {} a loop back-edge requires a `decreases` measure", pl.pc));
    };
    let new_dec = eval_sexpr_num(ctx, dec_e, &penv, st, Some(stream))?;
    entail(&st.facts, &r_sub(&r_sub(orig_dec, &new_dec), &r_const_i64(1)), stream)
}

fn resolve_flag(st: &SymState, cond_flag: &str, what: &str) -> Result<(FlagRel, bool), String> {
    if cond_flag == "hi" {
        let mk = st.flag_mark_zf || st.flag_mark_cf;
        match (&st.flags_zf, &st.flags_cf) {
            (Some(FlagRel::Eq(za, zb)), Some(FlagRel::Lt(ca, cb))) if za == ca && zb == cb => {
                Ok((FlagRel::Lt(zb.clone(), za.clone()), mk))
            }
            _ => Err(format!("{what} on `hi`/`nhi` without matching cmp flags")),
        }
    } else {
        let mk = st.flag_mark(cond_flag);
        let f = st
            .flag_rel(cond_flag)
            .cloned()
            .ok_or_else(|| format!("{what} on unset flag `{cond_flag}`"))?;
        Ok((f, mk))
    }
}

/// Split on a flag relation, consuming `live`/`dead`/`neq` proof items in exact stream order.
/// Returns the live ways as `(flag_is_true, extra_facts, neq_row)`.
fn split_on_flag(
    st: &SymState,
    frel: FlagRel,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<(bool, Vec<Row>, Option<Row>)>, String> {
    let mut ways: Vec<(bool, Vec<Row>, Option<Row>)> = Vec::new();
    let mut assume_way = |f_is_true: bool, w_facts: Vec<Row>, stream: &mut ProofStream<'_>| -> Result<(), String> {
        let w_facts: Vec<Row> = w_facts.iter().map(r_tighten).collect();
        if w_facts.iter().any(|r| r.v.is_empty() && r.c.is_negative()) {
            return Ok(());
        }
        if w_facts.iter().all(|r| r.v.is_empty()) {
            ways.push((f_is_true, Vec::new(), None));
            return Ok(());
        }
        let (tag_w, _) = stream.pop_tag()?;
        let tag_w = tag_w.to_string();
        if tag_w == "live" {
            ways.push((f_is_true, w_facts, None));
            Ok(())
        } else if tag_w == "dead" {
            refute_dead(&st.facts, &w_facts, stream)
        } else {
            Err(format!("expected `live`/`dead`, got `{tag_w}`"))
        }
    };
    match frel {
        FlagRel::Eq(a, b) => {
            let sub_ab = r_sub(&a, &b);
            let sub_ba = r_sub(&b, &a);
            let diff_ab = r_prim_neq(&sub_ab);
            let diff_ba = r_prim_neq(&sub_ba);
            let already_neq = st.neq.contains(&diff_ab) || st.neq.contains(&diff_ba);
            let already_eq = st.facts.plain(&sub_ab) && st.facts.plain(&sub_ba);
            if already_eq && !already_neq {
                return Ok(vec![(true, Vec::new(), None)]);
            }
            if !already_neq {
                assume_way(true, vec![sub_ab, sub_ba], stream)?;
            }
            if already_eq {
                // `a == b` is already plain in `st.facts`: the `!=` branch is immediately empty.
            } else if already_neq {
                ways.push((false, Vec::new(), None));
            } else if diff_ab.v.is_empty() {
                if !diff_ab.c.is_zero() {
                    ways.push((false, Vec::new(), None));
                }
            } else if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "neq") {
                stream.pos += 1;
                ways.push((false, Vec::new(), Some(diff_ab)));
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
    Ok(ways)
}

fn entail_range_bounds(
    ctx: &FnCtx<'_>,
    lo_e: &crate::parser::SExpr,
    hi_e: &crate::parser::SExpr,
    hi_n: usize,
    st_r: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    let lo_v = eval_sexpr_num(ctx, lo_e, &ctx.env, st_r, Some(stream))?;
    let top_v = eval_sexpr_num(ctx, hi_e, &ctx.env, st_r, Some(stream))?;
    entail(&st_r.facts, &lo_v, stream)?;
    entail(&st_r.facts, &r_scale_i64(-1, &lo_v), stream)?;
    entail(&st_r.facts, &r_sub(&top_v, &r_const_u64(hi_n as u64)), stream)?;
    entail(&st_r.facts, &r_sub(&r_const_u64(hi_n as u64), &top_v), stream)?;
    Ok(lo_v)
}

fn assign_flag(val_tv: TableVal, flag_nm: &str) -> Result<Option<FlagRel>, String> {
    match val_tv {
        TableVal::Flag(f) => Ok(Some(f)),
        TableVal::Unknown => Ok(None),
        _ => Err(format!("non-flag value assigned to {flag_nm}")),
    }
}

fn eval_store_addr(
    ctx: &FnCtx<'_>,
    largs: &[EffExpr],
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    op_nm: &str,
) -> Result<Row, String> {
    let (vb, mb) = eval_table_expr(ctx, &largs[0], bind, st, stream)?;
    let (vd, md) = eval_table_expr(ctx, &largs[1], bind, st, stream)?;
    if mb || md {
        return Err(format!("{op_nm} store address depends on values kept out of the trace"));
    }
    let mut addr = r_add(&r_signed(&vb.into_row(op_nm)?), &r_signed(&vd.into_row(op_nm)?));
    if largs.len() == 3 {
        let EffExpr::Number(n) = largs[2] else {
            return Err(format!("{op_nm} 3-arg store expects constant offset"));
        };
        addr = r_add(&addr, &r_const_u64(n));
    }
    Ok(addr)
}

fn check_frame_store_bounds(
    ctx: &FnCtx<'_>,
    st: &SymState,
    o: i64,
    width: i64,
    op_nm: &str,
) -> Result<(), String> {
    let sp_c = ctx
        .cur_sp_off(st)
        .ok_or_else(|| format!("{op_nm} stack store with non-constant stack pointer"))?;
    let low = ctx
        .fn_decl
        .stack
        .checked_neg()
        .ok_or("stack budget overflow")?;
    let o_end = o.checked_add(width).ok_or_else(|| format!("{op_nm} stack offset overflow"))?;
    if !(low <= o && sp_c <= o && o_end <= 0) {
        return Err(format!(
            "{op_nm} stack store at [{o}, {o_end}) outside active frame [{sp_c}, 0] (budget {low})"
        ));
    }
    Ok(())
}

/// The function returns the number that a word of its specification is, and the register holds that word.
fn returns_word(ctx: &FnCtx<'_>, st: &SymState, e: &SExpr) -> bool {
    let of = |e: &SExpr, f: &str| match e.as_list() {
        Some([c, g, x]) if c.as_atom() == Some("call") && g.as_atom() == Some(f) => Some(x.clone()),
        _ => None,
    };
    let r = &st.regs[&ctx.ret_reg];
    let Some(list) = of(e, "number.le").and_then(|x| of(&x, "bytes_of")) else { return false };
    let Some([l, w]) = list.as_list() else { return false };
    let bytes = ctx.fn_decl.args.iter().all(|a| !matches!(a.kind, ArgKind::Fixed(_) | ArgKind::Inout(_)));
    if l.as_atom() != Some("list") || !bytes || !is_word32_row(st, r) {
        return false;
    }
    let Some(WVal::Word(xs)) = weval(ctx, &st.tab, st, &w_env(ctx), w, 1000) else { return false };
    let held = st.tab.clone().w_atom_k(&st.known_div_rem, &st.var_to_term, r);
    st.tab.find_sum(&xs) == Some(held)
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
        if let Some((w, n)) = ctx.mut_run_for(run_nm) {
            let mut ret_env = ctx.env.clone();
            if let Some(ref rnm) = ctx.fn_decl.result {
                ret_env.insert(rnm.clone(), SpecVal::Row(st_r.regs[&ctx.ret_reg].clone()));
            }
            check_ensure_mut(ctx, &ret_env, st_r, w, n, lo_e, hi_e, val_e, stream)?;
            continue;
        }
        if check_ensure_bytes_w(ctx, st_r, run_nm, lo_e, hi_e, val_e) {
            continue;
        }
        let Some(&out_len) = ctx.out_len.get(run_nm) else {
            return Err(format!("ensures names unknown out buffer `{run_nm}`"));
        };
        let each_outer = val_e.as_list().and_then(|val_items| {
            if val_items.len() >= 2 && val_items[0].as_atom() == Some("call") {
                let f_name = val_items[1].as_atom()?;
                if is_each_def(ctx, DEEP, f_name) {
                    Some((f_name, &val_items[2..]))
                } else {
                    None
                }
            } else {
                None
            }
        });
        let mut ret_env = ctx.env.clone();
        if let Some(ref rnm) = ctx.fn_decl.result {
            ret_env.insert(rnm.clone(), SpecVal::Row(st_r.regs[&ctx.ret_reg].clone()));
        }
        let Some((outer_f, outer_args)) = each_outer else {
            // Explicit list / `++` / `ifx` / non-`each` `def` ensures, matching `Core.lean:symEnsureList`.
            let rows = eval_slist(ctx, 100, out_len, &ret_env, st_r, val_e, stream)?;
            let lo_v = eval_sexpr_num(ctx, lo_e, &ret_env, st_r, Some(stream))?;
            let hi_v = eval_sexpr_num(ctx, hi_e, &ret_env, st_r, Some(stream))?;
            let rlen = r_const_u64(rows.len() as u64);
            entail(&st_r.facts, &lo_v, stream)?;
            entail(&st_r.facts, &r_sub(&r_sub(&hi_v, &lo_v), &rlen), stream)?;
            entail(&st_r.facts, &r_sub(&r_add(&lo_v, &rlen), &hi_v), stream)?;
            entail(&st_r.facts, &r_sub(&r_const_u64(out_len as u64), &hi_v), stream)?;
            for (k, v) in rows.iter().enumerate() {
                let place = r_add(&lo_v, &r_const_u64(k as u64));
                let Some(x) = wrote_at_with(&st_r.facts, &st_r.wrote, run_nm, &place) else {
                    return Err("an `ensures`: a byte of the run is not known written".to_string());
                };
                entail_eq(&st_r.facts, &x, v, stream)?;
            }
            continue;
        };
        let (f_name, vs) = resolve_each_call(
            ctx,
            "an `ensures`: no list made thing by thing",
            DEEP,
            &ret_env,
            st_r,
            outer_f,
            outer_args,
            stream,
        )?;
        let Some((params, x_var, body, hi_n, eb)) = each_of_strided(ctx, f_name, vs.len()) else {
            return Err("an `ensures`: no list made thing by thing".to_string());
        };
        let Some(byte_len) = hi_n.checked_mul(eb) else {
            return Err("ensures list longer than output buffer".to_string());
        };
        if byte_len > out_len {
            return Err("ensures list longer than output buffer".to_string());
        }
        let held = st_r.ranges.iter().find(|rg| rg.run_name == *run_nm).cloned();
        let matched_range = held.clone().filter(|rg| rg.f_name == f_name);
        if let Some(ref rg) = matched_range {
            if vs != rg.args {
                return Err("ensures range arguments do not match loop place".to_string());
            }
            if eb != rg.elem_bytes {
                return Err("ensures element width disagrees with written range".to_string());
            }
        }
        let equiv_range = held.filter(|rg| {
            matched_range.is_none() && rg.from_start && st_r.wrote.iter().all(|(run, _, _)| run != run_nm)
        });
        if let Some(rg) = equiv_range {
            let Some((params_r, x_r, body_r, hi_r, eb_r)) =
                each_of_strided(ctx, &rg.f_name, rg.args.len())
            else {
                return Err("ensures written range is not an `(each ... 0 hi)` list".to_string());
            };
            if hi_n != hi_r || eb != eb_r || eb_r != rg.elem_bytes || byte_len > out_len {
                return Err("ensures list length or width disagrees with written range".to_string());
            }
            for a in &rg.args {
                if let SpecVal::Row(r) = a {
                    if !r_var_idx(r).is_some_and(|vi| st_r.word32_vars.contains(&vi)) {
                        entail(&st_r.facts, r, stream)?;
                    }
                }
            }
            let _ = entail_range_bounds(ctx, lo_e, hi_e, byte_len, st_r, stream)?;
            entail(&st_r.facts, &r_sub(&rg.lo_row, &r_const_u64(hi_n as u64)), stream)?;
            if hi_n > 0 {
                let bound = Int::from(1u128 << (8 * eb));
                let check_one = |idx_v: Row,
                                 mut st_eq: SymState,
                                 stream: &mut ProofStream<'_>|
                 -> Result<(), String> {
                    let mut env_r: HashMap<String, SpecVal> = params_r
                        .iter()
                        .cloned()
                        .zip(rg.args.iter().cloned())
                        .collect();
                    env_r.insert(x_r.to_string(), SpecVal::Row(idx_v.clone()));
                    let res_r = eval_sexpr_assume(ctx, body_r, &env_r, &mut st_eq, Some(stream))?;
                    let v_r = match res_r {
                        SpecVal::Row(r) => r,
                        c_r @ SpecVal::Call(_, _) => {
                            let bv = r_var(st_eq.nvars);
                            st_eq.nvars += 1;
                            st_eq.facts.push(bv.clone());
                            st_eq.facts.push(r_sub(&r_const(&bound - Int::one()), &bv));
                            st_eq.eqs.insert(0, (c_r.clone(), SpecVal::Row(bv.clone())));
                            st_eq.defined_nat.insert(0, (c_r, Some(bound.clone())));
                            bv
                        }
                        other => {
                            return Err(format!(
                                "ensures written range element is no number ({other:?})"
                            ));
                        }
                    };
                    let mut env_e: HashMap<String, SpecVal> = params
                        .iter()
                        .cloned()
                        .zip(vs.iter().cloned())
                        .collect();
                    env_e.insert(x_var.to_string(), SpecVal::Row(idx_v));
                    let res_e = eval_sexpr(ctx, body, &env_e, &mut st_eq, Some(stream))?;
                    match res_e {
                        SpecVal::Row(v_e) => entail_eq(&st_eq.facts, &v_r, &v_e, stream)?,
                        c_e @ SpecVal::Call(_, _) => {
                            expand_eq(ctx, &c_e, &SpecVal::Row(v_r), &mut st_eq, stream)?;
                        }
                        other => {
                            return Err(format!("ensures list element is no number ({other:?})"));
                        }
                    }
                    Ok(())
                };
                if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "each") {
                    if hi_n > 32 {
                        return Err("each is only for ranges of at most 32 elements".to_string());
                    }
                    stream.pos += 1;
                    for k in 0..hi_n {
                        check_one(r_const_u64(k as u64), st_r.clone(), stream)?;
                    }
                } else {
                    let mut st_eq = st_r.clone();
                    let idx_v = r_var(st_eq.nvars);
                    st_eq.nvars += 1;
                    st_eq.facts.push(idx_v.clone());
                    st_eq.facts.push(r_sub(&r_const_u64((hi_n - 1) as u64), &idx_v));
                    check_one(idx_v, st_eq, stream)?;
                }
            }
            continue;
        }
        let lo_v = entail_range_bounds(ctx, lo_e, hi_e, byte_len, st_r, stream)?;
        if let Some(rg) = matched_range {
            let mut tail_k: usize = 0;
            if eb == 1 && *run_nm == rg.run_name {
                let cap = hi_n.min(64);
                if rg.from_start {
                    while tail_k < cap
                        && wrote_at(&st_r.wrote, run_nm, &r_const_u64((hi_n - 1 - tail_k) as u64)).is_some()
                    {
                        tail_k += 1;
                    }
                } else {
                    while tail_k < cap
                        && wrote_at(&st_r.wrote, run_nm, &r_const_u64(tail_k as u64)).is_some()
                    {
                        tail_k += 1;
                    }
                }
            }
            let done_goal = if rg.from_start {
                r_sub(&rg.lo_row, &r_const_u64((hi_n - tail_k) as u64))
            } else {
                r_sub(&r_const_u64(tail_k as u64), &rg.lo_row)
            };
            entail(&st_r.facts, &done_goal, stream)?;
            if *run_nm != rg.run_name {
                return Err("ensures names a different out buffer than loop place".to_string());
            }
            if tail_k > 0 {
                let start_off = if rg.from_start { hi_n - tail_k } else { 0 };
                filled_bytes(
                    ctx,
                    run_nm,
                    params,
                    &vs,
                    x_var,
                    body,
                    &r_const_u64(start_off as u64),
                    1,
                    false,
                    tail_k,
                    st_r,
                    stream,
                )?;
            }
        } else {
            let start = if eb == 1 { lo_v } else { r_const_i64(0) };
            let use_spec = has_seq_held(st_r);
            filled_bytes(ctx, run_nm, params, &vs, x_var, body, &start, eb, use_spec, hi_n, st_r, stream)?;
        }
    }
    let range = &ctx.fn_decl.ret_range;
    let below_2_32 = range.lo == 0 && range.hi == Some(W32_U64);
    if !(below_2_32 && is_word32_row(st_r, &st_r.regs[&ctx.ret_reg])) {
        for goal in range.rows(&st_r.regs[&ctx.ret_reg]) {
            entail(&st_r.facts, &goal, stream)?;
        }
    }
    for (ob_run, ob_off, ob_sz, ob_bd) in &ctx.fn_decl.out_bounds {
        let mut matched = false;
        for (o_nm, _o_reg, o_n) in &ctx.outs_list {
            if o_nm != ob_run {
                continue;
            }
            matched = true;
            if !ob_off.checked_add(*ob_sz).is_some_and(|end| end <= *o_n) {
                return Err("outbelow extends past its output run".to_string());
            }
            if !matches!(ob_sz, 1 | 2 | 4 | 8) {
                return Err("outbelow width must be 1, 2, 4, or 8".to_string());
            }
            let mut sum_ok = Some(r_const_i64(0));
            let mut mul = Int::one();
            for k in 0..*ob_sz {
                if let Some(b_row) = wrote_at_with(&st_r.facts, &st_r.wrote, o_nm, &r_const_u64((ob_off + k) as u64)) {
                    let prev = sum_ok.take().unwrap();
                    sum_ok = Some(r_add(&prev, &r_scale(&mul, &b_row)));
                    mul *= 256u32;
                } else {
                    sum_ok = None;
                    break;
                }
            }
            if let Some(rv) = sum_ok {
                entail(&st_r.facts, &r_sub(&r_const(ob_bd - Int::one()), &rv), stream)?;
            } else {
                let rg_ok = st_r.ranges.iter().any(|rg| {
                    rg.run_name == *o_nm
                        && rg.from_start
                        && rg.elem_bytes == *ob_sz
                        && rg.bounds.iter().any(|(o2, bd2)| o2 == ob_off && bd2 <= ob_bd)
                        && st_r.facts.plain(&r_sub(
                            &r_scale_i64(*ob_sz as i64, &rg.lo_row),
                            &r_const_u64((ob_off + ob_sz) as u64),
                        ))
                });
                if !rg_ok {
                    return Err("an output field bound (`outbelow`) was not shown at return".to_string());
                }
            }
        }
        if !matched {
            return Err("outbelow names an unknown output run".to_string());
        }
    }
    if let Some(ret_e) = ctx.fn_decl.returns.as_ref().filter(|e| !returns_word(ctx, st_r, e)) {
        let want = eval_sexpr(ctx, ret_e, &ctx.env, st_r, Some(stream))?;
        let rv = SpecVal::Row(st_r.regs[&ctx.ret_reg].clone());
        expand_eq(ctx, &want, &rv, st_r, stream)?;
    }
    if !ctx.fn_decl.post_facts.is_empty() {
        let penv = ret_post_env(ctx, st_r);
        for pf in &ctx.fn_decl.post_facts {
            check_fact(ctx, pf, &penv, st_r, stream)?;
        }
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

fn check_frame_restored(
    ctx: &FnCtx<'_>,
    st: &SymState,
    stream: &mut ProofStream<'_>,
    what: &str,
) -> Result<(), String> {
    entail_eq(&st.facts, &st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg], stream)?;
    if st.marks[ctx.sp_reg] {
        return Err(format!("at {what} stack pointer may depend on values kept out of the trace"));
    }
    if ctx.is_arm {
        entail_eq(&st.facts, &st.regs["x30"], &ctx.entry_regs["x30"], stream)?;
        if st.marks["x30"] {
            return Err(format!("at {what} link register x30 may depend on values kept out of the trace"));
        }
    }
    for r in &ctx.callee_saved {
        entail_eq(&st.facts, &st.regs[r], &ctx.entry_regs[r], stream)?;
    }
    for &vr in &ctx.callee_saved_vec {
        if !st.vec_intact.contains(&vr) {
            return Err(format!("at {what} callee-saved vector register v{vr} was modified"));
        }
    }
    Ok(())
}

fn check_return_invariants(
    ctx: &FnCtx<'_>,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    check_frame_restored(ctx, st, stream, "return")?;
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
            st.stack_at = Some(cur_sig);
        }
        st.frame_w.clear();
        st.frame_b.clear();
        st.frame_runs.clear();
        st.frame_runs_clean.clear();
        st.keep_out_muts();
    } else {
        st.stack_at = None;
        let sp_c = sp_off_now
            .c
            .to_i64()
            .ok_or_else(|| "stack pointer offset out of i64".to_string())?;
        let low = ctx
            .fn_decl
            .stack
            .checked_neg()
            .ok_or_else(|| "stack budget overflow".to_string())?;
        if !(low <= sp_c && sp_c <= 0) {
            return Err(format!(
                "stack pointer offset {sp_c} outside declared frame [{low}, 0]"
            ));
        }
        st.prune_below_sp(sp_c);
        st.spill.retain(|k, _| {
            if k.v.is_empty() {
                k.c.to_i64().map_or(false, |o| o >= sp_c)
            } else {
                true
            }
        });
    }
    Ok(())
}

fn check_disj_place_clean(
    ctx: &FnCtx<'_>,
    pl: &Place,
    reg_clean: &dyn Fn(&str) -> bool,
    frame_clean: &dyn Fn(i64) -> bool,
    kind: &str,
) -> Result<(), String> {
    let clean_name = |x: &str| {
        if let Some((_, rn)) = pl.names.iter().find(|(nm, _)| nm == x) {
            reg_clean(rn)
        } else if let Some((_, o)) = pl.frame_vars.iter().find(|(nm, _)| nm == x) {
            frame_clean(*o)
        } else {
            fn_env_arg(ctx.fn_decl, x) && !ctx.hidden.contains(x)
        }
    };
    for fct in &pl.facts {
        if sexpr_has_or(fct) && !sexpr_names_ok(fct, &clean_name) {
            return Err(format!(
                "at the {kind} {} a disjunctive invariant may only depend on values allowed in the trace",
                pl.pc
            ));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn onward(
    ctx: &FnCtx<'_>,
    trunk: bool,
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
                return check_arrival(ctx, pl, first_j, &mut st, stream, "join place").map(drop);
            }
            let first_j = build_join_first(ctx, base_st, &st, pl)?;
            check_disj_place_clean(
                ctx,
                pl,
                &|r| !first_j.marks.get(r).copied().unwrap_or(true),
                &|o| {
                    !first_j
                        .gen_slot_marks
                        .get(&o)
                        .copied()
                        .unwrap_or_else(|| first_j.stack_mem.get(&o).map_or(true, |(_, m)| *m))
                },
                "join place",
            )?;
            check_arrival(ctx, pl, &first_j, &mut st, stream, "join place")?;
            let gj0 = generalize_state(ctx, pl, &first_j);
            let penv2 = build_place_env(ctx, pl, &gj0, "join place")?;
            let mut gjs = assume_facts_many(ctx, &pl.facts, &penv2, vec![gj0], stream)?;
            for gj in &mut gjs {
                suppose_cells(ctx, pl, gj)?;
                for pw in &pl.wrote {
                    suppose_wrote(ctx, pw, &penv2, gj, stream)?;
                }
                suppose_mut(ctx, pl, &penv2, gj, stream)?;
            }
            let mut next_jstack = jstack.clone();
            next_jstack.insert(pc);
            for gj in gjs {
                explore(ctx, false, base_st, seen, &next_jstack, jdone, gj, pc, stream, fuel)?;
            }
            jdone.insert(pc, first_j);
            return Ok(());
        }
        // Loop place: check ALL active enclosing loop entries (`Core.lean:seen.find?`)!
        if let Some(entry) = seen.iter().rev().find(|e| e.pc == pc) {
            return arrive_loop(ctx, pl, entry, &mut st, stream);
        }
        // First arrival at this loop place: check invariants, generalize, push onto `seen`.
        let marked = place_marked_set(ctx, pl);
        let marked_frame = place_marked_frame_set(ctx, pl);
        check_disj_place_clean(
            ctx,
            pl,
            &|r| !st.marks.get(r).copied().unwrap_or(true) && !marked.contains(r),
            &|o| !st.stack_mem.get(&o).map_or(true, |(_, m)| *m) && !marked_frame.contains(&o),
            "place",
        )?;
        check_place_clauses(ctx, pl, &st, "place")?;
        place_shown(ctx, pl, &mut st, stream, "place")?;

        let mut first_snap = st.clone();
        snapshot_marks(ctx, pl, &st, &mut first_snap, |_, _| true);
        first_snap.keep_outputs(&ctx.outs_list, |run| pl.carries(run));
        first_snap.muts.retain(|k, _| keeps_mut(ctx, pl, k));
        first_snap.frame_w.retain(|&o, _| !pl.is_dropped_frame(o));
        first_snap.frame_b.retain(|&o, _| !pl.is_dropped_frame(o));
        first_snap.frame_runs.retain(|fr| !pl.is_dropped_frame_run(fr.off, fr.byte_len()));
        let mut kept_vec = HashMap::new();
        for &vr in &pl.keep_vec {
            let ids = st.vec.get(&vr).ok_or_else(|| {
                format!("at place {} vector register {vr} is not initialized", pl.pc)
            })?;
            if (ids.len() != 4 && ids.len() != 16) || ids.iter().any(|&id| id >= st.tab.arr.len()) {
                return Err(format!(
                    "at place {} vector register {vr} is not initialized",
                    pl.pc
                ));
            }
            kept_vec.insert(vr, ids.clone());
        }
        first_snap.vec = kept_vec;

        let pst0 = generalize_state(ctx, pl, &first_snap);
        let penv2 = build_place_env(ctx, pl, &pst0, "place")?;
        let mut psts = assume_facts_many(ctx, &pl.facts, &penv2, vec![pst0], stream)?;
        for pst in &mut psts {
            suppose_cells(ctx, pl, pst)?;
            for pw in &pl.wrote {
                suppose_wrote(ctx, pw, &penv2, pst, stream)?;
            }
            suppose_mut(ctx, pl, &penv2, pst, stream)?;
        }
        let mut branches = Vec::with_capacity(psts.len());
        for mut pst in psts {
            let dec_val = if let Some(ref dec_e) = pl.decreases {
                let dr = eval_sexpr_num(ctx, dec_e, &penv2, &mut pst, Some(stream))?;
                entail(&pst.facts, &dr, stream)?;
                Some(dr)
            } else {
                None
            };
            branches.push((pst, dec_val));
        }

        for (pst, dec_val) in branches {
            let mut next_seen = seen.to_vec();
            next_seen.push(LoopSeen { pc, dec: dec_val, first: first_snap.clone() });
            let inner_base = pst.clone();
            let empty_jstack = HashSet::new();
            let mut inner_jdone = HashMap::new();
            explore(ctx, true, &inner_base, &next_seen, &empty_jstack, &mut inner_jdone, pst, pc, stream, fuel)?;
        }
        return Ok(());
    }

    explore(ctx, trunk, base_st, seen, jstack, jdone, st, pc, stream, fuel)
}

#[allow(clippy::too_many_arguments)]
fn explore(
    ctx: &FnCtx<'_>,
    trunk: bool,
    base_st: &SymState,
    seen: &[LoopSeen],
    jstack: &HashSet<u64>,
    jdone: &mut HashMap<u64, SymState>,
    mut st: SymState,
    mut pc: u64,
    stream: &mut ProofStream<'_>,
    mut fuel: usize,
) -> Result<(), String> {
    let mut cur_base = base_st.clone();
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
                let cenv = build_env_from_bindings(ctx, &chk.names, &chk.frame_vars, &chk_st, pc, "check")?;
                for fct in &chk.facts {
                    check_fact(ctx, fct, &cenv, &mut chk_st, stream)?;
                }
            }
        }
        if trunk && jdone.is_empty() {
            cur_base = st.clone();
        }

        let ins_toks = parse_row(row_text)?;
        let Some((row, bind)) = ctx.table.find(&ins_toks) else {
            return Err(format!("no table row matches `{row_text}`"));
        };
        check_instr_need(ctx, need_opt.as_deref())?;

        let mut next_pc = nxt;
        for stmt in &row.effect {
            match stmt {
                EffStmt::Nothing => {}
                EffStmt::Syscall => {
                    return Err("system calls are not allowed in a pure function".to_string());
                }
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
                                    if dst == ctx.sp_reg {
                                        return Err("conditional select into the stack pointer is not supported".to_string());
                                    }
                                    let ra = reg_name_from_bind(&bind, ra_tok);
                                    let rb = reg_name_from_bind(&bind, rb_tok);
                                    let (frel, mk_flag) = resolve_flag(&st, cond_flag, "select")?;
                                    let mk_ra = *st
                                        .marks
                                        .get(&ra)
                                        .ok_or_else(|| format!("unknown select register `{ra}`"))?;
                                    let mk_rb = *st
                                        .marks
                                        .get(&rb)
                                        .ok_or_else(|| format!("unknown select register `{rb}`"))?;
                                    let mk_out = mk_flag || mk_ra || mk_rb;
                                    let mut live_sel = split_on_flag(&st, frel, stream)?;
                                    let Some((last_t, last_wf, last_nq)) = live_sel.pop() else {
                                        return Ok(());
                                    };
                                    let pick = |f_t: bool| {
                                        if f_t == want { st.regs[&ra].clone() } else { st.regs[&rb].clone() }
                                    };
                                    for (f_t, wf, nq) in live_sel {
                                        let mut st_w = st.clone();
                                        st_w.facts.extend_rows(wf);
                                        if let Some(d) = nq {
                                            st_w.neq.push(d);
                                        }
                                        st_w.regs.insert(dst.clone(), pick(f_t));
                                        st_w.marks.insert(dst.clone(), mk_out);
                                        if mk_out {
                                            st_w.low_clean.remove(&dst);
                                        }
                                        settle_stack_at(ctx, &mut st_w, stream)?;
                                        onward(ctx, false, &cur_base, seen, jstack, jdone, st_w, nxt, stream, fuel)?;
                                    }
                                    let last_val = pick(last_t);
                                    st.facts.extend_rows(last_wf);
                                    if let Some(d) = last_nq {
                                        st.neq.push(d);
                                    }
                                    st.regs.insert(dst.clone(), last_val);
                                    st.marks.insert(dst.clone(), mk_out);
                                    if mk_out {
                                        st.low_clean.remove(&dst);
                                    }
                                    settle_stack_at(ctx, &mut st, stream)?;
                                    if ctx.proof.places.contains_key(&nxt) {
                                        let nxt_base = if trunk && jdone.is_empty() { st.clone() } else { cur_base.clone() };
                                        return onward(ctx, trunk, &nxt_base, seen, jstack, jdone, st, nxt, stream, fuel);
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
                                st.flags_zf = assign_flag(val_tv, "zf")?;
                                st.flag_mark_zf = mk;
                            } else if rname == "cf" {
                                st.flags_cf = assign_flag(val_tv, "cf")?;
                                st.flag_mark_cf = mk;
                            } else {
                                let val = val_tv.into_row("register set")?;
                                if ctx.promises_words {
                                    note_word(&mut st, &val);
                                }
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
                            let addr = eval_store_addr(ctx, largs, &bind, &mut st, stream, "mem32")?;
                            sym_store4(ctx, &mut st, &addr, &val, !mk, stream)?;
                        }
                        EffExpr::Call(lf, largs) if lf == "mem64" => {
                            let val = val_tv.into_row("mem64 store")?;
                            let addr = eval_store_addr(ctx, largs, &bind, &mut st, stream, "mem64")?;
                            let off_row = r_sub(&addr, &ctx.entry_regs[ctx.sp_reg]);
                            if off_row.v.is_empty() {
                                let o = off_row.c.to_i64().ok_or("mem64 stack offset out of i64")?;
                                check_frame_store_bounds(ctx, &st, o, 8, "mem64")?;
                                st.spill.clear();
                                st.invalidate_frame_range(o, 8);
                                st.stack_mem.insert(o, (val, mk));
                            } else if let Some((w, off, cnt)) = find_in_runs(&addr, &ctx.outs_list) {
                                sym_store8_out(ctx, &mut st, w, cnt, &off, &val, !mk, stream)?;
                            } else {
                                return Err("mem64 store address does not fall in stack frame or output buffer".to_string());
                            }
                        }
                        EffExpr::Call(lf, largs) if lf == "mem8" => {
                            let val = val_tv.into_row("mem8 store")?;
                            let addr = eval_store_addr(ctx, largs, &bind, &mut st, stream, "mem8")?;
                            let off_row = r_sub(&addr, &ctx.entry_regs[ctx.sp_reg]);
                            if off_row.v.is_empty() {
                                if let Some(o) = off_row.c.to_i64() {
                                    check_frame_store_bounds(ctx, &st, o, 1, "mem8")?;
                                    entail(&st.facts, &val, stream)?;
                                    entail(&st.facts, &r_sub(&r_const_i64(255), &val), stream)?;
                                    st.spill.clear();
                                    st.invalidate_frame_range(o, 1);
                                    st.frame_b.insert(o, val);
                                    continue;
                                }
                            }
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
                                    st.frame_b.clear();
                                    st.frame_runs.clear();
                                    st.frame_runs_clean.clear();
                                    st.keep_out_muts();
                                    continue;
                                }
                                return Err("mem8 store address does not fall in any output buffer".to_string());
                            };
                            if let Some(w_idx) = ctx.outs_list.iter().position(|(nm, _, _)| nm == &onm) {
                                if ctx.mut_run(w_idx) {
                                    let Some((mv, bc)) = st.muts.get(&MutKey::Out(w_idx)).cloned() else {
                                        return Err("a mutable byte run is not available at this point".to_string());
                                    };
                                    let out_sz = ctx.out_len[&onm];
                                    if out_sz == 0 {
                                        return Err("mem8 store to zero-length output buffer".to_string());
                                    }
                                    entail(&st.facts, &off, stream)?;
                                    let hi_row = r_sub(&r_const(Int::from(out_sz) - Int::one()), &off);
                                    entail(&st.facts, &hi_row, stream)?;
                                    entail(&st.facts, &val, stream)?;
                                    entail(&st.facts, &r_sub(&r_const_u64(255), &val), stream)?;
                                    st.facts.push(off.clone());
                                    st.facts.push(hi_row);
                                    st.muts.insert(MutKey::Out(w_idx), (SpecVal::Put(Box::new(mv), off, val, !mk), bc));
                                    st.intact.remove(&w_idx);
                                    st.spill.clear();
                                    continue;
                                }
                                if st.wrote_w.keys().any(|&(ww, _)| ww == w_idx) {
                                    return Err("mem8 byte store to a run that also has word writes".to_string());
                                }
                                st.intact.remove(&w_idx);
                            }
                            st.spill.clear();
                            let out_sz = ctx.out_len[&onm];
                            if out_sz == 0 {
                                return Err("mem8 store to zero-length output buffer".to_string());
                            }
                            entail(&st.facts, &off, stream)?;
                            entail(&st.facts, &r_sub(&r_const(Int::from(out_sz) - Int::one()), &off), stream)?;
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
                            below_ranges(&st, &onm, &off, 1, stream)?;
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
                    // Tail call (`jmp callee` / `b callee`): mirrors `Core.lean:tailFits` + `symTail`
                    // by delegating to `do_sym_call(..., is_tail=true)` followed by `check_return_split`,
                    // so every caller postcondition (`ensuresw`, `ensures`, `ret_range`, `returns`,
                    // `split`, and `result_follows_trace`) is checked through the single return path.
                    let tail_callee: Option<&FnDecl> =
                        if cond.is_none() && tval_str != ctx.fn_decl.name && parse_int(&tval_str).is_err() {
                            ctx.proven.get(&tval_str)
                        } else {
                            None
                        };
                    if let Some(c) = tail_callee {
                        if (c.machine == "arm64") != ctx.is_arm {
                            return Err(format!("tail callee `{tval_str}` targets a different machine"));
                        }
                        if !c.post_facts.is_empty() || !ctx.fn_decl.post_facts.is_empty() {
                            return Err(format!("tail call with `postfact` not supported"));
                        }
                        let c_keeps = callee_keeps_set(ctx.is_arm, c);
                        let c_ret_reg = callee_ret_reg(ctx.is_arm, c);
                        if c_ret_reg != ctx.ret_reg {
                            return Err(format!(
                                "tail callee `{tval_str}` returns in `{c_ret_reg}`, expected `{}`",
                                ctx.ret_reg
                            ));
                        }
                        for r in &ctx.callee_saved {
                            if !c_keeps.contains(r) {
                                return Err(format!("tail callee `{tval_str}` does not preserve `{r}`"));
                            }
                        }
                        let c_kv_set = callee_keeps_vec_set(ctx.is_arm, c);
                        for &vr in &ctx.callee_saved_vec {
                            if !c_kv_set.contains(&vr) {
                                return Err(format!("at tail call callee-saved vector register v{vr} not preserved"));
                            }
                        }
                        check_frame_restored(ctx, &st, stream, "tail call")?;
                        tail_frame_operands_ok(ctx, c, &st)?;
                        let mut gs = do_sym_call(ctx, c, &tval_str, st, 0, 0, true, stream)?;
                        let mut st = gs.pop().ok_or("tail call produced no state")?;
                        if result_follows_trace(ctx) && st.marks[&ctx.ret_reg] {
                            return Err("at a tail call, the returned value may depend on data kept out of the trace".to_string());
                        }
                        check_return_split(ctx, &mut st, stream, 8)?;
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
                    let (frel, mk_flag) = resolve_flag(&st, cond_flag, "jump")?;
                    if mk_flag {
                        return Err("jump on a flag that may depend on values kept out of the trace".to_string());
                    }
                    let mut live_ways = split_on_flag(&st, frel, stream)?;
                    let Some((last_t, last_wf, last_nq)) = live_ways.pop() else {
                        return Ok(());
                    };
                    for (f_t, wf, nq) in live_ways {
                        let dest = if f_t == want { target } else { nxt };
                        let mut st_w = st.clone();
                        st_w.facts.extend_rows(wf);
                        if let Some(d) = nq {
                            st_w.neq.push(d);
                        }
                        settle_stack_at(ctx, &mut st_w, stream)?;
                        onward(ctx, false, &cur_base, seen, jstack, jdone, st_w, dest, stream, fuel)?;
                    }
                    let last_dest = if last_t == want { target } else { nxt };
                    st.facts.extend_rows(last_wf);
                    if let Some(d) = last_nq {
                        st.neq.push(d);
                    }
                    settle_stack_at(ctx, &mut st, stream)?;
                    if ctx.proof.places.contains_key(&last_dest) {
                        let nxt_base = if trunk && jdone.is_empty() { st.clone() } else { cur_base.clone() };
                        return onward(ctx, trunk, &nxt_base, seen, jstack, jdone, st, last_dest, stream, fuel);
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
                    let req_al: i64 = if ctx.is_arm { 16 } else { 8 };
                    if sp_c.rem_euclid(req_al) != 0 {
                        return Err(format!("at a call, the stack offset from entry must be a known multiple of {req_al} bytes"));
                    }
                    let mut gs = do_sym_call(
                        ctx,
                        c,
                        &callee_nm,
                        st,
                        sp_c,
                        if ctx.is_arm { 0 } else { 8 },
                        false,
                        stream,
                    )?;
                    let Some(last_g) = gs.pop() else {
                        return Ok(());
                    };
                    if gs.is_empty() {
                        st = last_g;
                    } else {
                        for mut g in gs {
                            settle_stack_at(ctx, &mut g, stream)?;
                            onward(ctx, false, &cur_base, seen, jstack, jdone, g, next_pc, stream, fuel)?;
                        }
                        let mut g_last = last_g;
                        settle_stack_at(ctx, &mut g_last, stream)?;
                        let nxt_base = if trunk && jdone.is_empty() {
                            g_last.clone()
                        } else {
                            cur_base.clone()
                        };
                        return onward(ctx, trunk, &nxt_base, seen, jstack, jdone, g_last, next_pc, stream, fuel);
                    }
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
            let nxt_base = if trunk && jdone.is_empty() { st.clone() } else { cur_base.clone() };
            return onward(ctx, trunk, &nxt_base, seen, jstack, jdone, st, next_pc, stream, fuel);
        }
        pc = next_pc;
    }
}

fn verify_fn_pass(
    table: &Table,
    defs: &HashMap<String, DefDecl>,
    proven: &HashMap<String, FnDecl>,
    fn_decl: &FnDecl,
    proof: &ProofSection,
    hidden_override: Option<HashSet<String>>,
    result_pass: bool,
) -> Result<(), String> {
    validate_calling_conv(fn_decl)?;
    let is_arm = fn_decl.machine == "arm64";
    let reg_names = if is_arm { ARM_REGS } else { X86_REGS };
    let mut has_select = false;
    for (_, _, row_text) in fn_decl.instrs.values() {
        if let Ok(ins_toks) = parse_row(row_text) {
            if let Some((row, _)) = table.find(&ins_toks) {
                if row.effect.len() == 1 {
                    if let EffStmt::Set(_, EffExpr::Call(rf, rargs)) = &row.effect[0] {
                        if rf == "select" && rargs.len() == 3 {
                            has_select = true;
                            break;
                        }
                    }
                }
            }
        }
    }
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

    if arg_reg_idx_by_name.len() != fn_decl.args.len() {
        return Err("duplicate argument name".to_string());
    }
    // Only numbers and byte inputs bind scalar names (Core.symEnvIn).
    // Word inputs belong to w_env; entry conditions use registers.
    let mut env: HashMap<String, SpecVal> = HashMap::new();
    let mut buf_base: HashMap<String, Row> = HashMap::new();
    let mut buf_len: HashMap<String, Row> = HashMap::new();
    let mut buf_clean: HashMap<String, bool> = HashMap::new();
    let mut out_base: HashMap<String, Row> = HashMap::new();
    let mut out_len: HashMap<String, usize> = HashMap::new();
    let mut outs_list: Vec<(String, usize, usize)> = Vec::new();
    let mut fixeds_list: Vec<(String, usize, usize)> = Vec::new();
    let mut inouts_list: Vec<(String, usize, usize)> = Vec::new();
    let mut regions_list: Vec<(usize, RegionLen)> = Vec::new();

    for (idx, a) in fn_decl.args.iter().enumerate() {
        let areg = &arg_regs[idx];
        let ridx = reg_to_idx[areg];
        match &a.kind {
            ArgKind::Bytes(alen) => {
                env.insert(a.name.clone(), SpecVal::Buf(a.name.clone()));
                buf_base.insert(a.name.clone(), regs[areg].clone());
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
                let Some(&lidx) = arg_reg_idx_by_name.get(alen) else {
                    return Err(format!("bytes arg `{}` names unknown length arg `{alen}`", a.name));
                };
                regions_list.push((ridx, RegionLen::Reg(lidx)));
            }
            ArgKind::BytesConst(cnt) => {
                env.insert(a.name.clone(), SpecVal::Buf(a.name.clone()));
                buf_base.insert(a.name.clone(), regs[areg].clone());
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
                regions_list.push((ridx, RegionLen::Const(*cnt)));
            }
            ArgKind::Out(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad out len: {e}"))?;
                out_base.insert(a.name.clone(), regs[areg].clone());
                out_len.insert(a.name.clone(), cnt);
                outs_list.push((a.name.clone(), ridx, cnt));
                buf_clean.insert(a.name.clone(), true);
            }
            ArgKind::Inout(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad inout len: {e}"))?;
                let w_idx = outs_list.len();
                env.insert(a.name.clone(), SpecVal::InRun(w_idx));
                out_base.insert(a.name.clone(), regs[areg].clone());
                out_len.insert(a.name.clone(), cnt);
                outs_list.push((a.name.clone(), ridx, cnt));
                inouts_list.push((a.name.clone(), ridx, cnt));
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
            }
            ArgKind::Fixed(cnt_s) => {
                let cnt: usize = cnt_s.parse().map_err(|e| format!("bad fixed len: {e}"))?;
                fixeds_list.push((a.name.clone(), ridx, cnt));
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
            }
            ArgKind::Number => {
                env.insert(a.name.clone(), SpecVal::Row(regs[areg].clone()));
            }
        }
        if !hidden.contains(&a.name) || !matches!(a.kind, ArgKind::Number) || fn_decl.is_region_len(&a.name) {
            marks.insert(areg.clone(), false);
        }
    }

    let mut word_runs = fixeds_list.clone();
    word_runs.extend_from_slice(&inouts_list);
    for &(r, _) in &regions_list {
        word_runs.push((String::new(), r, 0));
    }

    let mut callee_saved_vec: Vec<usize> = callee_keeps_vec_set(is_arm, fn_decl).into_iter().collect();
    callee_saved_vec.sort_unstable();

    let m64_plus_1 = pow2(64);
    for (a, reg) in fn_decl.args.iter().zip(&arg_regs) {
        match &a.kind {
            ArgKind::Bytes(alen) => {
                let Some(SpecVal::Row(len_row)) = env.get(alen) else {
                    return Err(format!("bytes arg `{}` length `{alen}` is not a number argument", a.name));
                };
                let len_row = len_row.clone();
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&buf_base[&a.name], &len_row)));
                buf_len.insert(a.name.clone(), len_row);
            }
            ArgKind::BytesConst(cnt) => {
                let len_row = r_const(Int::from(*cnt));
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&buf_base[&a.name], &len_row)));
                buf_len.insert(a.name.clone(), len_row);
            }
            ArgKind::Out(cnt_s) | ArgKind::Fixed(cnt_s) | ArgKind::Inout(cnt_s) => {
                let cnt = parse_int(cnt_s)?;
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&regs[reg], &r_const(cnt))));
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
    if let Some(ref scale) = fn_decl.scale {
        if !arg_names.contains(&scale.arg.as_str()) || hidden.contains(&scale.arg) {
            return Err("stack size must depend on a parameter listed in `trace depends on`".to_string());
        }
    }
    if fn_decl.stack > 0 {
        facts.push(r_sub(&regs[sp_reg], &r_const_i64(fn_decl.stack)));
    }

    let mut align_vars: HashMap<usize, Vec<Int>> = HashMap::new();
    for (aname, al) in &fn_decl.aligns {
        if let Some(&ridx) = arg_reg_idx_by_name.get(aname) {
            align_vars.entry(ridx).or_default().push(al.clone());
        }
    }
    {
        let sp_idx = reg_to_idx[sp_reg];
        align_vars.entry(sp_idx).or_default().push(Int::from(if is_arm { 16 } else { 8 }));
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
        defined_nat: Vec::new(),
        neq: Vec::new(),
        wrote: Vec::new(),
        ranges: Vec::new(),
        muts: HashMap::new(),
        mut_bytes: Vec::new(),
        byte_cache: HashMap::new(),
        div_cache: HashMap::new(),
        made: HashMap::new(),
        stack_mem: HashMap::new(),
        gen_slot_marks: HashMap::new(),
        tab: WordTab::new(),
        vec: HashMap::new(),
        vec_intact: callee_saved_vec.iter().copied().collect(),
        wrote_w: HashMap::new(),
        intact: (0..outs_list.len()).collect(),
        frame_w: HashMap::new(),
        frame_b: HashMap::new(),
        frame_runs: Vec::new(),
        frame_runs_clean: Vec::new(),
        spill: HashMap::new(),
        word32_vars: HashSet::new(),
        var_to_term: HashMap::new(),
        known_load: HashMap::new(),
        known_div_rem: HashMap::new(),
        known_calls: KnownMap::new(),
        known_record: Vec::new(),
        stack_at: None,
    };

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
        promises_words: !fn_decl.ensuresw.is_empty()
            || fn_decl.returns.as_ref().and_then(|e| e.as_list()?.get(1)?.as_atom()) == Some("number.le"),
        word_runs,
        arg_reg_idx_by_name,
        align_vars,
        hidden,
        result_pass,
        has_select,
    };
    if !ctx.inout_clauses_ok() {
        return Err("an `in-out` run cannot mix byte `ensures` with `ensuresW`, `outbelow`, or partial-range bounds".to_string());
    }
    state.muts = ctx.init_muts();

    for (aname, bound) in &fn_decl.below {
        if let Some(v) = ctx.entry_arg(aname) {
            state.facts.push(r_sub(&r_const(bound - Int::one()), v));
        }
    }
    for (aname, bound) in &fn_decl.atleast {
        if let Some(v) = ctx.entry_arg(aname) {
            state.facts.push(r_sub(v, &r_const(bound.clone())));
        }
    }
    for (k, terms) in &fn_decl.linpre {
        state.facts.push(linpre_row(k, terms, |nm| ctx.entry_arg(nm))?);
    }

    let mut stream = ProofStream::new(&proof.items);
    let base_st = state.clone();
    let empty_jstack = HashSet::new();
    let mut jdone = HashMap::new();
    explore(&ctx, true, &base_st, &[], &empty_jstack, &mut jdone, state, 0, &mut stream, MAX_STEPS)?;
    if !stream.finished() {
        return Err("the proof says more than is asked of it".to_string());
    }
    Ok(())
}

/// How many functions of the statement meet their contracts, with none assumed to.
#[cfg(test)]
pub fn verify_statement(table: &Table, stmt: &Statement, proofs: &HashMap<String, ProofSection>) -> Result<usize, String> {
    verify_after(table, stmt, proofs, HashMap::new())
}

/// The same, where these are known: the functions that are not there, with the contracts they are assumed to keep.
pub fn verify_after(
    table: &Table,
    stmt: &Statement,
    proofs: &HashMap<String, ProofSection>,
    mut proven: HashMap<String, FnDecl>,
) -> Result<usize, String> {
    if stmt.fns.is_empty() {
        return Err("the statement has no function".to_owned());
    }
    let stmt_fn_names: HashSet<&str> = stmt.fns.iter().map(|f| f.name.as_str()).collect();
    for pname in proofs.keys() {
        if !stmt_fn_names.contains(pname.as_str()) {
            return Err(format!("proof section `for {pname}` names no function in statement"));
        }
    }
    for fn_decl in &stmt.fns {
        if proven.contains_key(&fn_decl.name) {
            return Err(format!("two functions are named `{}`", fn_decl.name));
        }
        for w in &fn_decl.needs {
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
            if !row.ways.iter().any(|w| w.need == *need_opt) {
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
        verify_fn_pass(table, &stmt.defs, &proven, fn_decl, proof, None, false)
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

/// What is said when so many functions meet their contracts: `shown`, or the contracts that others have to keep for that.
pub fn said(functions: usize, required: &[Vec<u8>]) -> String {
    let ids: Vec<_> = required.iter().map(|text| contract_id(text)).collect();
    match ids.is_empty() {
        true => format!("shown ({functions} function{}, verify2)", if functions == 1 { "" } else { "s" }),
        false => format!("requires {}", ids.join(" ")),
    }
}

/// The verdict on the functions of a statement, if those that are assumed to keep the contracts in `texts` do.
pub fn verify_files(statement_path: &Path, proof_path: &Path, texts: &[Vec<u8>]) -> Result<String, String> {
    let stmt = parse_statement(statement_path)?;
    let table = Table::of_machine(stmt.fns.iter().any(|f| f.machine == "arm64"))?;
    let known = assumed::contracts(&table, &stmt.defs, &stmt.assumed, texts)?;
    Ok(said(verify_after(&table, &stmt, &parse_proof(proof_path)?, known)?, texts))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::{parse_proof_str, parse_statement_str};

    fn x86_table() -> Table {
        Table::of_machine(false).unwrap()
    }

    fn arm_table() -> Table {
        Table::of_machine(true).unwrap()
    }

    #[test]
    fn a_delivery_requires_a_function_and_its_section() {
        let table = x86_table();
        let empty = parse_proof_str("").unwrap();
        let none = parse_statement_str("").unwrap();
        assert_eq!(verify_statement(&table, &none, &empty).unwrap_err(), "the statement has no function");
        let leaf = parse_statement_str("fn f\ni 0 1 .ret\nstack 0\n").unwrap();
        assert_eq!(verify_statement(&table, &leaf, &empty).unwrap_err(), "no proof section `for f`");
        let header = parse_proof_str("for f\n").unwrap();
        assert_eq!(verify_statement(&table, &leaf, &header).unwrap(), 1);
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
d -1 7:1 40:-1
d 18446744073709551615 7:-1
d -18446744073709551615 40:1
q 0 1 2
d -1 7:1 25:-1
d -18446744073709551615 25:1
q 3 1 4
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

        // Negative control 4: forged `d` starting row -> MUST REFUSE!
        let forged_pf = pf_txt.replacen("d -1 ", "d -99 ", 1);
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
keep x0 x1 x2 x3 sp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x4
decreases (bin - (name a0) (name x8))
place 16
name x8 x8
name x9 x9
fact (bin <= (name x8) (name a0))
fact (bin <= (bin + (name x8) (num 1)) (name a0))
fact (bin <= (name x8) (name x9))
fact (bin <= (name x9) (name a0))
keep x0 x1 x2 x3 sp x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x4
decreases (bin - (name a0) (name x9))
t live
t live
t live
t live
d -1 0:1 73:-1
d 18446744073709551615 0:-1
d -18446744073709551615 73:1
q 0 1 2
d -1 0:1 40:-1
d -18446744073709551615 40:1
q 3 1 4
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

    #[test]
    fn check_const_extent_no_overflow() {
        use crate::arith::{r_const, FactList, Int};
        use crate::calls::{check_const_extent, check_const_extent_usize};

        // Offset near usize::MAX with span 16 would wrap to 5 if added as usize.
        let near_max = usize::MAX - 10;
        let off = r_const(Int::from(near_max));
        let span = Int::from(16u64);
        let bound_row = r_const(Int::from(100u64));
        let facts = FactList::default();
        assert_eq!(check_const_extent(&off, &span, &bound_row, &facts), None);
        assert_eq!(check_const_extent_usize(&off, &span, 100), None);
        // Huge lane span (64 * nb) overflowing usize also returns None cleanly.
        let huge_span = Int::from(64u64) * Int::from(usize::MAX / 32);
        assert_eq!(check_const_extent(&r_const(Int::from(0u64)), &huge_span, &bound_row, &facts), None);
        // Valid offset inside bound succeeds.
        assert_eq!(check_const_extent(&r_const(Int::from(8u64)), &span, &bound_row, &facts), Some(8));
        assert_eq!(check_const_extent_usize(&r_const(Int::from(8u64)), &span, 24), Some(8));
    }

    #[test]
    fn xor_congruence_matches_lean_order_and_self_cancel_first() {
        use crate::arith::{r_const_i64, r_sub, r_var};
        use crate::state::SymState;
        use crate::step::sym_xor_known;

        let mut st = SymState::default();
        let x = st.fresh_var_u64();
        let a = st.fresh_var_u64();
        let b = st.fresh_var_u64();
        // Record v1 = x ^ a first, then v2 = x ^ b second (head of Lean s.known!).
        let v1 = sym_xor_known(&mut st, &x, &a);
        let v2 = sym_xor_known(&mut st, &x, &b);
        assert_ne!(v1, v2);
        // Now learn a == b.
        st.facts.push(r_sub(&a, &b));
        st.facts.push(r_sub(&b, &a));
        // Lean's head-consed `knownXorEq` returns `v2` (most recent); Rust must match `v2`!
        let got = sym_xor_known(&mut st, &x, &a);
        assert_eq!(got, v2, "known_xor_eq must pick newest congruent entry like Lean");

        // When z is known equal to 0, `z ^ z` must still return literal 0 (not row z).
        let z = st.fresh_var_u64();
        st.facts.push(r_sub(&r_const_i64(0), &z)); // with z >= 0, const_of(z) == Some(0)
        assert_eq!(sym_xor_known(&mut st, &z, &z), r_const_i64(0));
        // Suppress unused import warning on r_var if needed:
        let _ = r_var(0);
    }

    #[test]
    fn flat_key_handles_wval_run() {
        use crate::arith::{r_const_i64, r_const_u64};
        use crate::expr::flat_key;
        use crate::state::{FlatKey, WVal};
        use crate::word::WordTab;

        let tab = WordTab::default();
        assert_eq!(
            flat_key(&tab, &WVal::Run(3, 16)),
            Some(FlatKey::Span(3, r_const_i64(0), r_const_u64(16))),
        );
    }

    #[test]
    fn lazy_hold_refuses_unknown_or_wrong_arity_def() {
        use crate::expr::eval_sexpr_assume;
        use crate::parser::{parse_sexpr, parse_statement_str, ProofItem, ProofSection, ProofStream};
        use crate::state::SymState;

        let table = x86_table();
        let stmt = parse_statement_str(
            "def f x = (num 1)\nfn dummy\ni 0 1 .ret\narg x number\nstack 0\n",
        )
        .expect("parse stmt");
        let fdecl = &stmt.fns[0];
        let proven = HashMap::new();
        let empty_proof = ProofSection {
            places: HashMap::new(),
            checks: HashMap::new(),
            items: Vec::new(),
        };
        let ctx = FnCtx {
            table: &table,
            defs: &stmt.defs,
            proven: &proven,
            fn_decl: fdecl,
            proof: &empty_proof,
            is_arm: false,
            reg_names: X86_REGS,
            arg_regs: vec!["rdi".to_string()],
            callee_saved: HashSet::new(),
            callee_saved_vec: Vec::new(),
            sp_reg: "rsp",
            ret_reg: "rax".to_string(),
            reg_to_idx: HashMap::new(),
            entry_regs: HashMap::new(),
            env: HashMap::new(),
            buf_base: HashMap::new(),
            buf_len: HashMap::new(),
            buf_clean: HashMap::new(),
            out_base: HashMap::new(),
            out_len: HashMap::new(),
            outs_list: Vec::new(),
            fixeds_list: Vec::new(),
            inouts_list: Vec::new(),
            regions_list: Vec::new(),
            word_runs: Vec::new(),
            promises_words: false,
            arg_reg_idx_by_name: HashMap::new(),
            align_vars: HashMap::new(),
            hidden: HashSet::new(),
            result_pass: false,
            has_select: false,
        };
        let env = HashMap::new();

        // Unknown def `missing(1) + 1` with `t hold` must be refused before consuming `t hold`.
        let e_unk = parse_sexpr("(bin + (call missing (num 1)) (num 1))").expect("sexpr");
        let mut st1 = SymState::default();
        let items1 = vec![ProofItem::Tag("hold".to_string(), 0)];
        let mut s1 = ProofStream::new(&items1);
        let r1 = eval_sexpr_assume(&ctx, &e_unk, &env, &mut st1, Some(&mut s1));
        assert!(r1.is_err(), "expected unknown def to be refused, got {r1:?}");
        assert!(r1.unwrap_err().contains("no definition missing"));
        assert_eq!(s1.pos, 0, "must fail before popping `t hold`");

        // Wrong-arity call `f() + 1` with `t hold` must also be refused before consuming `t hold`.
        let e_ar = parse_sexpr("(bin + (call f) (num 1))").expect("sexpr");
        let mut st2 = SymState::default();
        let items2 = vec![ProofItem::Tag("hold".to_string(), 0)];
        let mut s2 = ProofStream::new(&items2);
        let r2 = eval_sexpr_assume(&ctx, &e_ar, &env, &mut st2, Some(&mut s2));
        assert!(r2.is_err(), "expected wrong arity to be refused, got {r2:?}");
        assert!(r2.unwrap_err().contains("takes another number of things"));
        assert_eq!(s2.pos, 0, "must fail before popping `t hold`");

        // Exponential `++` tree (`d20 = 2^20 = 1,048,576` elements) must bail out immediately
        // when `max_len` (1) is exceeded rather than materializing 2^20 rows.
        let mut exp_defs: HashMap<String, DefDecl> = HashMap::new();
        exp_defs.insert(
            "d0".to_string(),
            DefDecl {
                params: Vec::new(),
                body: parse_sexpr("(list (num 0))").expect("d0"),
            },
        );
        for k in 1..=20 {
            let prev = format!("d{}", k - 1);
            let body = parse_sexpr(&format!("(bin ++ (call {prev}) (call {prev}))")).expect("dk");
            exp_defs.insert(format!("d{k}"), DefDecl { params: Vec::new(), body });
        }
        let mut ctx_exp = ctx;
        ctx_exp.defs = &exp_defs;
        let mut st_exp = SymState::default();
        let mut s_exp = ProofStream::new(&[]);
        let e_exp = parse_sexpr("(call d20)").expect("call d20");
        let r_exp = eval_slist(&ctx_exp, 100, 1, &env, &mut st_exp, &e_exp, &mut s_exp);
        assert!(r_exp.is_err(), "expected exponential concat blowup to be rejected");
        assert!(
            r_exp.unwrap_err().contains("ensures list longer than output buffer"),
            "expected length-bound error"
        );
    }

    #[test]
    fn wrote_at_with_prefers_syntactic_over_fact_fallback() {
        use crate::arith::{r_const_i64, r_sub, r_var, FactList};
        use crate::expr::wrote_at_with;

        let v5 = r_var(5);
        let c12 = r_const_i64(12);
        let mut facts = FactList::new();
        // Fact: v5 == 12 (v5 - 12 >= 0 and 12 - v5 >= 0).
        facts.push(r_sub(&v5, &c12));
        facts.push(r_sub(&c12, &v5));

        // Earlier fact-equal entry (c12 -> 11) must NOT displace later syntactic entry (v5 -> 22).
        let wrote_both = vec![
            ("dst".to_string(), c12.clone(), r_const_i64(11)),
            ("dst".to_string(), v5.clone(), r_const_i64(22)),
        ];
        assert_eq!(wrote_at_with(&facts, &wrote_both, "dst", &v5), Some(r_const_i64(22)));

        // On syntactic miss, fact-equal entry matches.
        let wrote_const = vec![("dst".to_string(), c12.clone(), r_const_i64(11))];
        assert_eq!(wrote_at_with(&facts, &wrote_const, "dst", &v5), Some(r_const_i64(11)));
        // Wrong run name refuses.
        assert_eq!(wrote_at_with(&facts, &wrote_const, "other", &v5), None);
        // Without the equality fact, symbolic lookup refuses.
        let empty_facts = FactList::new();
        assert_eq!(wrote_at_with(&empty_facts, &wrote_const, "dst", &v5), None);
    }

    /// A function given these runs to write, a state of it with 17 unknowns, and a place that says nothing.
    fn at_a_place(outs: &[(&str, usize, usize)], check: impl FnOnce(&FnCtx<'_>, SymState, Place)) {
        use crate::parser::parse_statement_str;
        let table = x86_table();
        let stmt = parse_statement_str(
            "def f = (num 1)\nfn dummy\ni 0 1 .ret\narg x number\nstack 0\n",
        )
        .expect("parse stmt");
        let fdecl = &stmt.fns[0];
        let proven = HashMap::new();
        let empty_proof = ProofSection {
            places: HashMap::new(),
            checks: HashMap::new(),
            items: Vec::new(),
        };
        let ctx = FnCtx {
            table: &table,
            defs: &stmt.defs,
            proven: &proven,
            fn_decl: fdecl,
            proof: &empty_proof,
            is_arm: false,
            reg_names: X86_REGS,
            arg_regs: vec!["rdi".to_string()],
            callee_saved: HashSet::new(),
            callee_saved_vec: Vec::new(),
            sp_reg: "rsp",
            ret_reg: "rax".to_string(),
            reg_to_idx: HashMap::new(),
            entry_regs: HashMap::new(),
            env: HashMap::new(),
            buf_base: HashMap::new(),
            buf_len: HashMap::new(),
            buf_clean: HashMap::new(),
            out_base: HashMap::new(),
            out_len: HashMap::new(),
            outs_list: outs.iter().map(|&(name, base, n)| (name.to_string(), base, n)).collect(),
            fixeds_list: Vec::new(),
            inouts_list: Vec::new(),
            regions_list: Vec::new(),
            word_runs: Vec::new(),
            promises_words: false,
            arg_reg_idx_by_name: HashMap::new(),
            align_vars: HashMap::new(),
            hidden: HashSet::new(),
            result_pass: false,
            has_select: false,
        };
        let mut state = SymState::default();
        for (k, &r) in X86_REGS.iter().enumerate() {
            state.marks.insert(r.to_string(), false);
            state.regs.insert(r.to_string(), crate::arith::r_var(k));
        }
        state.nvars = 17;
        let place = Place {
            pc: 16,
            names: Vec::new(),
            frame_vars: Vec::new(),
            frame_keep: HashSet::new(),
            frame_drop: HashSet::new(),
            keep_vec: Vec::new(),
            facts: Vec::new(),
            keep: HashSet::from(["rsp".to_string()]),
            marked: HashSet::new(),
            marked_result: HashSet::new(),
            marked_frame: HashSet::new(),
            marked_frame_result: HashSet::new(),
            decreases: None,
            wrote: Vec::new(),
            muts: Vec::new(),
            cells: Vec::new(),
            is_join: false,
            drop_wrote: Vec::new(),
        };
        check(&ctx, state, place);
    }

    #[test]
    fn what_is_known_of_outputs_stays_known_at_a_place() {
        use crate::arith::r_const_i64;
        use crate::parser::{parse_sexpr, PlaceWrote, ProofStream};
        use crate::state::RangeState;

        at_a_place(&[], |ctx, mut first, mut pl| {
            let w_entry = ("dst".to_string(), r_const_i64(0), r_const_i64(42));
            let rg = RangeState {
                run_name: "dst".to_string(),
                lo_row: r_const_i64(4),
                f_name: "f".to_string(),
                args: Vec::new(),
                from_start: true,
                elem_bytes: 1,
                bounds: Vec::new(),
            };
            first.wrote = vec![w_entry.clone()];
            first.ranges = vec![rg.clone()];
            first.wrote_w.insert((1, 0), 3);
            first.intact.insert(2);

            // 1. The general state holds what `first` holds of outputs.
            let gen = generalize_state(ctx, &pl, &first);
            assert_eq!(gen.wrote, vec![w_entry.clone()]);
            assert_eq!(gen.ranges, vec![rg.clone()]);
            assert_eq!(gen.wrote_w, first.wrote_w);
            assert_eq!(gen.intact, first.intact);

            // 2. A path that comes again and does not hold one of them any more is refused.
            type Change = Box<dyn Fn(&mut SymState)>;
            let changes: Vec<(&str, Change)> = vec![
                ("another byte", Box::new(|s| s.wrote = vec![("dst".to_string(), r_const_i64(0), r_const_i64(0))])),
                ("no range", Box::new(|s| s.ranges.clear())),
                ("another width", Box::new(|s| s.ranges[0].elem_bytes = 2)),
                ("another word", Box::new(|s| drop(s.wrote_w.insert((1, 0), 4)))),
                ("written to", Box::new(|s| drop(s.intact.remove(&2)))),
            ];
            for (what, change) in &changes {
                let mut again = first.clone();
                change(&mut again);
                let mut s = ProofStream::new(&[]);
                let err = check_arrival(ctx, &pl, &first, &mut again, &mut s, "place").expect_err(what);
                assert!(err.contains("something written before"), "{what}: {err}");
            }

            // 3. A place carries on what is known of a run, unless it says that itself or drops it.
            assert!(pl.carries("dst"));
            pl.drop_wrote = vec!["tmp".to_string()];
            assert!(pl.carries("dst") && !pl.carries("tmp"));
            pl.wrote = vec![PlaceWrote {
                run_name: "dst".to_string(),
                lo_expr: parse_sexpr("(num 0)").expect("0"),
                f_name: "f".to_string(),
                arg_exprs: Vec::new(),
                from_start: true,
            }];
            assert!(!pl.carries("dst"));
            let outs: Vec<_> = ["dst", "tmp", "other"].iter().map(|n| (n.to_string(), 0, 4)).collect();
            let mut kept = first.clone();
            kept.keep_outputs(&outs, |run| pl.carries(run));
            assert!(kept.wrote.is_empty() && kept.ranges.is_empty() && kept.wrote_w.is_empty());
            assert_eq!(kept.intact, HashSet::from([2]));
        });
    }

    #[test]
    fn what_an_arm_made_itself_does_not_leave_it() {
        use crate::arith::{r_const_i64, r_var};
        use crate::state::RangeState;

        at_a_place(&[("dst", 7, 8), ("st", 6, 8), ("same", 2, 8)], |ctx, mut base, mut pl| {
            pl.is_join = true;
            base.wrote_w = HashMap::from([((0, 0), 3), ((0, 1), 4)]);
            base.intact = HashSet::from([1, 2]);
            base.frame_w = HashMap::from([(-24, 3), (-20, 4)]);
            // An unknown from before the branch, and one that the arm has made. The arm has written to `dst`, to `st` and to the frame.
            let (old, new) = (r_var(16), r_var(17));
            let byte = |off: &Row, value: &Row| ("dst".to_string(), off.clone(), value.clone());
            let range = |lo: &Row, arg: &Row| RangeState {
                run_name: "dst".to_string(), lo_row: lo.clone(), f_name: "f".to_string(), args: vec![SpecVal::Row(arg.clone())],
                from_start: true, elem_bytes: 1, bounds: Vec::new(),
            };
            let put = |off: &Row, value: &Row| (SpecVal::Put(Box::new(SpecVal::InRun(1)), off.clone(), value.clone(), true), true);
            let mut arm = base.clone();
            arm.nvars = 18;
            arm.wrote = vec![byte(&old, &old), byte(&old, &new), byte(&new, &old)];
            arm.ranges = vec![range(&old, &old), range(&old, &new), range(&new, &old)];
            arm.wrote_w.insert((0, 1), 5);
            arm.intact.remove(&1);
            arm.frame_w.insert(-20, 5);
            arm.frame_b = HashMap::from([(-16, old.clone()), (-15, new.clone())]);
            let own = (MutKey::Frame(-8, 8), put(&old, &r_const_i64(0)));
            for (held, stays) in [(put(&old, &old), true), (put(&old, &new), false), (put(&new, &old), false)] {
                arm.muts = HashMap::from([(MutKey::Out(1), held.clone()), own.clone()]);
                let first = build_join_first(ctx, &base, &arm, &pl).expect("a join");
                assert_eq!(first.wrote, vec![byte(&old, &old)]);
                assert_eq!(first.ranges, vec![range(&old, &old)]);
                assert_eq!(first.wrote_w, HashMap::from([((0, 0), 3)]));
                assert_eq!(first.intact, HashSet::from([2]));
                assert_eq!(first.frame_w, HashMap::from([(-24, 3)]));
                assert_eq!(first.frame_b, HashMap::from([(-16, old.clone())]));
                let muts = [own.clone()].into_iter().chain(stays.then_some((MutKey::Out(1), held)));
                assert_eq!(first.muts, muts.collect::<HashMap<_, _>>());
            }
        });
    }

    #[test]
    fn refuses_malformed_outbelow_and_rbelow_clauses() {
        // 1. Parser rejects u64::MAX offset overflow on outbelow / rbelow instead of panicking or wrapping.
        let overflow_out = "fn f\nmachine x86-64\narg out out 8\noutbelow out 18446744073709551615 1 2\nstack 0\ni 0 1 .ret\n";
        assert!(parse_statement_str(overflow_out).is_err());
        let overflow_reg = "fn f\nmachine x86-64\narg p bytes_const 8\nrbelow p 18446744073709551615 1 2\nstack 0\ni 0 1 .ret\n";
        assert!(parse_statement_str(overflow_reg).is_err());

        // 2. Return check refuses misspelled run name and out-of-range offset (never silently skips).
        let base_stmt = |extra: &str| {
            format!(
                "fn f\nmachine x86-64\narg out out 8\n{extra}\nstack 0\ni 0 1 .ret\n"
            )
        };
        let tab = x86_table();
        let pf = parse_proof_str("for f\n").expect("pf");
        for (label, extra, want) in [
            ("unknown_run", "outbelow otu 0 1 2", "unknown output run"),
            ("past_end", "outbelow out 8 1 2", "extends past its output run"),
        ] {
            let st = parse_statement_str(&base_stmt(extra)).expect(label);
            let err = verify_statement(&tab, &st, &pf).expect_err(label);
            assert!(err.contains(want), "{label}: expected `{want}`, got: {err}");
        }
    }

    #[test]
    fn strict_lexical_let_scoping_and_refusals() {
        let tab = x86_table();
        let pf = parse_proof_str("for f\n").expect("pf");
        // Non-escaping inner scope: `(let a0 = 5; a0) + a0 == a0 + 5`
        let ok_stmt = parse_statement_str(
            "fn f\n\
             i 0 4 .add 64 (.reg .rdi) (.imm 5)\n\
             i 4 7 .mov 64 (.reg .rax) (.reg .rdi)\n\
             i 7 8 .ret\n\
             arg a0 number\nbelow a0 1000\nstack 0\n\
             returns (bin + (let a0 (num 5) (name a0)) (name a0))\n",
        )
        .expect("ok_stmt");
        verify_statement(&tab, &ok_stmt, &pf).expect("non-escaping let must verify");

        // Strict refusal: unused underflowing subtraction on RHS
        let bad_sub = parse_statement_str(
            "fn f\n\
             i 0 5 .mov 32 (.reg .rax) (.imm 0)\n\
             i 5 6 .ret\n\
             arg a0 number\nbelow a0 20\nstack 0\n\
             returns (let bad (bin - (name a0) (num 10)) (num 0))\n",
        )
        .expect("bad_sub");
        assert!(verify_statement(&tab, &bad_sub, &pf).is_err());

        // Strict refusal: boolean comparison bound by let
        let bad_bool = parse_statement_str(
            "fn f\n\
             i 0 5 .mov 32 (.reg .rax) (.imm 0)\n\
             i 5 6 .ret\n\
             arg a0 number\nbelow a0 20\nstack 0\n\
             returns (let ok (bin == (num 0) (num 0)) (num 0))\n",
        )
        .expect("bad_bool");
        assert!(verify_statement(&tab, &bad_bool, &pf).is_err());
    }
}

