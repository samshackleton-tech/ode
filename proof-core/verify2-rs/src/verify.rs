//! Top-level symbolic path verification engine (`explore`, `onward`, loop/join generalization,
//! return/tail-call verification, and multi-function contract checking) for `accord-verify-rust`.

use std::collections::{HashMap, HashSet};
use std::path::Path;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    parse_int, pow2, r_add, r_const, r_const_i64, r_const_u64, r_prim_neq, r_signed, r_sub, r_tighten, r_var, FactList, Int, Row, M64_U64, W32_U64,
};
use crate::assumed;
use crate::blake3::contract_id;
use crate::calls::{
    callee_arg_regs, callee_keeps_list, callee_keeps_set, callee_keeps_vec_set, callee_ret_reg, check_instr_need,
    do_sym_call, ret_post_env, row_const_diff, validate_calling_conv,
};
use crate::expr::{
    check_ensuresw, check_fact, entail, eval_sexpr, expand_eq, is_word32_row, linpre_row, refute_dead, sym_reveal_reg, w_env,
    weval,
};
use crate::memory::{settle, store_number, store_words};
use crate::outputs::{check_ensures, check_out_bounds};
use crate::places::{arrival, arrive_again, env_of, first_coming, general_states, join_first};
use crate::parser::{
    parse_proof, parse_statement, ArgKind, DefDecl, FnDecl, ProofItem, ProofSection,
    ProofStream, SExpr, Statement,
};
use crate::state::{
    filled, FlagRel, FnCtx, LoopSeen, RegionLen, SpecVal, SymState, WVal, ARM_REGS, X86_REGS,
};
use crate::step::{
    eval_table_expr, eval_vec128, eval_vec512, is_aligned, note_word, reg_name_from_bind, sym_vec16, sym_vec4, sym_word_addr, vec_of, vec_of_512, TableVal,
};
use crate::table::{
    is_mask_placeholder, is_vec_placeholder, parse_row, wide_to_vec, BindVal,
    EffExpr, EffStmt, Table,
};

const MAX_CLEARS: usize = 16;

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

/// The function returns a 32-bit word of its specification, and the register holds that word.
fn returns_word(ctx: &FnCtx<'_>, st: &SymState, e: &SExpr) -> bool {
    let r = &st.regs[&ctx.ret_reg];
    if !is_word32_row(st, r) {
        return false;
    }
    let Some(WVal::Word(xs)) = weval(ctx, &st.tab, st, &w_env(ctx), e, 1000) else { return false };
    let held = st.tab.clone().w_atom_k(&st.known_div_rem, &st.var_to_term, r);
    st.tab.find_sum(&xs) == Some(held)
}

pub(crate) fn sexpr_has32(e: &SExpr) -> bool {
    let Some(items) = e.as_list() else { return false };
    match items.first().and_then(SExpr::as_atom) {
        Some("bin") if items.len() == 4 => {
            matches!(items[1].as_atom(), Some("+32" | "-32" | "*32" | ">>>32" | ">>32"))
                || sexpr_has32(&items[2])
                || sexpr_has32(&items[3])
        }
        Some("call") if items.len() >= 2 => {
            matches!(items[1].as_atom(), Some("word" | "lo" | "hi" | "words"))
                || items[2..].iter().any(sexpr_has32)
        }
        Some("ifx" | "slice") if items.len() == 4 => items[1..].iter().any(sexpr_has32),
        Some("each") if items.len() == 5 => {
            sexpr_has32(&items[1]) || sexpr_has32(&items[3]) || sexpr_has32(&items[4])
        }
        Some("index") if items.len() == 3 => sexpr_has32(&items[1]) || sexpr_has32(&items[2]),
        Some("let") if items.len() == 4 => sexpr_has32(&items[2]) || sexpr_has32(&items[3]),
        Some("list" | "with") => items[1..].iter().any(sexpr_has32),
        _ => false,
    }
}

fn check_return_body(
    ctx: &FnCtx<'_>,
    st_r: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for (run, _, _) in &ctx.fn_decl.ensuresw {
        st_r.touch_named(ctx, run);
    }
    for (run_nm, part, val_e) in &ctx.fn_decl.ensuresw {
        check_ensuresw(ctx, st_r, run_nm, *part, val_e, stream)?;
    }
    let mut env = ctx.env.clone();
    if let Some(ref name) = ctx.fn_decl.result {
        env.insert(name.clone(), SpecVal::Row(st_r.regs[&ctx.ret_reg].clone()));
    }
    for clause in &ctx.fn_decl.ensures {
        check_ensures(ctx, &env, st_r, clause, stream)?;
    }
    let range = &ctx.fn_decl.ret_range;
    let below_2_32 = range.lo == 0 && range.hi == Some(W32_U64);
    if !(below_2_32 && is_word32_row(st_r, &st_r.regs[&ctx.ret_reg])) {
        for goal in range.rows(&st_r.regs[&ctx.ret_reg]) {
            entail(&st_r.facts, &goal, stream)?;
        }
    }
    check_out_bounds(ctx, st_r, stream)?;
    if let Some(ret_e) = ctx.fn_decl.returns.as_ref().filter(|e| !returns_word(ctx, st_r, e)) {
        let want = eval_sexpr(ctx, ret_e, &ctx.env, st_r, Some(stream))?;
        // as Lean's `symReturnBody`: a number, or a use of a definition
        if !matches!(want, SpecVal::Row(_) | SpecVal::Call(..)) {
            return Err("a function returns a number".to_string());
        }
        let rv = SpecVal::Row(st_r.regs[&ctx.ret_reg].clone());
        expand_eq(ctx, &want, &rv, st_r, stream)?;
    }
    if !ctx.fn_decl.post_facts.is_empty() {
        let penv = ret_post_env(ctx, st_r);
        for pf in &ctx.fn_decl.post_facts {
            check_fact(ctx, pf, &penv, st_r, stream, true)?;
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

/// As Lean's `symReturn` asks before what the return says (and `tailFits` before a tail call): the link register and
/// the stack pointer are where they were at entry, and each register and vector register that the function keeps
/// holds what it held there. Rows are compared as they are: no proof is read.
fn check_frame_restored(ctx: &FnCtx<'_>, st: &SymState, what: &str) -> Result<(), String> {
    if ctx.is_arm && st.regs["x30"] != ctx.entry_regs["x30"] {
        return Err(format!("at the {what} the register that held the address to return to does not hold what it held at entry"));
    }
    if row_const_diff(&st.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]) != Some(0) {
        return Err(format!("at the {what} the stack pointer is not where it was at entry"));
    }
    if let Some(r) = ctx.callee_saved.iter().find(|r| st.regs[*r] != ctx.entry_regs[*r]) {
        return Err(format!("at the {what} a register that the function keeps ({r}) does not hold what it held at entry"));
    }
    if let Some(vr) = ctx.callee_saved_vec.iter().find(|vr| !st.vec_intact.contains(vr)) {
        return Err(format!("at the {what} callee-saved vector register v{vr} was modified"));
    }
    Ok(())
}

/// What may depend on values kept out of the trace at a return (Lean asks it after what the return says) or a tail call
/// (before it): the stack pointer, the link register, and the result where it follows the trace.
fn check_return_marks(ctx: &FnCtx<'_>, st: &SymState, what: &str) -> Result<(), String> {
    if st.marks[ctx.sp_reg] {
        return Err(format!("at {what} stack pointer may depend on values kept out of the trace"));
    }
    if ctx.is_arm && st.marks["x30"] {
        return Err(format!("at {what} link register x30 may depend on values kept out of the trace"));
    }
    if what == "return" && result_follows_trace(ctx) && st.marks[&ctx.ret_reg] {
        return Err("at return the returned value may depend on values kept out of the trace".to_string());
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
            if let Some(first) = jdone.get(&pc) {
                return arrival(ctx, pl, first, &mut st, stream, "join place").map(drop);
            }
            let first = join_first(ctx, base_st, &st, pl)?;
            arrival(ctx, pl, &first, &mut st, stream, "join place")?;
            let (_, states) = general_states(ctx, pl, &first, stream, "join place")?;
            let mut inner = jstack.clone();
            inner.insert(pc);
            for g in states {
                explore(ctx, false, base_st, seen, &inner, jdone, g, pc, stream, fuel)?;
            }
            jdone.insert(pc, first);
            return Ok(());
        }
        // A loop's place: every one that this path is in is looked at.
        if let Some(entry) = seen.iter().rev().find(|e| e.pc == pc) {
            return arrive_again(ctx, pl, entry, &mut st, stream);
        }
        let (first, states) = first_coming(ctx, pl, &mut st, stream)?;
        for (g, dec) in states {
            let mut inner = seen.to_vec();
            inner.push(LoopSeen { pc, dec, first: first.clone() });
            explore(ctx, true, &g.clone(), &inner, &HashSet::new(), &mut HashMap::new(), g, pc, stream, fuel)?;
        }
        return Ok(());
    }

    explore(ctx, trunk, base_st, seen, jstack, jdone, st, pc, stream, fuel)
}

/// Every path from `pc`. `fuel`: how many instructions the path may still take.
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
            return Err(format!("a loop with no place, at {pc}"));
        }
        fuel -= 1;

        let Some(&(nxt, ref need_opt, ref row_text)) = ctx.fn_decl.instrs.get(&pc) else {
            return Err(format!("pc {pc} has no instruction"));
        };

        #[cfg(test)]
        crate::claims::held(ctx, seen, pc, &mut st);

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
                let cenv = env_of(ctx, &chk.names, &chk.frame_vars, &chk_st, pc, "check")?;
                for fct in &chk.facts {
                    check_fact(ctx, fct, &cenv, &mut chk_st, stream, false)?;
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
                                        settle(ctx, &mut st_w)?;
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
                                    settle(ctx, &mut st)?;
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
                                store_words(ctx, &mut st, &addr, &lanes, 4, stream)?;
                                continue;
                            }
                            "mem128a" => {
                                let lanes = sym_vec4(&bind, &st, rhs).ok_or("aligned 128-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                if !is_aligned(ctx, &addr, &Int::from(16)) {
                                    return Err("the aligned 16-byte store's address is not known to be 16-byte aligned".to_string());
                                }
                                store_words(ctx, &mut st, &addr, &lanes, 4, stream)?;
                                continue;
                            }
                            "mem512" => {
                                let lanes = sym_vec16(&bind, &st, rhs).ok_or("512-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                store_words(ctx, &mut st, &addr, &lanes, 16, stream)?;
                                continue;
                            }
                            "mem512a" => {
                                let lanes = sym_vec16(&bind, &st, rhs).ok_or("aligned 512-bit store from unknown vector register")?;
                                let addr = sym_word_addr(ctx, &bind, &st, largs)?;
                                if !is_aligned(ctx, &addr, &Int::from(64)) {
                                    return Err("the aligned 64-byte store's address is not known to be 64-byte aligned".to_string());
                                }
                                store_words(ctx, &mut st, &addr, &lanes, 16, stream)?;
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
                        EffExpr::Call(lf, largs) if matches!(lf.as_str(), "mem8" | "mem16" | "mem32" | "mem64") => {
                            let size = match lf.as_str() {
                                "mem8" => 1,
                                "mem16" => 2,
                                "mem32" => 4,
                                _ => 8,
                            };
                            let val = val_tv.into_row("a store")?;
                            let addr = eval_store_addr(ctx, largs, &bind, &mut st, stream, lf)?;
                            store_number(ctx, &mut st, &addr, size, &val, !mk, stream)?;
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
                        check_frame_restored(ctx, &st, "tail call")?;
                        check_return_marks(ctx, &st, "tail call")?;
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
                        settle(ctx, &mut st_w)?;
                        onward(ctx, false, &cur_base, seen, jstack, jdone, st_w, dest, stream, fuel)?;
                    }
                    let last_dest = if last_t == want { target } else { nxt };
                    st.facts.extend_rows(last_wf);
                    if let Some(d) = last_nq {
                        st.neq.push(d);
                    }
                    settle(ctx, &mut st)?;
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
                            settle(ctx, &mut g)?;
                            onward(ctx, false, &cur_base, seen, jstack, jdone, g, next_pc, stream, fuel)?;
                        }
                        let mut g_last = last_g;
                        settle(ctx, &mut g_last)?;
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
                    check_frame_restored(ctx, &st, "return")?;
                    check_return_split(ctx, &mut st, stream, 8)?;
                    check_return_marks(ctx, &st, "return")?;
                    return Ok(());
                }
            }
        }

        settle(ctx, &mut st)?;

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
    let callee_saved = callee_keeps_list(is_arm, fn_decl);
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
            ArgKind::BytesConst(cnt) | ArgKind::Fixed(cnt) => {
                env.insert(a.name.clone(), SpecVal::Buf(a.name.clone()));
                buf_base.insert(a.name.clone(), regs[areg].clone());
                buf_clean.insert(a.name.clone(), !hidden.contains(&a.name));
                regions_list.push((ridx, RegionLen::Const(*cnt)));
                if matches!(a.kind, ArgKind::Fixed(_)) {
                    fixeds_list.push((a.name.clone(), ridx, *cnt));
                }
            }
            ArgKind::Out(cnt) => {
                outs_list.push((a.name.clone(), ridx, *cnt));
                buf_clean.insert(a.name.clone(), true);
            }
            ArgKind::Inout(cnt) => {
                let w_idx = outs_list.len();
                env.insert(a.name.clone(), SpecVal::InRun(w_idx));
                outs_list.push((a.name.clone(), ridx, *cnt));
                inouts_list.push((a.name.clone(), ridx, *cnt));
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
            ArgKind::BytesConst(cnt) | ArgKind::Fixed(cnt) => {
                let len_row = r_const(Int::from(*cnt));
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&buf_base[&a.name], &len_row)));
                buf_len.insert(a.name.clone(), len_row);
            }
            ArgKind::Out(cnt) | ArgKind::Inout(cnt) => {
                facts.push(r_sub(&r_const(m64_plus_1.clone()), &r_add(&regs[reg], &r_const(Int::from(*cnt)))));
            }
            ArgKind::Number => {}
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
        flag_mark_zf: true,
        flag_mark_cf: true,
        facts,
        vec_intact: callee_saved_vec.iter().copied().collect(),
        ..SymState::default()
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
        entry_regs,
        env,
        buf_base,
        buf_len,
        buf_clean,
        outs_list,
        fixeds_list,
        inouts_list,
        regions_list,
        promises_words: !fn_decl.ensuresw.is_empty()
            || fn_decl.returns.as_ref().is_some_and(|e| {
                sexpr_has32(e) || fn_decl.ret_range.hi == Some(W32_U64)
            }),
        arg_reg_idx_by_name,
        align_vars,
        hidden,
        result_pass,
        has_select,
    };
    if !ctx.inout_clauses_ok() {
        return Err("what a contract says of an array that is changed in place is said on words, or on bytes of all of it".to_string());
    }
    // each `rbelow` is of an array of a fixed length that holds something at entry, and within it (Lean's `Contract.regBoundsOk`)
    if !fn_decl.reg_bounds.iter().all(|(x, off, sz, _)| fn_decl.args.iter().any(|a| a.name == *x && filled(&a.kind).is_some_and(|n| off + sz <= n))) {
        return Err("rbelow names no array of a fixed length that holds something at entry, or lies beyond it".to_string());
    }
    state.mem = ctx.entry_mem();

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
    // Where every loop has a place, a path is at no instruction twice between one first coming to a place and the next. (And one more
    // step, which finds out where the path leaves the code.)
    let steps = fn_decl.instrs.len() * (proof.places.len() + 1) + 1;
    explore(&ctx, true, &base_st, &[], &empty_jstack, &mut jdone, state, 0, &mut stream, steps)?;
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
    if let Some(pname) = proofs.keys().filter(|p| !stmt_fn_names.contains(p.as_str())).min() {
        return Err(format!("proof section `for {pname}` names no function in statement"));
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
        // in the order of their places, so that of two that are refused it is always the first that is named
        let mut instrs: Vec<_> = fn_decl.instrs.iter().collect();
        instrs.sort_by_key(|(pc, _)| **pc);
        for (_, (_, need_opt, row_text)) in instrs {
            if let Some(ref w) = need_opt {
                if !table.has_feature(w) {
                    return Err(format!("unknown processor feature `{w}` (in `{}`)", fn_decl.name));
                }
            }
            let ins_toks = parse_row(row_text)?;
            let Some((row, bind)) = table.find(&ins_toks) else {
                return Err(format!("no table row matches `{row_text}` (in `{}`)", fn_decl.name));
            };
            let names_code = row.effect.iter().any(|e| matches!(e, EffStmt::Jump(..) | EffStmt::Call(..)));
            let odd = bind.values().filter_map(|v| match v {
                BindVal::Num(n) if !names_code && parse_int(n).is_err() => Some(n),
                _ => None,
            }).min();
            if let Some(n) = odd {
                return Err(format!("{n} is no number: `{row_text}` (in `{}`)", fn_decl.name));
            }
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
        true => format!("shown ({functions} function{}, rust)", if functions == 1 { "" } else { "s" }),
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
        let st = SymState::default();
        assert_eq!(
            flat_key(&tab, &st, &WVal::Run(3, 16)),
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
            callee_saved: Vec::new(),
            callee_saved_vec: Vec::new(),
            sp_reg: "rsp",
            ret_reg: "rax".to_string(),
            entry_regs: HashMap::new(),
            env: HashMap::new(),
            buf_base: HashMap::new(),
            buf_len: HashMap::new(),
            buf_clean: HashMap::new(),
            outs_list: Vec::new(),
            fixeds_list: Vec::new(),
            inouts_list: Vec::new(),
            regions_list: Vec::new(),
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

