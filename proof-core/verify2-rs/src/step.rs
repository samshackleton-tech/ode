//! Symbolic instruction-effect evaluation (scalar, memory, 128-bit & 512-bit SIMD, spills, lane blocks).

use std::collections::HashMap;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_exact_pos, div_floor_pos, mask_field, parse_int, pow2, r_add, r_const, r_const_i64,
    r_const_u64, r_has_high, r_high, r_scale, r_scale_i64, r_signed, r_sub, r_var, r_var_idx,
    r_word, rem_floor_pos, FactList, Int, Row, M32_U64, M64_U64, W32_U64,
};
use crate::expr::{
    entail, get_byte, is_word32_row, quot_rem, r_row_upper, read_mut_bytes, row_word32_upper,
    run_at, split_terms, sym_low, sym_quot, sym_split, w_known_or, DEEP,
};
use crate::parser::{ArgKind, ProofStream, SExpr};
use crate::state::{FlagRel, FnCtx, FrameRun, MutKey, SpecVal, SymState};
use crate::table::{
    is_num_placeholder, is_vec_placeholder, wide_to_vec, BindVal, EffExpr,
};
use crate::word::WordNode;

#[derive(Clone, Debug)]
pub enum TableVal {
    Row(Row),
    Flag(FlagRel),
    Unknown,
}

impl TableVal {
    pub fn into_row(self, what: &str) -> Result<Row, String> {
        match self {
            TableVal::Row(r) => Ok(r),
            other => Err(format!("{what} expected scalar row, got {other:?}")),
        }
    }
}

pub fn is_aligned(ctx: &FnCtx<'_>, row: &Row, al: &Int) -> bool {
    if !al.is_positive() || !rem_floor_pos(&row.c, al).is_zero() {
        return false;
    }
    for &(vi, ref ci) in &row.v {
        if rem_floor_pos(ci, al).is_zero() {
            continue;
        }
        let ok = ctx
            .align_vars
            .get(&vi)
            .map_or(false, |als| als.iter().any(|a0| a0.is_positive() && rem_floor_pos(a0, al).is_zero()));
        if !ok {
            return false;
        }
    }
    true
}

pub fn find_in_runs(addr: &Row, runs: &[(String, usize, usize)]) -> Option<(usize, Row, usize)> {
    for (idx_r, (_, r_idx, cnt)) in runs.iter().enumerate() {
        if addr.coeff_is_one(*r_idx) {
            return Some((idx_r, r_sub(addr, &r_var(*r_idx)), *cnt));
        }
    }
    None
}

pub fn val_of_term(st: &mut SymState, tid: usize) -> Row {
    if let Some(WordNode::Atom(r)) = st.tab.arr.get(tid).cloned() {
        if is_word32_row(st, &r) {
            return r;
        }
    }
    if let Some(&v) = st.term_val_to_var.get(&tid) {
        return r_var(v);
    }
    let v = st.nvars;
    st.nvars += 1;
    st.word32_vars.insert(v);
    st.term_val_to_var.insert(tid, v);
    st.var_to_term.insert(v, tid);
    r_var(v)
}

pub fn sym_touch(ctx: &FnCtx<'_>, st: &mut SymState, w: usize) {
    if ctx.mut_run(w) || !st.intact.contains(&w) {
        return;
    }
    let (ref nm, b, n) = ctx.outs_list[w];
    if ctx.inouts_list.iter().any(|x| x.0 == *nm && x.1 == b && x.2 == n) && (n % 4) == 0 {
        if let Some(j) = run_at(b, &ctx.word_runs) {
            for k in 0..(n / 4) {
                let id = st.tab.intern(WordNode::Input(j, k));
                st.wrote_w.insert((w, k), id);
            }
            st.intact.remove(&w);
        }
    }
}

pub fn remember_store(st: &mut SymState, w: usize, word_j: usize, ids: &[usize]) {
    st.intact.remove(&w);
    st.spill.clear();
    st.range = None;
    for (i, &tid) in ids.iter().enumerate() {
        st.wrote_w.insert((w, word_j + i), tid);
    }
}

pub fn sym_load_words(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    width: usize,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    // 1. Fixed read-only word runs
    if let Some((j, off, cnt)) = find_in_runs(addr, &ctx.fixeds_list) {
        if !off.v.is_empty() {
            return Err("word load at non-constant fixed buffer offset".to_string());
        }
        let Some(c) = off.c.to_usize() else {
            return Err("word load outside fixed buffer or misaligned".to_string());
        };
        if (c % 4) == 0 && width.checked_mul(4).and_then(|w| c.checked_add(w)).is_some_and(|e| e <= cnt) {
            return Ok((0..width).map(|i| st.tab.intern(WordNode::Input(j, c / 4 + i))).collect());
        }
        return Err("word load outside fixed buffer or misaligned".to_string());
    }
    // 2. Out / in-out word runs (pure write-only `out` is refused!)
    if let Some((w, off, n)) = find_in_runs(addr, &ctx.outs_list) {
        if !off.v.is_empty() {
            return Err("word load at non-constant output buffer offset".to_string());
        }
        let Some(c) = off.c.to_usize() else {
            return Err("word load outside in-out buffer or misaligned".to_string());
        };
        let r_idx = ctx.outs_list[w].1;
        let combined = &ctx.word_runs[..ctx.fixeds_list.len() + ctx.inouts_list.len()];
        let Some(j) = run_at(r_idx, combined) else {
            return Err("a read of a run given only to write".to_string());
        };
        let n_in = combined[j].2;
        if !((c % 4) == 0
            && width
                .checked_mul(4)
                .and_then(|w| c.checked_add(w))
                .is_some_and(|e| e <= n && e <= n_in))
        {
            return Err("word load outside in-out buffer or misaligned".to_string());
        }
        if st.intact.contains(&w) {
            return Ok((0..width).map(|i| st.tab.intern(WordNode::Input(j, c / 4 + i))).collect());
        }
        let mut ids = Vec::with_capacity(width);
        for i in 0..width {
            let Some(&tid) = st.wrote_w.get(&(w, c / 4 + i)) else {
                return Err("a part not written yet is read after a partial store".to_string());
            };
            ids.push(tid);
        }
        return Ok(ids);
    }
    // 3. Stack frame (8-byte `stack_mem`, `known_load` spilled cells, or 4-byte `frame_w`)
    let fo = r_sub(addr, &ctx.entry_regs[ctx.sp_reg]);
    if fo.v.is_empty() {
        if let Some(sp_c) = ctx.cur_sp_off(st) {
            let o = fo.c.to_i64().ok_or("word load outside stack frame")?;
            if sp_c <= o && o + (4 * width as i64) <= 0 {
                if (width % 2) == 0 {
                    let mut rows = Vec::with_capacity(width);
                    let mut ok_rows = true;
                    for p in 0..(width / 2) {
                        match st.stack_mem.get(&(o + 8 * p as i64)) {
                            Some((cell_r, _)) if is_word32_row(st, &r_word(cell_r)) => {
                                rows.push(cell_r.clone());
                                rows.push(r_high(cell_r));
                            }
                            _ => {
                                ok_rows = false;
                                break;
                            }
                        }
                    }
                    if ok_rows {
                        return Ok(rows
                            .iter()
                            .map(|r| st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, r))
                            .collect());
                    }
                    let mut nodes = Vec::with_capacity(width);
                    let mut ok_nodes = true;
                    for p in 0..(width / 2) {
                        let Some((cell_r, _)) = st.stack_mem.get(&(o + 8 * p as i64)) else {
                            ok_nodes = false;
                            break;
                        };
                        let Some(vi) = r_var_idx(cell_r) else {
                            ok_nodes = false;
                            break;
                        };
                        let Some(&(fj, c0)) = st.known_load_of.get(&vi) else {
                            ok_nodes = false;
                            break;
                        };
                        if (c0 % 4) != 0 {
                            ok_nodes = false;
                            break;
                        }
                        nodes.push(WordNode::Input(fj, c0 / 4));
                        nodes.push(WordNode::Input(fj, c0 / 4 + 1));
                    }
                    if ok_nodes {
                        return Ok(nodes.into_iter().map(|nd| st.tab.intern(nd)).collect());
                    }
                }
                if (0..width).all(|k| st.frame_w.contains_key(&(o + 4 * k as i64))) {
                    return Ok((0..width).map(|k| st.frame_w[&(o + 4 * k as i64)]).collect());
                }
                return Err("stack frame word load where words are not known".to_string());
            }
            return Err("word load outside stack frame".to_string());
        }
    }
    // 4. Read-only value arrays
    for (k_va, &(_, r_idx, l_idx, ch, el)) in ctx.val_arrays_list.iter().enumerate() {
        let d = r_sub(addr, &r_var(r_idx));
        if d.v.is_empty() && !d.c.is_negative() {
            if let Some(c) = d.c.to_usize() {
                if (c % 4) == 0 {
                    let ei = c / el;
                    if ch > 0
                        && el > 0
                        && (el % 4) == 0
                        && width
                            .checked_mul(4)
                            .and_then(|w| c.checked_add(w))
                            .zip(ei.checked_add(1).and_then(|k| el.checked_mul(k)))
                            .is_some_and(|(e, lim)| e <= lim)
                    {
                        entail(
                            &st.facts,
                            &r_sub(&r_var(l_idx), &r_const_u64(((ei + 1) * ch) as u64)),
                            stream,
                        )?;
                        let j = ctx.fixeds_list.len() + ctx.inouts_list.len() + ctx.regions_list.len() + k_va;
                        return Ok((0..width)
                            .map(|m| st.tab.intern(WordNode::Input(j, c / 4 + m)))
                            .collect());
                    }
                    return Err("word load outside value-array entry".to_string());
                }
            }
        }
    }
    for (k_reg, &(br, lr)) in ctx.regions_list.iter().enumerate() {
        if addr.coeff_is_one(br) {
            let off = r_sub(addr, &r_var(br));
            if !off.v.is_empty() {
                return Err("word load at non-constant region offset".to_string());
            }
            if let Some(c) = off.c.to_usize() {
                if (c % 4) == 0 {
                    if let Some(end) = width.checked_mul(4).and_then(|w| c.checked_add(w)) {
                        entail(&st.facts, &r_sub(&lr.row(), &r_const_u64(end as u64)), stream)?;
                        let j = ctx.fixeds_list.len() + ctx.inouts_list.len() + k_reg;
                        return Ok((0..width)
                            .map(|m| st.tab.intern(WordNode::Input(j, c / 4 + m)))
                            .collect());
                    }
                }
            }
            return Err("word load outside byte region or misaligned".to_string());
        }
    }
    Err("word load address does not fall in any readable word buffer or stack frame".to_string())
}

fn pick_frame_run<'a>(
    facts: &FactList,
    off: &Row,
    size: usize,
    runs: &'a [FrameRun],
) -> Option<&'a FrameRun> {
    let compat = |fr: &&FrameRun| fr.elem_bytes == 1 || fr.elem_bytes == size;
    let in_lo = |fr: &FrameRun| -> bool {
        let rel = r_sub(off, &r_const_i64(fr.off));
        if fr.elem_bytes == 1 {
            facts.plain(&rel)
        } else {
            let (q, rem) = row_split_mod(&rel, fr.elem_bytes as i64);
            rem.v.is_empty() && rem.c.is_zero() && facts.plain(&q)
        }
    };
    let in_hi = |fr: &FrameRun| -> bool {
        if fr.elem_bytes == 1 {
            facts.plain(&r_sub(&r_const_i64(fr.off + (fr.byte_len() - size) as i64), off))
        } else {
            let rel = r_sub(off, &r_const_i64(fr.off));
            let (q, rem) = row_split_mod(&rel, fr.elem_bytes as i64);
            rem.v.is_empty()
                && rem.c.is_zero()
                && facts.plain(&r_sub(&r_const_i64((fr.len as i64) - 1), &q))
        }
    };
    if let Some(fr) = runs
        .iter()
        .find(|fr| compat(fr) && size <= fr.byte_len() && in_lo(fr) && in_hi(fr))
    {
        return Some(fr);
    }
    if let Some(fr) = runs.iter().find(|fr| compat(fr) && in_lo(fr)) {
        return Some(fr);
    }
    runs.iter().find(|fr| compat(fr))
}

fn covers_frame_run(st: &SymState, o: i64, size: usize) -> bool {
    st.frame_runs.iter().any(|fr| {
        let compat = fr.elem_bytes == 1
            || (fr.elem_bytes == size && (o - fr.off).rem_euclid(fr.elem_bytes as i64) == 0);
        compat && fr.off <= o && o + (size as i64) <= fr.off + (fr.byte_len() as i64)
    })
}

fn frq_hit(ctx: &FnCtx<'_>, st: &SymState, addr: &Row, size: usize) -> bool {
    if !matches!(size, 1 | 2 | 4 | 8) {
        return false;
    }
    let off = r_sub(addr, &ctx.entry_regs[ctx.sp_reg]);
    st.frame_runs_clean.iter().any(|&(o, len, eb)| {
        let blen = len * eb;
        size <= blen
            && st.facts.plain(&r_sub(&off, &r_const_i64(o)))
            && st
                .facts
                .plain(&r_sub(&r_const_i64(o + (blen - size) as i64), &off))
    })
}

pub(crate) fn row_split_mod(x: &Row, m: i64) -> (Row, Row) {
    split_terms(x, &Int::from(m))
}

fn sym_load_frame_run(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    size: usize,
    stream: &mut ProofStream<'_>,
) -> Result<(TableVal, bool), String> {
    if !matches!(size, 1 | 2 | 4 | 8) {
        return Err("a read of the frame that is not one, two, four or eight bytes".to_string());
    }
    let off = r_sub(addr, &ctx.entry_regs[ctx.sp_reg]);
    let Some(fr) = pick_frame_run(&st.facts, &off, size, &st.frame_runs).cloned() else {
        return Err("a read of the frame where nothing was written".to_string());
    };
    let rel = r_sub(&off, &r_const_i64(fr.off));
    let hi = r_sub(&r_const_i64(fr.off + fr.byte_len() as i64 - size as i64), &off);
    entail(&st.facts, &rel, stream)?;
    entail(&st.facts, &hi, stream)?;
    let rv = if fr.elem_bytes == 1 {
        if size == 1 {
            crate::expr::hold_call_row(st, fr.call_at(&rel), Some(Int::from(256u32)))
        } else {
            let mut acc = r_const_i64(0);
            let mut mul = Int::one();
            let mut cur_idx = rel.clone();
            for k in 0..size {
                if k > 0 {
                    cur_idx = r_add(&cur_idx, &r_const_i64(1));
                }
                let b = crate::expr::hold_call_row(st, fr.call_at(&cur_idx), Some(Int::from(256u32)));
                acc = r_add(&acc, &r_scale(&mul, &b));
                mul *= 256u32;
            }
            acc
        }
    } else if fr.elem_bytes == size {
        let (q, rem) = row_split_mod(&rel, fr.elem_bytes as i64);
        if !rem.v.is_empty() || !rem.c.is_zero() {
            return Err("an unaligned read of a strided frame run".to_string());
        }
        let bound = Int::from(1u128 << (8 * size));
        crate::expr::hold_call_row(st, fr.call_at(&q), Some(bound))
    } else {
        return Err("a read of a strided frame run with a mismatched element width".to_string());
    };
    if fr.elem_bytes == size && rel.v.is_empty() {
        for (bo, bd) in &fr.bounds {
            if Int::from(*bo) == rel.c {
                st.facts.push(r_sub(&r_const(bd - Int::one()), &rv));
            }
        }
    }
    st.facts.push(rel);
    st.facts.push(hi);
    let mut_clean = off.v.is_empty()
        && off.c.to_i64().is_some_and(|c| mut_frame_clean(ctx, st, c, size));
    let mk = !(frq_hit(ctx, st, addr, size) || mut_clean);
    Ok((TableVal::Row(rv), mk))
}

fn mut_frame_clean(ctx: &FnCtx<'_>, st: &SymState, c: i64, size: usize) -> bool {
    if !matches!(size, 1 | 2 | 4 | 8) {
        return false;
    }
    st.muts.iter().any(|(k, (mv, bc))| match *k {
        MutKey::Frame(cw, n) => {
            cw <= c
                && (c as i128) + (size as i128) <= (cw as i128) + (n as i128)
                && ctx.mut_clean_span(&st.facts, *bc, mv, &r_const_i64(c - cw), size)
        }
        MutKey::Out(_) => false,
    })
}

fn sym_load_frame_mut(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    c: i64,
    size: usize,
    stream: &mut ProofStream<'_>,
) -> Option<Result<(TableVal, bool), String>> {
    if !matches!(size, 1 | 2 | 4 | 8) {
        return None;
    }
    let (cw, mv) = st.muts.iter().find_map(|(k, (mv, _))| match *k {
        MutKey::Frame(cw, n)
            if cw <= c && (c as i128) + (size as i128) <= (cw as i128) + (n as i128) =>
        {
            Some((cw, mv.clone()))
        }
        _ => None,
    })?;
    Some((|| {
        let val = read_mut_bytes(ctx, st, &mv, &r_const_i64(c - cw), size, stream)?;
        let mk = !(frq_hit(ctx, st, addr, size) || mut_frame_clean(ctx, st, c, size));
        Ok((TableVal::Row(val), mk))
    })())
}

pub fn sym_load_word_scalar(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    size: usize,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    if size == 4 {
        let ids = sym_load_words(ctx, st, addr, 1, stream)?;
        return Ok(val_of_term(st, ids[0]));
    }
    if size == 8 {
        let ids = sym_load_words(ctx, st, addr, 2, stream)?;
        let r0 = val_of_term(st, ids[0]);
        let r1 = val_of_term(st, ids[1]);
        return Ok(r_add(&r0, &r_scale(&Int::from(W32_U64), &r1)));
    }
    Err("word-backed scalar load must be 4 or 8 bytes".to_string())
}

pub fn sym_store_words(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    ids: &[usize],
    width: usize,
) -> Result<(), String> {
    if ids.len() != width {
        return Err("vector store width does not match known lanes".to_string());
    }
    if let Some((w, off, cnt)) = find_in_runs(addr, &ctx.outs_list) {
        if ctx.mut_run(w) {
            return Err("a word or vector store to a byte-mode mutable run is not permitted".to_string());
        }
        if !off.v.is_empty() {
            return Err("word store at non-constant output buffer offset".to_string());
        }
        let Some(c) = off.c.to_usize() else {
            return Err("word store outside output buffer or misaligned".to_string());
        };
        if !((c % 4) == 0 && width.checked_mul(4).and_then(|w| c.checked_add(w)).is_some_and(|e| e <= cnt)) {
            return Err("word store outside output buffer or misaligned".to_string());
        }
        let onm = &ctx.outs_list[w].0;
        if st.wrote.iter().any(|(wn, _, _)| wn == onm) {
            return Err("words written to a run that single bytes were written to".to_string());
        }
        remember_store(st, w, c / 4, ids);
        return Ok(());
    }
    let fo = r_sub(addr, &ctx.entry_regs[ctx.sp_reg]);
    if fo.v.is_empty() {
        if let Some(sp_c) = ctx.cur_sp_off(st) {
            if let Some(o) = fo.c.to_i64() {
                let w_bytes = (4 * width) as i64;
                if -(ctx.fn_decl.stack as i128) <= (o as i128)
                    && (sp_c as i128) <= (o as i128)
                    && (o as i128) + (w_bytes as i128) <= 0
                {
                    st.spill.clear();
                    st.range = None;
                    st.invalidate_frame_range(o, w_bytes);
                    for (k, &tid) in ids.iter().enumerate() {
                        st.frame_w.insert(o + 4 * k as i64, tid);
                    }
                    return Ok(());
                }
            }
        }
    }
    Err("word store address does not fall in an output buffer or active stack frame".to_string())
}

fn is_byte_ensure_value(ctx: &FnCtx<'_>, fuel: usize, val_e: &SExpr) -> bool {
    if fuel == 0 {
        return false;
    }
    let Some(items) = val_e.as_list() else {
        return false;
    };
    let Some(head) = items.first().and_then(|x| x.as_atom()) else {
        return false;
    };
    match head {
        "list" => true,
        "each" => {
            items.len() == 5
                && items[3].as_list().map_or(false, |v| {
                    v.len() == 2 && v[0].as_atom() == Some("num") && v[1].as_atom() == Some("0")
                })
                && items[4].as_list().map_or(false, |v| {
                    v.len() == 2
                        && v[0].as_atom() == Some("num")
                        && v[1]
                            .as_atom()
                            .and_then(|s| parse_int(s).ok())
                            .map_or(false, |n| !n.is_negative())
                })
        }
        "bin" if items.len() == 4 && items[1].as_atom() == Some("++") => {
            is_byte_ensure_value(ctx, fuel - 1, &items[2])
                && is_byte_ensure_value(ctx, fuel - 1, &items[3])
        }
        "ifx" if items.len() == 4 => {
            is_byte_ensure_value(ctx, fuel - 1, &items[2])
                && is_byte_ensure_value(ctx, fuel - 1, &items[3])
        }
        "let" if items.len() == 4 => is_byte_ensure_value(ctx, fuel - 1, &items[3]),
        "call" => {
            let Some(fn_nm) = items.get(1).and_then(|x| x.as_atom()) else {
                return false;
            };
            if fn_nm == "le_bytes" && items.len() == 4 {
                let eb_ok = items[2].as_list().map_or(false, |v| {
                    v.len() == 2
                        && v[0].as_atom() == Some("num")
                        && v[1]
                            .as_atom()
                            .and_then(|s| parse_int(s).ok())
                            .and_then(|n| n.to_usize())
                            .map_or(false, |eb| matches!(eb, 1 | 2 | 4 | 8))
                });
                let each_ok = items[3].as_list().map_or(false, |e| {
                    e.len() == 5
                        && e[0].as_atom() == Some("each")
                        && e[3].as_list().map_or(false, |v| {
                            v.len() == 2 && v[0].as_atom() == Some("num") && v[1].as_atom() == Some("0")
                        })
                        && e[4].as_list().map_or(false, |v| {
                            v.len() == 2
                                && v[0].as_atom() == Some("num")
                                && v[1]
                                    .as_atom()
                                    .and_then(|s| parse_int(s).ok())
                                    .map_or(false, |n| !n.is_negative())
                        })
                });
                return eb_ok && each_ok;
            }
            if matches!(
                fn_nm,
                "len" | "word" | "counter" | "lo" | "hi" | "words" | "bytes_of" | "le_bytes" | "number.le"
            ) {
                return false;
            }
            let Some(def) = ctx.defs.get(fn_nm) else {
                return false;
            };
            is_byte_ensure_value(ctx, fuel - 1, &def.body)
        }
        _ => false,
    }
}

fn byte_contract(ctx: &FnCtx<'_>, w: usize) -> bool {
    let Some((ref nm, r, _)) = ctx.outs_list.get(w) else {
        return false;
    };
    if ctx.inouts_list.iter().any(|&(_, ir, _)| ir == *r) {
        return false;
    }
    if ctx.fixeds_list.iter().any(|&(_, fr, _)| fr == *r) {
        return false;
    }
    if ctx.fn_decl.ensuresw.iter().any(|(erun, _, _)| erun == nm) {
        return false;
    }
    ctx.fn_decl
        .ensures
        .iter()
        .any(|(erun, _, _, eval_e)| erun == nm && is_byte_ensure_value(ctx, DEEP, eval_e))
}

fn store_byte_mode(ctx: &FnCtx<'_>, w: usize, onm: &str, st: &SymState, off: &Row) -> bool {
    if st.wrote_w.keys().any(|&(ww, _)| ww == w) {
        return false;
    }
    if !off.v.is_empty() {
        return true;
    }
    let m4 = rem_floor_pos(&off.c, &Int::from(4));
    if !m4.is_zero() {
        return true;
    }
    if byte_contract(ctx, w) {
        return true;
    }
    if st.wrote.iter().any(|(wn, _, _)| wn == onm) {
        return true;
    }
    if let Some(ref rg) = st.range {
        if rg.run_name == onm {
            return true;
        }
    }
    false
}

fn sym_div_byte(st: &mut SymState, x: &Row) -> (Row, Row) {
    let m = Int::from(256);
    let mut all_div = true;
    let mut q_cs = Vec::with_capacity(x.v.len());
    for &(i, ref c) in &x.v {
        if let Some(q) = div_exact_pos(c, &m) {
            if !q.is_zero() {
                q_cs.push((i, q));
            }
        } else {
            all_div = false;
            break;
        }
    }
    if all_div {
        return (Row { c: div_floor_pos(&x.c, &m), v: q_cs }, r_const(rem_floor_pos(&x.c, &m)));
    }
    if st.facts.plain(&r_sub(&r_const_u64(255), x)) {
        return (r_const_i64(0), x.clone());
    }
    if let Some(qr) = sym_split(&st.facts, x, &m, &st.word32_vars) {
        return qr;
    }
    quot_rem(x, &m, st, true)
}

pub fn sym_store_bytes(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    w: usize,
    cnt: usize,
    off: &Row,
    val: &Row,
    k: usize,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let onm = &ctx.outs_list[w].0;
    entail(&st.facts, off, stream)?;
    entail(&st.facts, &r_sub(&r_const(Int::from(cnt) - Int::from(k)), off), stream)?;
    entail(&st.facts, val, stream)?;
    entail(&st.facts, &r_sub(&r_const_u64(M64_U64), val), stream)?;
    if st.wrote_w.keys().any(|&(ww, _)| ww == w) {
        return Err("byte-mode word store to an output buffer that words were written to".to_string());
    }
    if let Some(ref rg) = st.range {
        if rg.run_name == *onm {
            let b_lo = if rg.elem_bytes == 1 {
                rg.lo_row.clone()
            } else {
                r_scale(&Int::from(rg.elem_bytes as u64), &rg.lo_row)
            };
            let g = if rg.from_start {
                r_sub(off, &b_lo)
            } else {
                r_sub(&r_sub(&b_lo, off), &r_const_i64(k as i64))
            };
            entail(&st.facts, &g, stream)?;
        }
    }
    let mut cur_o = off.clone();
    let mut cur_x = val.clone();
    for step in 0..k {
        let (q, r) = sym_div_byte(st, &cur_x);
        let mut kept_w = Vec::with_capacity(st.wrote.len() + 1);
        kept_w.push((onm.clone(), cur_o.clone(), r));
        for (w_nm, o_prev, v_prev) in st.wrote.drain(..) {
            if w_nm != *onm {
                kept_w.push((w_nm, o_prev, v_prev));
            } else {
                let d = r_sub(&o_prev, &cur_o);
                if !d.v.is_empty() {
                    return Err("word store byte at offset not known apart from an earlier write".to_string());
                }
                if !d.c.is_zero() {
                    kept_w.push((w_nm, o_prev, v_prev));
                }
            }
        }
        st.wrote = kept_w;
        st.intact.remove(&w);
        st.spill.clear();
        if step + 1 < k {
            cur_o = r_add(&cur_o, &r_const_i64(1));
            cur_x = q;
        }
    }
    Ok(())
}

pub fn push_mut_bytes(
    st: &mut SymState,
    w: usize,
    cnt: usize,
    off: &Row,
    val: &Row,
    k: usize,
    clean: bool,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let Some((mut mv, bc)) = st.muts.get(&MutKey::Out(w)).cloned() else {
        return Err("a mutable byte run is not available at this point".to_string());
    };
    entail(&st.facts, off, stream)?;
    let hi_row = r_sub(&r_const(Int::from(cnt) - Int::from(k)), off);
    entail(&st.facts, &hi_row, stream)?;
    entail(&st.facts, val, stream)?;
    entail(&st.facts, &r_sub(&r_const_u64(M64_U64), val), stream)?;
    st.facts.push(off.clone());
    st.facts.push(hi_row);
    let mut cur_o = off.clone();
    let mut cur_x = val.clone();
    for step in 0..k {
        let (q, r) = sym_div_byte(st, &cur_x);
        mv = SpecVal::Put(Box::new(mv), cur_o.clone(), r, clean);
        st.muts.insert(MutKey::Out(w), (mv.clone(), bc));
        st.intact.remove(&w);
        st.spill.clear();
        if step + 1 < k {
            cur_o = r_add(&cur_o, &r_const_i64(1));
            cur_x = q;
        }
    }
    Ok(())
}

pub fn sym_store4(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    val: &Row,
    clean: bool,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if let Some((w, off, cnt)) = find_in_runs(addr, &ctx.outs_list) {
        if ctx.mut_run(w) {
            return push_mut_bytes(st, w, cnt, &off, val, 4, clean, stream);
        }
        if store_byte_mode(ctx, w, &ctx.outs_list[w].0, st, &off) {
            return sym_store_bytes(ctx, st, w, cnt, &off, val, 4, stream);
        }
        sym_touch(ctx, st, w);
    }
    let lo = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, val);
    sym_store_words(ctx, st, addr, &[lo], 1)
}

pub fn sym_store8_out(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    w: usize,
    cnt: usize,
    off: &Row,
    val: &Row,
    clean: bool,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if ctx.mut_run(w) {
        return push_mut_bytes(st, w, cnt, off, val, 8, clean, stream);
    }
    if store_byte_mode(ctx, w, &ctx.outs_list[w].0, st, off) {
        return sym_store_bytes(ctx, st, w, cnt, off, val, 8, stream);
    }
    if !off.v.is_empty() {
        return Err("8-byte output store at non-constant offset".to_string());
    }
    let Some(c) = off.c.to_usize() else {
        return Err("8-byte store outside output buffer, misaligned, or mixed with byte stores".to_string());
    };
    let onm = &ctx.outs_list[w].0;
    if !((c % 4) == 0 && c.checked_add(8).is_some_and(|e| e <= cnt)) || st.wrote.iter().any(|(wn, _, _)| wn == onm) {
        return Err("8-byte store outside output buffer, misaligned, or mixed with byte stores".to_string());
    }
    sym_touch(ctx, st, w);
    let (lo, hi) = if r_has_high(val) && is_word32_row(st, &r_word(val)) {
        let lo = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, val);
        let hi = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &r_high(val));
        (lo, hi)
    } else {
        let (q, _) = quot_rem(val, &Int::from(W32_U64), st, true);
        let lo = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, val);
        let hi = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &q);
        (lo, hi)
    };
    remember_store(st, w, c / 4, &[lo, hi]);
    Ok(())
}

fn sym_halves(
    st: &mut SymState,
    x: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    let rh = r_high(x);
    let (lo_row, hi_row) = if rh.c.is_zero() && rh.v.is_empty() && !x.v.is_empty() {
        let (q, rem) = quot_rem(x, &Int::from(W32_U64), st, true);
        (rem, q)
    } else {
        let wx = r_word(x);
        if !is_word32_row(st, &wx) {
            entail(&st.facts, &wx, stream)?;
            entail(&st.facts, &r_sub(&r_const_u64(W32_U64 - 1), &wx), stream)?;
        }
        (x.clone(), rh)
    };
    let zero = r_const_i64(0);
    let id0 = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &lo_row);
    let id1 = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &hi_row);
    let id2 = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &zero);
    let id3 = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &zero);
    Ok(vec![id0, id1, id2, id3])
}

pub fn vec_of(bind: &HashMap<String, BindVal>, nm: &str) -> Option<usize> {
    if nm == "xmm0" {
        return Some(0);
    }
    if is_vec_placeholder(nm) {
        if let Some(BindVal::Vec(r)) = bind.get(nm) {
            if *r < 32 {
                return Some(*r);
            }
        }
    }
    None
}

pub fn vec_of_512(bind: &HashMap<String, BindVal>, nm: &str) -> Option<usize> {
    if let Some(vph) = wide_to_vec(nm) {
        return vec_of(bind, vph);
    }
    if nm == "M" {
        if let Some(BindVal::Vec(m)) = bind.get("M") {
            if *m > 0 && *m < 8 {
                return Some(32 + *m);
            }
        }
    }
    None
}

pub fn sym_number(bind: &HashMap<String, BindVal>, ex: &EffExpr) -> Option<u64> {
    match ex {
        EffExpr::Number(n) => Some(*n),
        EffExpr::Name(nm) if is_num_placeholder(nm) => match bind.get(nm)? {
            BindVal::Num(s) => {
                let v = parse_int(s).ok()?;
                let m = rem_floor_pos(&v, &pow2(64));
                m.to_u64()
            }
            _ => None,
        },
        _ => None,
    }
}

pub fn reg_name_from_bind(bind: &HashMap<String, BindVal>, nm: &str) -> String {
    match bind.get(nm) {
        Some(BindVal::Reg(r)) => r.clone(),
        _ => nm.strip_prefix('.').unwrap_or(nm).to_string(),
    }
}

pub fn sym_reg_val(
    ctx: &FnCtx<'_>,
    bind: &HashMap<String, BindVal>,
    st: &SymState,
    ex: &EffExpr,
) -> Result<Option<(Row, bool)>, String> {
    match ex {
        EffExpr::Name(nm) if !is_num_placeholder(nm) => {
            let r = reg_name_from_bind(bind, nm);
            Ok(st.regs.get(&r).map(|row| (row.clone(), st.marks[&r])))
        }
        EffExpr::Call(f, args) if f == "on16" && args.len() == 1 => {
            if let EffExpr::Name(nm) = &args[0] {
                let r = reg_name_from_bind(bind, nm);
                if let Some(x) = st.regs.get(&r) {
                    let d = r_sub(x, &ctx.entry_regs[ctx.sp_reg]);
                    if ctx.is_arm && d.v.is_empty() && rem_floor_pos(&d.c, &Int::from(16)).is_zero() {
                        return Ok(Some((x.clone(), st.marks[&r])));
                    }
                    return Err("stack pointer is not shown to be 16-byte aligned for on16".to_string());
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

pub fn sym_word_addr(
    ctx: &FnCtx<'_>,
    bind: &HashMap<String, BindVal>,
    st: &SymState,
    args: &[EffExpr],
) -> Result<Row, String> {
    if args.len() != 2 && args.len() != 3 {
        return Err("word address needs 2 or 3 operands".to_string());
    }
    let msg = if args.len() == 2 {
        "word address needs a base register and displacement"
    } else {
        "indexed word address needs base, displacement, and index/offset"
    };
    let Some((rv, rmk)) = sym_reg_val(ctx, bind, st, &args[0])? else {
        return Err(msg.to_string());
    };
    let Some(k) = sym_number(bind, &args[1]) else {
        return Err(msg.to_string());
    };
    if rmk {
        return Err("word memory address depends on values kept out of the trace".to_string());
    }
    let base_disp = r_add(&r_signed(&rv), &r_signed(&r_const_u64(k)));
    if args.len() == 2 {
        return Ok(base_disp);
    }
    if let EffExpr::Number(n) = args[2] {
        return Ok(r_add(&base_disp, &r_const_u64(n)));
    }
    let Some((iv, imk)) = sym_reg_val(ctx, bind, st, &args[2])? else {
        return Err("indexed word address needs base, displacement, and index".to_string());
    };
    if imk {
        return Err("word memory address depends on values kept out of the trace".to_string());
    }
    Ok(r_add(&base_disp, &r_signed(&iv)))
}

pub fn frame_span_goals(ctx: &FnCtx<'_>, st: &SymState, a: &Row, size: i64) -> [Row; 3] {
    let o = r_sub(a, &ctx.entry_regs[ctx.sp_reg]);
    [
        r_sub(a, &st.regs[ctx.sp_reg]),
        r_add(&o, &r_const_i64(ctx.fn_decl.stack)),
        r_sub(&r_const_i64(-size), &o),
    ]
}

pub fn aligned64(a: &Row) -> bool {
    let s = Int::from(64);
    rem_floor_pos(&a.c, &s).is_zero() && a.v.iter().all(|(_, c)| rem_floor_pos(c, &s).is_zero())
}

fn cells_apart(o1: &Row, o2: &Row) -> bool {
    o1.v == o2.v && (&o1.c + Int::from(64) <= o2.c || &o2.c + Int::from(64) <= o1.c)
}

fn sym_spill_load(
    ctx: &FnCtx<'_>,
    bind: &HashMap<String, BindVal>,
    st: &SymState,
    args: &[EffExpr],
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    let a = sym_word_addr(ctx, bind, st, args)?;
    let fo = r_sub(&a, &ctx.entry_regs[ctx.sp_reg]);
    let Some(saved) = st.spill.get(&fo) else {
        return Err("aligned 512-bit load does not match a saved stack vector".to_string());
    };
    if !aligned64(&a) {
        return Err("aligned 512-bit load address is not 64-byte aligned".to_string());
    }
    for g in frame_span_goals(ctx, st, &a, 64) {
        entail(&st.facts, &g, stream)?;
    }
    Ok(saved.clone())
}

pub fn sym_spill_store(
    ctx: &FnCtx<'_>,
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    args: &[EffExpr],
    lanes: Vec<usize>,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let a = sym_word_addr(ctx, bind, st, args)?;
    if !aligned64(&a) {
        return Err("aligned 512-bit store address is not 64-byte aligned".to_string());
    }
    let fo = r_sub(&a, &ctx.entry_regs[ctx.sp_reg]);
    for g in frame_span_goals(ctx, st, &a, 64) {
        entail(&st.facts, &g, stream)?;
    }
    let mut stack_keys: Vec<i64> = st.stack_mem.keys().copied().collect();
    stack_keys.sort_unstable();
    for so in stack_keys {
        entail(&st.facts, &r_sub(&r_const_i64(so - 64), &fo), stream)?;
    }
    st.range = None;
    st.frame_w.clear();
    st.frame_b.clear();
    st.frame_runs.clear();
    st.frame_runs_clean.clear();
    st.keep_out_muts();
    st.spill.retain(|k, _| cells_apart(k, &fo));
    st.spill.insert(fo, lanes);
    Ok(())
}

fn find_lane(ctx: &FnCtx<'_>, addr: &Row, st: &SymState) -> Option<(usize, usize, usize, usize)> {
    for (&(fj, p), &v) in &st.known_load {
        if let Some(&(_, _, l_idx)) = ctx.tables_by_j.get(&fj) {
            if addr.coeff_is_one(v) {
                return Some((v, fj, p, l_idx));
            }
        }
    }
    None
}

fn sym_load_block(
    st: &mut SymState,
    v: usize,
    j: usize,
    p: usize,
    l_idx: usize,
    addr: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    if (p % 8) != 0 {
        return Err("block load through address not aligned in lane table".to_string());
    }
    let off = r_sub(addr, &r_var(v));
    entail(&st.facts, &off, stream)?;
    entail(
        &st.facts,
        &r_sub(&r_sub(&r_scale_i64(64, &r_var(l_idx)), &r_const_i64(64)), &off),
        stream,
    )?;
    let base_v = st.nvars;
    st.nvars += 16;
    let vs: Vec<usize> = (base_v..base_v + 16).collect();
    let ids: Vec<usize> = vs.iter().map(|&vi| st.tab.w_atom(&r_var(vi))).collect();
    st.known_block.insert(0, (j, p, off, vs));
    Ok(ids)
}

fn sym_mem512(
    ctx: &FnCtx<'_>,
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    op: &str,
    args: &[EffExpr],
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    if op == "mem512" {
        let a = sym_word_addr(ctx, bind, st, args)?;
        if let Some((v, fj, p, l_idx)) = find_lane(ctx, &a, st) {
            return sym_load_block(st, v, fj, p, l_idx, &a, stream);
        }
        let fo = r_sub(&a, &ctx.entry_regs[ctx.sp_reg]);
        if let Some(saved) = st.spill.get(&fo).cloned() {
            for g in frame_span_goals(ctx, st, &a, 64) {
                entail(&st.facts, &g, stream)?;
            }
            return Ok(saved);
        }
        return sym_load_words(ctx, st, &a, 16, stream);
    }
    if op == "mem512a" {
        return sym_spill_load(ctx, bind, st, args, stream);
    }
    Err(format!("512-bit memory op `{op}` not handled"))
}

pub fn sym_vec4(bind: &HashMap<String, BindVal>, st: &SymState, ex: &EffExpr) -> Option<Vec<usize>> {
    if let EffExpr::Name(nm) = ex {
        let r = vec_of(bind, nm)?;
        let v = st.vec.get(&r)?;
        if v.len() >= 4 {
            return Some(v[..4].to_vec());
        }
    }
    None
}

pub fn sym_vec16(bind: &HashMap<String, BindVal>, st: &SymState, ex: &EffExpr) -> Option<Vec<usize>> {
    if let EffExpr::Name(nm) = ex {
        let r = vec_of_512(bind, nm)?;
        let v = st.vec.get(&r)?;
        if v.len() == 16 {
            return Some(v.clone());
        }
    }
    None
}

// Lane permutations matching `core/table.py:MOVES`.
fn move_pick4(a: &[usize], b: &[usize], imm: u64) -> Vec<usize> {
    vec![
        a[(imm & 3) as usize],
        a[((imm >> 2) & 3) as usize],
        b[((imm >> 4) & 3) as usize],
        b[((imm >> 6) & 3) as usize],
    ]
}

fn move_blend4(a: &[usize], b: &[usize], imm: u64) -> Vec<usize> {
    (0..4).map(|k| if ((imm >> k) & 1) != 0 { b[k] } else { a[k] }).collect()
}

fn move_in_quarters(a: &[usize], b: &[usize], picks: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(16);
    for q in [0usize, 4, 8, 12] {
        for &p in picks {
            let v = if p < 4 { a[q + p] } else { b[q + (p - 4)] };
            out.push(v);
        }
    }
    out
}

fn move_quarters(a: &[usize], b: &[usize], imm: u64) -> Vec<usize> {
    let mut out = Vec::with_capacity(16);
    let q0 = (imm % 4) as usize;
    let q1 = ((imm / 4) % 4) as usize;
    let q2 = ((imm / 16) % 4) as usize;
    let q3 = ((imm / 64) % 4) as usize;
    out.extend_from_slice(&a[4 * q0..4 * q0 + 4]);
    out.extend_from_slice(&a[4 * q1..4 * q1 + 4]);
    out.extend_from_slice(&b[4 * q2..4 * q2 + 4]);
    out.extend_from_slice(&b[4 * q3..4 * q3 + 4]);
    out
}

pub fn eval_vec128(
    ctx: &FnCtx<'_>,
    ex: &EffExpr,
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    if let EffExpr::Name(_) = ex {
        return sym_vec4(bind, st, ex).ok_or_else(|| "128-bit vector register has unknown words".to_string());
    }
    let EffExpr::Call(f, args) = ex else {
        return Err(format!("128-bit vector expression `{ex:?}` not handled"));
    };
    match f.as_str() {
        "mem128" => {
            let a = sym_word_addr(ctx, bind, st, args)?;
            sym_load_words(ctx, st, &a, 4, stream)
        }
        "mem128a" => {
            let a = sym_word_addr(ctx, bind, st, args)?;
            if !is_aligned(ctx, &a, &Int::from(16)) {
                return Err("the aligned 16-byte load's address is not known to be 16-byte aligned".to_string());
            }
            sym_load_words(ctx, st, &a, 4, stream)
        }
        "words" => {
            if args.len() != 4 {
                return Err("`words` expects four constants".to_string());
            }
            let mut out = Vec::with_capacity(4);
            for a in args {
                let k = sym_number(bind, a).ok_or("`words` operand is not a constant")?;
                out.push(st.tab.w_atom(&r_const_u64(k)));
            }
            Ok(out)
        }
        "lanes_of64" => {
            if args.len() != 1 {
                return Err("`lanes_of64` expects one register".to_string());
            }
            let Some((rv, _)) = sym_reg_val(ctx, bind, st, &args[0])? else {
                return Err("`lanes_of64` operand is not a general register".to_string());
            };
            sym_halves(st, &rv, stream)
        }
        "lanes" => {
            if args.len() != 4 {
                return Err("`lanes` expects four lane selections".to_string());
            }
            let mut out = Vec::with_capacity(4);
            for a in args {
                let EffExpr::Lane(nm, idx) = a else {
                    return Err("invalid lane selector".to_string());
                };
                if *idx >= 4 {
                    return Err("invalid lane selector".to_string());
                }
                let vr = vec_of(bind, nm).ok_or("lane of unknown vector register")?;
                let v = st.vec.get(&vr).ok_or("lane of unknown vector register")?;
                let &tid = v.get(*idx).ok_or("lane of unknown vector register")?;
                out.push(tid);
            }
            Ok(out)
        }
        "each32" => {
            if args.len() != 3 {
                return Err("malformed `each32`".to_string());
            }
            let EffExpr::Name(op) = &args[0] else {
                return Err("malformed `each32`".to_string());
            };
            let x = sym_vec4(bind, st, &args[1]).ok_or("`each32` source vector has unknown words")?;
            if let Some(y) = sym_vec4(bind, st, &args[2]) {
                return match op.as_str() {
                    "add32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_add(a, b)).collect()),
                    "xor32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_xor(a, b)).collect()),
                    "and32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_and(a, b)).collect()),
                    "or32" => {
                        if x == y {
                            return Ok(x);
                        }
                        let pairs: Vec<(usize, usize)> = x.into_iter().zip(y).collect();
                        let turns = st
                            .tab
                            .or_turns(&pairs)
                            .ok_or("vector `or32` is not a word rotation")?;
                        Ok(turns.into_iter().map(|(a, n)| st.tab.w_rotr(a, n)).collect())
                    }
                    _ => Err(format!("128-bit `each32` op `{op}` not handled")),
                };
            }
            let n = sym_number(bind, &args[2]).ok_or("`each32` second operand has unknown words")?;
            match op.as_str() {
                "ror32" => Ok(x.into_iter().map(|a| st.tab.w_rotr(a, (n % 32) as u32)).collect()),
                "shl32" => Ok(x.into_iter().map(|a| st.tab.w_shl(a, n as u32)).collect()),
                "shr32" => Ok(x.into_iter().map(|a| st.tab.w_shr(a, n as u32)).collect()),
                _ => Err(format!("128-bit immediate `each32` op `{op}` not handled")),
            }
        }
        "shuffle_bytes" if args.len() == 2 => {
            let x = sym_vec4(bind, st, &args[0]).ok_or("`shuffle_bytes` vector has unknown words")?;
            let y = sym_vec4(bind, st, &args[1]).ok_or("`shuffle_bytes` vector has unknown words")?;
            let turn = st.tab.shuffle_turn(&y)
                .ok_or("the byte shuffle proof needs a constant selector that rotates every word by the same number of bytes")?;
            if turn == 0 { return Ok(x); }
            Ok(x.into_iter().map(|a| st.tab.w_rotr(a, turn)).collect())
        }
        "sha256msg1" | "sha256msg2" if args.len() == 2 => {
            let x = sym_vec4(bind, st, &args[0]).ok_or_else(|| format!("`{f}` vector has unknown words"))?;
            let y = sym_vec4(bind, st, &args[1]).ok_or_else(|| format!("`{f}` vector has unknown words"))?;
            let arr = if f == "sha256msg1" {
                st.tab.w_sha256_msg1(&x, &y)
            } else {
                st.tab.w_sha256_msg2(&x, &y)
            };
            Ok(arr.to_vec())
        }
        "sha256su1" | "sha256rnds2" | "sha256h" | "sha256h2" if args.len() == 3 => {
            let x = sym_vec4(bind, st, &args[0]).ok_or_else(|| format!("`{f}` vector has unknown words"))?;
            let y = sym_vec4(bind, st, &args[1]).ok_or_else(|| format!("`{f}` vector has unknown words"))?;
            let z = sym_vec4(bind, st, &args[2]).ok_or_else(|| format!("`{f}` vector has unknown words"))?;
            let arr = match f.as_str() {
                "sha256su1" => st.tab.w_sha256_su1(&x, &y, &z),
                "sha256rnds2" => st.tab.w_sha256_rnds2(&x, &y, &z),
                "sha256h" => st.tab.w_sha256_h(&x, &y, &z),
                _ => st.tab.w_sha256_h2(&x, &y, &z),
            };
            Ok(arr.to_vec())
        }
        "pick4" | "blend4" | "blend_halves" | "xar64" if args.len() == 3 => {
            let x = sym_vec4(bind, st, &args[0]).ok_or_else(|| format!("`{f}` needs two known vectors and an immediate"))?;
            let y = sym_vec4(bind, st, &args[1]).ok_or_else(|| format!("`{f}` needs two known vectors and an immediate"))?;
            let imm = sym_number(bind, &args[2]).ok_or_else(|| format!("`{f}` needs two known vectors and an immediate"))?;
            match f.as_str() {
                "pick4" => Ok(move_pick4(&x, &y, imm)),
                "blend4" => Ok(move_blend4(&x, &y, imm)),
                "xar64" => Ok(st.tab.w_xar64(&x, &y, imm).to_vec()),
                _ => {
                    let mut out = Vec::with_capacity(4);
                    for k in 0..4u32 {
                        let sel = (imm >> (2 * k)) & 3;
                        if sel == 0 {
                            out.push(x[k as usize]);
                        } else if sel == 3 {
                            out.push(y[k as usize]);
                        } else {
                            return Err("`blend_halves` splits a 32-bit word".to_string());
                        }
                    }
                    Ok(out)
                }
            }
        }
        _ => Err(format!("128-bit vector op `{f}` not handled")),
    }
}

fn each512_op(st: &mut SymState, op: &str, x: &[usize], y: &[usize]) -> Result<Vec<usize>, String> {
    match op {
        "add32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_add(a, b)).collect()),
        "xor32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_xor(a, b)).collect()),
        "and32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_and(a, b)).collect()),
        "ult32" => Ok(x.iter().zip(y.iter()).map(|(&a, &b)| st.tab.w_ult(a, b)).collect()),
        _ => Err(format!("512-bit `each32` op `{op}` not handled")),
    }
}

pub fn eval_vec512(
    ctx: &FnCtx<'_>,
    ex: &EffExpr,
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    if let EffExpr::Name(_) = ex {
        return sym_vec16(bind, st, ex).ok_or_else(|| "512-bit register has unknown lanes".to_string());
    }
    let EffExpr::Call(f, args) = ex else {
        return Err(format!("512-bit expression `{ex:?}` not handled"));
    };
    match f.as_str() {
        "zeros16" if args.is_empty() => {
            let z = st.tab.w_atom(&r_const_i64(0));
            Ok(vec![z; 16])
        }
        "spread16" if args.len() == 1 => {
            let EffExpr::Call(inner_f, inner_args) = &args[0] else {
                return Err("malformed `spread16`".to_string());
            };
            if inner_f != "lane32" || inner_args.len() != 1 {
                return Err("malformed `spread16`".to_string());
            }
            let mut scalar_src = &inner_args[0];
            if let EffExpr::Call(sf, sargs) = scalar_src {
                if sf == "mem32" {
                    let a = sym_word_addr(ctx, bind, st, sargs)?;
                    let ids = sym_load_words(ctx, st, &a, 1, stream)?;
                    return Ok(vec![ids[0]; 16]);
                }
                if sf == "low32" && sargs.len() == 1 {
                    scalar_src = &sargs[0];
                }
            }
            let (tv, _) = eval_table_expr(ctx, scalar_src, bind, st, stream)?;
            let val = tv.into_row("spread16")?;
            let w = st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, &val);
            Ok(vec![w; 16])
        }
        "mem512" | "mem512a" => sym_mem512(ctx, bind, st, f, args, stream),
        "each32" if args.len() == 3 => {
            let EffExpr::Name(op) = &args[0] else {
                return Err("malformed 512-bit `each32`".to_string());
            };
            let x = sym_vec16(bind, st, &args[1]).ok_or("512-bit `each32` source has unknown lanes")?;
            if op == "ror32" {
                let n = sym_number(bind, &args[2]).ok_or("512-bit `ror32` needs an immediate")?;
                return Ok(x.into_iter().map(|a| st.tab.w_rotr(a, (n % 32) as u32)).collect());
            }
            if let EffExpr::Call(bf, bargs) = &args[2] {
                if bf == "words16" && bargs.len() == 1 {
                    if let EffExpr::Name(nm) = &bargs[0] {
                        if let Some(BindVal::Num(raw)) = bind.get(nm) {
                            let raw_k = raw.split('#').next().unwrap_or(raw);
                            let n512 = parse_int(raw_k)?;
                            if op != "add32" {
                                return Err(format!("512-bit constant op `{op}` not handled"));
                            }
                            let mask32 = Int::from(M32_U64);
                            let mut out = Vec::with_capacity(16);
                            for (i, &a) in x.iter().enumerate() {
                                let k = ((&n512 >> (32 * i)) & &mask32).to_u64().unwrap();
                                out.push(st.tab.w_add_const(a, k));
                            }
                            return Ok(out);
                        }
                    }
                }
                let y = sym_mem512(ctx, bind, st, bf, bargs, stream)?;
                return each512_op(st, op, &x, &y);
            }
            let y = sym_vec16(bind, st, &args[2]).ok_or("512-bit `each32` second operand has unknown lanes")?;
            each512_op(st, op, &x, &y)
        }
        "choose16" if args.len() == 3 => {
            let EffExpr::Call(ef, eargs) = &args[1] else {
                return Err("malformed `choose16`".to_string());
            };
            if ef != "each32" || eargs.len() != 3 {
                return Err("malformed `choose16`".to_string());
            }
            let EffExpr::Name(op_nm) = &eargs[0] else {
                return Err("malformed `choose16`".to_string());
            };
            let m_vec = sym_vec16(bind, st, &args[0]).ok_or("`choose16` operand has unknown lanes")?;
            let a_vec = sym_vec16(bind, st, &eargs[1]).ok_or("`choose16` operand has unknown lanes")?;
            let b_vec = sym_vec16(bind, st, &eargs[2]).ok_or("`choose16` operand has unknown lanes")?;
            let c_vec = sym_vec16(bind, st, &args[2]).ok_or("`choose16` operand has unknown lanes")?;
            let new_vec = each512_op(st, op_nm, &a_vec, &b_vec)?;
            Ok((0..16).map(|i| st.tab.w_sel(m_vec[i], new_vec[i], c_vec[i])).collect())
        }
        "in_quarters" if args.len() == 6 => {
            let x = sym_vec16(bind, st, &args[0]).ok_or("invalid `in_quarters`")?;
            let y = sym_vec16(bind, st, &args[1]).ok_or("invalid `in_quarters`")?;
            let mut picks = Vec::with_capacity(4);
            for a in &args[2..] {
                let EffExpr::Number(p) = *a else { return Err("invalid `in_quarters`".to_string()); };
                if p >= 8 {
                    return Err("invalid `in_quarters`".to_string());
                }
                picks.push(p as usize);
            }
            Ok(move_in_quarters(&x, &y, &picks))
        }
        "quarters" if args.len() == 3 => {
            let x = sym_vec16(bind, st, &args[0]).ok_or("invalid `quarters`")?;
            let y = sym_vec16(bind, st, &args[1]).ok_or("invalid `quarters`")?;
            let imm = sym_number(bind, &args[2]).ok_or("invalid `quarters`")?;
            Ok(move_quarters(&x, &y, imm))
        }
        _ => Err(format!("512-bit op `{f}` not handled")),
    }
}

// ---------------------------------------------------------------------------
// Scalar table-expression evaluator
// ---------------------------------------------------------------------------

pub fn is_bit(st: &SymState, x: &Row) -> bool {
    let one = r_const_i64(1);
    st.facts.plain(x) && st.facts.plain(&r_sub(&one, x))
}

pub fn known_and(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    st.and_cache
        .get(&(x.clone(), y.clone()))
        .or_else(|| st.and_cache.get(&(y.clone(), x.clone())))
        .cloned()
}

fn plain_eq(st: &SymState, a: &Row, b: &Row) -> bool {
    a == b || (st.facts.plain(&r_sub(a, b)) && st.facts.plain(&r_sub(b, a)))
}

fn is_plain_zero(st: &SymState, r: &Row) -> bool {
    (r.v.is_empty() && r.c.is_zero())
        || st.facts.const_of(r).map_or(false, |k| k.is_zero())
}

pub fn known_xor(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    st.xor_cache
        .get(&(x.clone(), y.clone()))
        .or_else(|| st.xor_cache.get(&(y.clone(), x.clone())))
        .cloned()
}

fn known_xor_eq(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    let mut best: Option<usize> = None;
    for (&idx, (a, b)) in &st.xor_parts {
        if (plain_eq(st, a, x) && plain_eq(st, b, y))
            || (plain_eq(st, a, y) && plain_eq(st, b, x))
        {
            best = Some(match best {
                Some(prev) => prev.max(idx),
                None => idx,
            });
        }
    }
    best.map(r_var)
}

fn known_xor_parts(st: &SymState, r: &Row) -> Option<(Row, Row)> {
    let v = r_var_idx(r)?;
    st.xor_parts.get(&v).cloned()
}

fn erase_same(r: &Row, bag: &mut Vec<Row>) -> bool {
    if let Some(pos) = bag.iter().position(|a| a == r) {
        bag.remove(pos);
        true
    } else {
        false
    }
}

fn xor_insert(r: Row, bag: &mut Vec<Row>) {
    if r.v.is_empty() && r.c.is_zero() {
        return;
    }
    if !erase_same(&r, bag) {
        bag.insert(0, r);
    }
}

fn xor_pick_max(st: &SymState, bag: &[Row]) -> Option<(usize, Row, Row)> {
    let mut best: Option<(usize, Row, Row)> = None;
    for r in bag {
        if let Some(v) = r_var_idx(r) {
            if let Some((a, b)) = st.xor_parts.get(&v) {
                let take = match &best {
                    Some((v0, _, _)) => v > *v0,
                    None => true,
                };
                if take {
                    best = Some((v, a.clone(), b.clone()));
                }
            }
        }
    }
    best
}

fn xor_reduce(st: &SymState, mut fuel: usize, mut bag: Vec<Row>) -> Vec<Row> {
    while fuel > 0 && bag.len() > 1 {
        if bag.len() > 3 * fuel + 1 {
            break;
        }
        let Some((v, a, b)) = xor_pick_max(st, &bag) else {
            break;
        };
        if !erase_same(&r_var(v), &mut bag) {
            break;
        }
        xor_insert(a, &mut bag);
        xor_insert(b, &mut bag);
        fuel -= 1;
    }
    bag
}

fn known_xor_flat(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    let is_known = |r: &Row| r_var_idx(r).is_some_and(|v| st.xor_parts.contains_key(&v));
    if !is_known(x) && !is_known(y) {
        return None;
    }
    let mut init = Vec::new();
    xor_insert(x.clone(), &mut init);
    xor_insert(y.clone(), &mut init);
    let reduced = xor_reduce(st, 12, init);
    match reduced.len() {
        0 => Some(r_const_i64(0)),
        1 => Some(reduced.into_iter().next().unwrap()),
        _ => {
            let mut best: Option<usize> = None;
            for &idx in st.xor_parts.keys() {
                let mut bag = vec![r_var(idx)];
                xor_insert(x.clone(), &mut bag);
                xor_insert(y.clone(), &mut bag);
                if xor_reduce(st, 12, bag).is_empty() {
                    best = Some(match best {
                        Some(prev) => prev.max(idx),
                        None => idx,
                    });
                }
            }
            best.map(r_var)
        }
    }
}

fn bit_ceiling(facts: &FactList, r: &Row) -> Option<Int> {
    if r.v.is_empty() {
        return Some(r.c.clone());
    }
    let direct = facts.bound_of(r);
    if r.v.len() == 1 && r.v[0].1.is_one() {
        return direct;
    }
    direct.into_iter().chain(facts.row_upper_bound(r)).min()
}

/// Record the common operand width for AND, XOR or OR. Full words already have a bound.
fn bit_width_bound(st: &mut SymState, x: &Row, y: &Row, v: &Row) {
    let (Some(a), Some(b)) = (bit_ceiling(&st.facts, x), bit_ceiling(&st.facts, y)) else {
        return;
    };
    let bits = a.max(b).max(Int::one()).bits().min(64) as u32;
    if bits < 64 {
        st.facts.push(r_sub(&r_const(pow2(bits) - Int::one()), v));
    }
}

fn xor_const_fold(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    let cx = st.facts.const_of(x)?;
    let cy = st.facts.const_of(y)?;
    if cx.is_negative() || cy.is_negative() {
        return None;
    }
    let m64 = pow2(64);
    let ax = rem_floor_pos(&cx, &m64).to_u64()?;
    let ay = rem_floor_pos(&cy, &m64).to_u64()?;
    Some(r_const_u64(ax ^ ay))
}

fn xor_cancel_one(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    let m64 = r_const_u64(M64_U64);
    let (a, b) = known_xor_parts(st, x)?;
    if plain_eq(st, &b, y) && st.facts.plain(&r_sub(&m64, &a)) {
        return Some(a);
    }
    if plain_eq(st, &a, y) && st.facts.plain(&r_sub(&m64, &b)) {
        return Some(b);
    }
    None
}

fn xor_cancel(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    xor_cancel_one(st, x, y).or_else(|| xor_cancel_one(st, y, x))
}

fn sym_xor_bit_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    let one = r_const_i64(1);
    if y.v.is_empty() && y.c.is_zero() {
        return x.clone();
    }
    if x.v.is_empty() && x.c.is_zero() {
        return y.clone();
    }
    if y.v.is_empty() && y.c == Int::one() {
        return r_sub(&one, x);
    }
    if x.v.is_empty() && x.c == Int::one() {
        return r_sub(&one, y);
    }
    if x == y {
        return r_const_i64(0);
    }
    if let Some(hit) = known_xor(st, x, y) {
        return hit;
    }
    let two = r_const_i64(2);
    let idx = st.nvars;
    let v = st.fresh_var_u64();
    st.xor_cache.insert((x.clone(), y.clone()), v.clone());
    st.xor_parts.insert(idx, (x.clone(), y.clone()));
    st.facts.push(r_sub(&one, &v));
    st.facts.push(r_sub(&r_add(&v, y), x));
    st.facts.push(r_sub(&r_add(&v, x), y));
    st.facts.push(r_sub(&r_add(x, y), &v));
    st.facts.push(r_sub(&two, &r_add(&r_add(&v, x), y)));
    v
}

pub fn sym_xor_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    with_overlap(st, x, y, 2, xor_value)
}

fn xor_value(st: &mut SymState, x: &Row, y: &Row) -> Row {
    if plain_eq(st, x, y) {
        return r_const_i64(0);
    }
    if is_plain_zero(st, y) {
        return x.clone();
    }
    if is_plain_zero(st, x) {
        return y.clone();
    }
    if let Some(r) = xor_const_fold(st, x, y) {
        return r;
    }
    if let Some(r) = xor_cancel(st, x, y) {
        return r;
    }
    if is_bit(st, x) && is_bit(st, y) {
        return sym_xor_bit_known(st, x, y);
    }
    if let Some(hit) = known_xor_eq(st, x, y) {
        return hit;
    }
    if let Some(hit) = known_xor_flat(st, x, y) {
        return hit;
    }
    let idx = st.nvars;
    let v = st.fresh_var_u64();
    st.xor_cache.insert((x.clone(), y.clone()), v.clone());
    st.xor_parts.insert(idx, (x.clone(), y.clone()));
    st.facts.push(r_sub(&r_add(x, y), &v));
    st.facts.push(r_sub(&r_add(&v, x), y));
    st.facts.push(r_sub(&r_add(&v, y), x));
    bit_width_bound(st, x, y, &v);
    v
}

fn known_mul64_eq(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    let mut best: Option<usize> = None;
    for (&idx, (a, b)) in &st.mul64_parts {
        if (plain_eq(st, a, x) && plain_eq(st, b, y))
            || (plain_eq(st, a, y) && plain_eq(st, b, x))
        {
            best = Some(match best {
                Some(prev) => prev.max(idx),
                None => idx,
            });
        }
    }
    best.map(r_var)
}

pub fn sym_mul64_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    match (st.facts.const_of(x), st.facts.const_of(y)) {
        (Some(cx), Some(cy)) => return r_const(rem_floor_pos(&(cx * cy), &pow2(64))),
        (Some(cx), None) => return sym_low(&r_scale(&cx, y), &pow2(64), st),
        (None, Some(cy)) => return sym_low(&r_scale(&cy, x), &pow2(64), st),
        (None, None) => {}
    }
    if let Some(hit) = known_mul64_eq(st, x, y) {
        return hit;
    }
    let idx = st.nvars;
    let v = st.fresh_var_u64();
    st.mul64_parts.insert(idx, (x.clone(), y.clone()));
    v
}

pub fn and_bit_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    if y.v.is_empty() && y.c == Int::one() {
        return x.clone();
    }
    if x.v.is_empty() && x.c == Int::one() {
        return y.clone();
    }
    if (y.v.is_empty() && y.c.is_zero()) || (x.v.is_empty() && x.c.is_zero()) {
        return r_const_i64(0);
    }
    if let Some(hit) = known_and(st, x, y) {
        return hit;
    }
    let one = r_const_i64(1);
    let v = st.fresh_var_u64();
    st.and_cache.insert((x.clone(), y.clone()), v.clone());
    st.facts.push(r_sub(&one, &v));
    st.facts.push(r_sub(x, &v));
    st.facts.push(r_sub(y, &v));
    st.facts.push(r_sub(&r_add(&v, &one), &r_add(x, y)));
    v
}

fn sym_and_var(
    st: &mut SymState,
    x: &Row,
    y: &Row,
    mut stream: Option<&mut ProofStream<'_>>,
) -> Result<Row, String> {
    if let Some(ref mut strm) = stream {
        entail(&st.facts, x, strm)?;
        entail(&st.facts, y, strm)?;
    } else if !st.facts.plain(x) || !st.facts.plain(y) {
        return Err("non-negative operands required for bitwise AND".to_string());
    }
    if is_bit(st, x) && is_bit(st, y) {
        return Ok(and_bit_known(st, x, y));
    }
    if x == y {
        return Ok(x.clone());
    }
    if let Some(hit) = known_and(st, x, y) {
        return Ok(hit);
    }
    let v = st.fresh_var_u64();
    st.and_cache.insert((x.clone(), y.clone()), v.clone());
    st.facts.push(r_sub(x, &v));
    st.facts.push(r_sub(y, &v));
    bit_width_bound(st, x, y, &v);
    Ok(v)
}

pub fn sym_and_scalar(
    ctx: Option<&FnCtx<'_>>,
    st: &mut SymState,
    a: &Row,
    b: &Row,
    stream: Option<&mut ProofStream<'_>>,
) -> Result<Row, String> {
    let (val_x, mask_m) = match (st.facts.const_of(a), st.facts.const_of(b)) {
        (Some(am), Some(bm)) => {
            if !am.is_negative() && !bm.is_negative() {
                let m64 = pow2(64);
                let ax = rem_floor_pos(&am, &m64).to_u64().unwrap();
                let ay = rem_floor_pos(&bm, &m64).to_u64().unwrap();
                return Ok(r_const_u64(ax & ay));
            }
            (a.clone(), bm)
        }
        (_, Some(bm)) => (a.clone(), bm),
        (Some(am), None) => (b.clone(), am),
        (None, None) => return sym_and_var(st, a, b, stream),
    };
    let mask = mask_m.to_u64().ok_or("expected a 64-bit mask")?;
    Ok(sym_and_fields(ctx, st, val_x, mask))
}

fn sym_and_fields(ctx: Option<&FnCtx<'_>>, st: &mut SymState, mut val_x: Row, original: u64) -> Row {
    let mut rest = original;
    let mut offset = 0;
    let mut answer = r_const_i64(0);
    while let Some((k, w, high)) = mask_field(rest) {
        // A split at a byte boundary can recover individual input bytes.
        // When there is no exact split, select the field in the whole row.
        if high != 0 {
            if let Some((q, r)) = sym_split(&st.facts, &val_x, &pow2(k + w), &st.word32_vars) {
                let term = sym_and_field(None, st, &r, k, w);
                answer = r_add(&answer, &r_scale(&pow2(offset), &term));
                rest = high >> (k + w);
                val_x = q;
                offset += k + w;
                continue;
            }
        }
        let alignment = if rest == original && high == 0 { ctx } else { None };
        let term = sym_and_field(alignment, st, &val_x, k, w);
        answer = r_add(&answer, &r_scale(&pow2(offset), &term));
        rest = high;
    }
    answer
}

// Strip multiples of the modulus, or multiples of the scaled modulus
// before a known division. A nonnegative residual bounds the low bits.
fn low_ceiling(st: &SymState, x: &Row, modulus: &Int) -> Row {
    let (_, rest) = st.div_cache.iter().find_map(|((a, d), (q, r))| {
        if !d.is_positive() || !x.c.is_zero() || x.v.len() != 1 { return None; }
        if q == x { return Some(split_terms(a, &(d * modulus))); }
        let (idx, c) = &x.v[0];
        if r_var_idx(r) == Some(*idx) && rem_floor_pos(&(c * d), modulus).is_zero() {
            return Some(split_terms(&r_scale(c, a), modulus));
        }
        None
    }).unwrap_or_else(|| split_terms(x, modulus));
    if r_row_upper(&st.facts, &rest, &st.word32_vars).is_some() { rest } else { x.clone() }
}

fn sym_and_field(ctx: Option<&FnCtx<'_>>, st: &mut SymState, x: &Row, k: u32, w: u32) -> Row {
    let field = extract_field(ctx, st, x, k, w);
    if let Some(((a, b), _)) = st.or_cache.iter().find(|(_, result)| *result == x) {
        let modulus = pow2(k + w);
        let bound = r_add(&low_ceiling(st, a, &modulus), &low_ceiling(st, b, &modulus));
        st.facts.push(r_sub(&bound, &field));
    }
    field
}

fn extract_field(ctx: Option<&FnCtx<'_>>, st: &mut SymState, x: &Row, k: u32, w: u32) -> Row {
    if k == 0 {
        let m = pow2(w);
        if ctx.is_some_and(|c| is_aligned(c, x, &m)) {
            return r_const_i64(0);
        }
        return sym_low(x, &m, st);
    }
    let m = pow2(k);
    if k + w == 64 && ctx.is_some_and(|c| is_aligned(c, x, &m)) {
        return x.clone();
    }
    let q = sym_quot(x, &m, st);
    let bits = if k + w == 64 { q } else { sym_low(&q, &pow2(w), st) };
    r_scale(&m, &bits)
}

pub fn sym_or_scalar(st: &mut SymState, a: &Row, b: &Row) -> Row {
    with_overlap(st, a, b, 1, or_value)
}

// Subtract the common bits once from the sum for OR, twice for XOR.
fn with_overlap(
    st: &mut SymState, a: &Row, b: &Row, weight: i64,
    op: fn(&mut SymState, &Row, &Row) -> Row,
) -> Row {
    let before = st.nvars;
    let value = op(st, a, b);
    if st.nvars != before && (a.v.is_empty() || b.v.is_empty()) {
        let (x, mask) = if b.v.is_empty() { (a, b) } else { (b, a) };
        let bits = if mask.c.is_negative() { 0 } else { rem_floor_pos(&mask.c, &pow2(64)).to_u64().unwrap() };
        let overlap = sym_and_fields(None, st, x.clone(), bits);
        let diff = r_sub(&r_add(&value, &r_scale_i64(weight, &overlap)), &r_add(x, mask));
        st.facts.push(r_scale_i64(-1, &diff));
        st.facts.push(diff);
    }
    value
}

fn or_value(st: &mut SymState, a: &Row, b: &Row) -> Row {
    if b.v.is_empty() && b.c.is_zero() {
        return a.clone();
    }
    if a.v.is_empty() && a.c.is_zero() {
        return b.clone();
    }
    if disjoint_or(st, a, b) || disjoint_or(st, b, a) {
        return r_add(a, b);
    }
    if let Some(kb) = st.facts.const_of(b) {
        if let Some(ja) = small_bits(st, a) {
            if pow2(ja) <= kb {
                return or_small(st, a, &kb, ja);
            }
        }
    }
    if let Some(ka) = st.facts.const_of(a) {
        if let Some(jb) = small_bits(st, b) {
            if pow2(jb) <= ka {
                return or_small(st, b, &ka, jb);
            }
        }
    }
    or_known(st, a, b)
}

pub fn or_bit_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    if y.v.is_empty() && y.c.is_zero() {
        return x.clone();
    }
    if x.v.is_empty() && x.c.is_zero() {
        return y.clone();
    }
    if (y.v.is_empty() && y.c == Int::one()) || (x.v.is_empty() && x.c == Int::one()) {
        return r_const_i64(1);
    }
    if let Some(hit) = w_known_or(st, x, y) {
        return hit;
    }
    let one = r_const_i64(1);
    let v = st.fresh_var_u64();
    st.or_cache.insert((x.clone(), y.clone()), v.clone());
    st.facts.push(r_sub(&v, x));
    st.facts.push(r_sub(&v, y));
    st.facts.push(r_sub(&one, &v));
    st.facts.push(r_sub(&r_add(x, y), &v));
    v
}

fn or_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    if let Some(hit) = w_known_or(st, x, y) {
        return hit;
    }
    let v = st.fresh_var_u64();
    st.or_cache.insert((x.clone(), y.clone()), v.clone());
    st.facts.push(r_sub(&v, x));
    st.facts.push(r_sub(&v, y));
    st.facts.push(r_sub(&r_add(x, y), &v));
    bit_width_bound(st, x, y, &v);
    v
}

fn small_bits(st: &SymState, x: &Row) -> Option<u32> {
    for jbits in [8u32, 16, 32] {
        let lim = r_const(pow2(jbits) - Int::one());
        if st.facts.plain(x) && st.facts.plain(&r_sub(&lim, x)) {
            return Some(jbits);
        }
    }
    None
}

fn or_small(st: &mut SymState, x: &Row, k: &Int, jbits: u32) -> Row {
    let powj = pow2(jbits);
    let rem = rem_floor_pos(k, &powj);
    if rem.is_zero() {
        return r_add(x, &r_const(k.clone()));
    }
    let u = or_known(st, x, &r_const(rem.clone()));
    r_add(&u, &r_const(k - rem))
}

pub(crate) fn disjoint_or(st: &SymState, x: &Row, y: &Row) -> bool {
    let Some(u) = r_row_upper(&st.facts, y, &st.word32_vars) else {
        return false;
    };
    if u.is_negative() || (u.is_zero() && x.v.is_empty()) {
        return false;
    }
    for jbits in 1u32..64 {
        let m = pow2(jbits);
        if u < m && rem_floor_pos(&x.c, &m).is_zero() && x.v.iter().all(|(_, c)| rem_floor_pos(c, &m).is_zero()) {
            return true;
        }
    }
    false
}

pub fn counted_from(bbase: &Row, addr: &Row) -> bool {
    if !bbase.c.is_zero() {
        return false;
    }
    let Some(v_idx) = r_var_idx(bbase) else {
        return false;
    };
    addr.coeff_is_one(v_idx)
}

pub fn eval_table_expr(
    ctx: &FnCtx<'_>,
    ex: &EffExpr,
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(TableVal, bool), String> {
    match ex {
        EffExpr::Number(n) => Ok((TableVal::Row(r_const_u64(*n)), false)),
        EffExpr::Name(nm) => {
            if nm == "unknown" {
                return Ok((TableVal::Unknown, true));
            }
            if let Some(bv) = bind.get(nm) {
                match bv {
                    BindVal::Num(s) => return Ok((TableVal::Row(r_const(parse_int(s)?)), false)),
                    BindVal::Reg(r) => {
                        let rv = st.regs.get(r).ok_or_else(|| format!("unknown reg `{r}`"))?.clone();
                        return Ok((TableVal::Row(rv), st.marks[r]));
                    }
                    BindVal::Vec(_) => return Err(format!("unexpected vector placeholder `{nm}` in scalar expr")),
                }
            }
            let rv = st.regs.get(nm).ok_or_else(|| format!("unknown reg `{nm}`"))?.clone();
            Ok((TableVal::Row(rv), st.marks[nm]))
        }
        EffExpr::Call(op, args) => {
            let eval2 = |st: &mut SymState, stream: &mut ProofStream<'_>| -> Result<(Row, Row, bool), String> {
                let (va, ma) = eval_table_expr(ctx, &args[0], bind, st, stream)?;
                let (vb, mb) = eval_table_expr(ctx, &args[1], bind, st, stream)?;
                Ok((va.into_row(op)?, vb.into_row(op)?, ma || mb))
            };
            match op.as_str() {
            "add64" | "at" => {
                let (a, b, mk) = eval2(st, stream)?;
                let m64 = r_const_u64(M64_U64);
                let raw = r_add(&a, &b);
                if st.facts.plain(&raw) && st.facts.plain(&r_sub(&m64, &raw)) {
                    return Ok((TableVal::Row(raw), mk));
                }
                if let Some(ub) = row_word32_upper(st, &raw) {
                    if ub <= Int::from(M64_U64) {
                        return Ok((TableVal::Row(raw), mk));
                    }
                }
                let res = r_add(&r_signed(&a), &r_signed(&b));
                let plain_ok = st.facts.plain(&res) && st.facts.plain(&r_sub(&m64, &res));
                if !plain_ok {
                    if let Some(ub) = row_word32_upper(st, &res) {
                        if ub <= Int::from(M64_U64) {
                            return Ok((TableVal::Row(res), mk));
                        }
                    }
                    if matches!(stream.peek(), Some(crate::parser::ProofItem::Tag(t, _)) if t == "wrap") {
                        stream.pos += 1;
                        return Ok((TableVal::Row(sym_low(&r_add(&a, &b), &pow2(64), st)), mk));
                    }
                }
                entail(&st.facts, &res, stream)?;
                entail(&st.facts, &r_sub(&m64, &res), stream)?;
                Ok((TableVal::Row(res), mk))
            }
            "sub64" => {
                let (a, b, mk) = eval2(st, stream)?;
                let m64 = r_const_u64(M64_U64);
                let raw = r_sub(&a, &b);
                if st.facts.plain(&raw) && st.facts.plain(&r_sub(&m64, &raw)) {
                    return Ok((TableVal::Row(raw), mk));
                }
                if let Some(ub) = row_word32_upper(st, &raw) {
                    if ub <= Int::from(M64_U64) {
                        return Ok((TableVal::Row(raw), mk));
                    }
                }
                let res = r_sub(&a, &r_signed(&b));
                let plain_ok = (st.facts.plain(&res) && st.facts.plain(&r_sub(&m64, &res)))
                    || row_word32_upper(st, &res).is_some_and(|ub| ub <= Int::from(M64_U64));
                if !plain_ok && matches!(stream.peek(), Some(crate::parser::ProofItem::Tag(t, _)) if t == "wrap") {
                    stream.pos += 1;
                    let wrapped = sym_low(&r_add(&r_sub(&a, &b), &r_const(pow2(64))), &pow2(64), st);
                    return Ok((TableVal::Row(wrapped), mk));
                }
                entail(&st.facts, &res, stream)?;
                entail(&st.facts, &r_sub(&m64, &res), stream)?;
                Ok((TableVal::Row(res), mk))
            }
            "or64" => {
                let (a, b, mk) = eval2(st, stream)?;
                Ok((TableVal::Row(sym_or_scalar(st, &a, &b)), mk))
            }
            "xor64" => {
                let (a, b, mk) = eval2(st, stream)?;
                entail(&st.facts, &a, stream)?;
                entail(&st.facts, &b, stream)?;
                Ok((TableVal::Row(sym_xor_known(st, &a, &b)), mk))
            }
            "mul64" => {
                let (a, b, mk) = eval2(st, stream)?;
                entail(&st.facts, &a, stream)?;
                entail(&st.facts, &b, stream)?;
                Ok((TableVal::Row(sym_mul64_known(st, &a, &b)), mk))
            }
            "shl64" => {
                let (a, b, mk) = eval2(st, stream)?;
                let Some(bk) = st.facts.const_of(&b).and_then(|x| x.to_u32()) else {
                    return Err("non-constant or out-of-range shift in shl64".to_string());
                };
                if bk >= 64 {
                    return Err("non-constant or out-of-range shift in shl64".to_string());
                }
                if a.v.is_empty() {
                    let av = rem_floor_pos(&a.c, &pow2(64)).to_u64().unwrap();
                    return Ok((TableVal::Row(r_const_u64(av.wrapping_shl(bk))), mk));
                }
                let scale = pow2(bk);
                if bk <= 32 && is_word32_row(st, &a) {
                    return Ok((TableVal::Row(r_scale(&scale, &a)), mk));
                }
                let lim = pow2(64 - bk);
                let bound_goal = r_sub(&r_const(&lim - Int::one()), &a);
                if st.facts.plain(&bound_goal) {
                    return Ok((TableVal::Row(r_scale(&scale, &a)), mk));
                }
                let (tag_s, _) = stream.pop_tag()?;
                let tag_s = tag_s.to_string();
                if tag_s == "exact" {
                    entail(&st.facts, &bound_goal, stream)?;
                    return Ok((TableVal::Row(r_scale(&scale, &a)), mk));
                }
                if tag_s == "wrap" {
                    let low_a = sym_low(&a, &lim, st);
                    return Ok((TableVal::Row(r_scale(&scale, &low_a)), mk));
                }
                Err(format!("expected `exact` or `wrap` for shl64, got `{tag_s}`"))
            }
            "shr64" => {
                let (a, b, mk) = eval2(st, stream)?;
                let Some(bk) = st.facts.const_of(&b).and_then(|x| x.to_u32()) else {
                    return Err("non-constant or out-of-range shift in shr64".to_string());
                };
                if bk >= 64 {
                    return Err("non-constant or out-of-range shift in shr64".to_string());
                }
                if a.v.is_empty() {
                    let av = rem_floor_pos(&a.c, &pow2(64)).to_u64().unwrap();
                    return Ok((TableVal::Row(r_const_u64(av >> bk)), mk));
                }
                Ok((TableVal::Row(sym_quot(&a, &pow2(bk), st)), mk))
            }
            "and64" => {
                let (a, b, mk) = eval2(st, stream)?;
                let r = sym_and_scalar(Some(ctx), st, &a, &b, Some(stream))?;
                Ok((TableVal::Row(r), mk))
            }
            "low32" => {
                let (va, ma) = eval_table_expr(ctx, &args[0], bind, st, stream)?;
                let a = va.into_row(op)?;
                Ok((TableVal::Row(sym_low(&a, &pow2(32), st)), ma))
            }
            "low8" => {
                let (va, mut ma) = eval_table_expr(ctx, &args[0], bind, st, stream)?;
                let a = va.into_row(op)?;
                if let EffExpr::Name(nm) = &args[0] {
                    let rn = reg_name_from_bind(bind, nm);
                    if st.low_clean.contains(&rn) {
                        ma = false;
                    }
                }
                Ok((TableVal::Row(sym_low(&a, &Int::from(256), st)), ma))
            }
            "sub8" => {
                let (a, b, mk) = eval2(st, stream)?;
                let c256 = Int::from(256);
                let yb = sym_low(&b, &c256, st);
                let res = sym_low(&r_sub(&r_add(&a, &r_const_i64(256)), &yb), &c256, st);
                Ok((TableVal::Row(res), mk))
            }
            "setlow8" => {
                let (a, b, mk) = eval2(st, stream)?;
                let c256 = Int::from(256);
                let q = sym_quot(&a, &c256, st);
                let bl = sym_low(&b, &c256, st);
                Ok((TableVal::Row(r_add(&r_scale(&c256, &q), &bl)), mk))
            }
            "set16" => {
                if args.len() != 3 {
                    return Err("set16 expects 3 arguments".to_string());
                }
                let (va, ma) = eval_table_expr(ctx, &args[0], bind, st, stream)?;
                let (vb, mb) = eval_table_expr(ctx, &args[1], bind, st, stream)?;
                let (vc, mc) = eval_table_expr(ctx, &args[2], bind, st, stream)?;
                let a = va.into_row(op)?;
                let b = vb.into_row(op)?;
                let c = vc.into_row(op)?;
                if !a.v.is_empty() || !b.v.is_empty() || !c.v.is_empty() {
                    return Err("set16 expects constant operands".to_string());
                }
                let (Some(d), Some(imm), Some(sh)) = (a.c.to_u64(), b.c.to_u64(), c.c.to_u32()) else {
                    return Err("set16 expects non-negative constant operands and shift 0, 16, 32 or 48".to_string());
                };
                if sh != 0 && sh != 16 && sh != 32 && sh != 48 {
                    return Err("set16 expects non-negative constant operands and shift 0, 16, 32 or 48".to_string());
                }
                let mask: u64 = 0xFFFFu64 << sh;
                let res: u64 = (d & !mask) | ((imm & 0xFFFFu64) << sh);
                Ok((TableVal::Row(r_const_u64(res)), ma || mb || mc))
            }
            "data" => {
                let (va, ma) = eval_table_expr(ctx, &args[0], bind, st, stream)?;
                let a = va.into_row(op)?;
                if ctx.data_bytes.is_empty() || !a.v.is_empty() {
                    return Err("`data(I)` out of range or function has no read-only data".to_string());
                }
                let Some(off) = a.c.to_usize() else {
                    return Err("`data(I)` out of range or function has no read-only data".to_string());
                };
                if off >= ctx.data_bytes.len() {
                    return Err("`data(I)` out of range or function has no read-only data".to_string());
                }
                Ok((TableVal::Row(r_add(&ctx.data_var_row, &r_const_u64(off as u64))), ma))
            }
            "equal" => {
                let (a, b, mk) = eval2(st, stream)?;
                Ok((TableVal::Flag(FlagRel::Eq(a, b)), mk))
            }
            "below" => {
                let (a, b, mk) = eval2(st, stream)?;
                Ok((TableVal::Flag(FlagRel::Lt(a, b)), mk))
            }
            "mem8" | "mem16" | "mem32" | "mem64" => {
                let msz: usize = match op.as_str() {
                    "mem8" => 1,
                    "mem16" => 2,
                    "mem32" => 4,
                    _ => 8,
                };
                let (base, disp, mk) = eval2(st, stream)?;
                let addr = r_add(&r_signed(&base), &r_signed(&disp));
                if mk {
                    return Err(format!("{op} address depends on values kept out of the trace"));
                }
                // 1. Stack frame
                let off_row = r_sub(&addr, &ctx.entry_regs[ctx.sp_reg]);
                if off_row.v.is_empty() {
                    if let Some(sp_c) = ctx.cur_sp_off(st) {
                        if let Some(o) = off_row.c.to_i64() {
                            if sp_c <= o && o + (msz as i64) <= 0 {
                                if msz == 8 {
                                    if covers_frame_run(st, o, 8) {
                                        return sym_load_frame_run(ctx, st, &addr, 8, stream);
                                    }
                                    if let Some((vr, vmk)) = st.stack_mem.get(&o) {
                                        let mk = *vmk
                                            && !(frq_hit(ctx, st, &addr, 8)
                                                || mut_frame_clean(ctx, st, o, 8));
                                        return Ok((TableVal::Row(vr.clone()), mk));
                                    }
                                    if st.frame_w.contains_key(&o) && st.frame_w.contains_key(&(o + 4)) {
                                        let mk = !(frq_hit(ctx, st, &addr, 8)
                                            || mut_frame_clean(ctx, st, o, 8));
                                        return Ok((
                                            TableVal::Row(sym_load_word_scalar(ctx, st, &addr, 8, stream)?),
                                            mk,
                                        ));
                                    }
                                    if let Some(res) = sym_load_frame_mut(ctx, st, &addr, o, 8, stream) {
                                        return res;
                                    }
                                    return Err("a read of the frame where nothing was written".to_string());
                                }
                                if msz == 4 {
                                    if !st.frame_w.contains_key(&o) {
                                        if covers_frame_run(st, o, 4) {
                                            return sym_load_frame_run(ctx, st, &addr, 4, stream);
                                        }
                                        if let Some(res) = sym_load_frame_mut(ctx, st, &addr, o, 4, stream) {
                                            return res;
                                        }
                                    }
                                    let mk = !(frq_hit(ctx, st, &addr, 4)
                                        || mut_frame_clean(ctx, st, o, 4));
                                    return Ok((
                                        TableVal::Row(sym_load_word_scalar(ctx, st, &addr, 4, stream)?),
                                        mk,
                                    ));
                                }
                                if msz == 1 && -(ctx.fn_decl.stack as i128) <= (o as i128) {
                                    if let Some(vr) = st.frame_b.get(&o) {
                                        let mk = !(frq_hit(ctx, st, &addr, 1)
                                            || mut_frame_clean(ctx, st, o, 1));
                                        return Ok((TableVal::Row(vr.clone()), mk));
                                    }
                                    if covers_frame_run(st, o, 1) {
                                        return sym_load_frame_run(ctx, st, &addr, 1, stream);
                                    }
                                    if let Some(res) = sym_load_frame_mut(ctx, st, &addr, o, 1, stream) {
                                        return res;
                                    }
                                    return Err("a read of the frame where nothing was written".to_string());
                                }
                                if matches!(msz, 2 | 4 | 8) {
                                    if covers_frame_run(st, o, msz) {
                                        return sym_load_frame_run(ctx, st, &addr, msz, stream);
                                    }
                                    if let Some(res) = sym_load_frame_mut(ctx, st, &addr, o, msz, stream) {
                                        return res;
                                    }
                                }
                                return Err("a read of the frame that is not 1, 2, 4, or 8 bytes".to_string());
                            }
                        }
                    }
                }
                // 2. Read-only file data
                if let Some(doff) = ctx.data_off(&addr) {
                    if matches!(msz, 1 | 4 | 8) && doff >= 0 && (doff as usize) + msz <= ctx.data_bytes.len() {
                        return Ok((
                            TableVal::Row(r_const_u64(ctx.data_word(doff as usize, msz))),
                            false,
                        ));
                    }
                    return Err("a read of the file's read-only data out of bounds".to_string());
                }
                // 3. Byte-addressed `bytes` regions
                for (bnm, bbase) in &ctx.buf_base {
                    if !counted_from(bbase, &addr) {
                        continue;
                    }
                    let idx0 = r_sub(&addr, bbase);
                    let mut acc = r_const_i64(0);
                    let mut mul = Int::one();
                    for k_off in 0..msz {
                        let idx_k = if k_off == 0 {
                            idx0.clone()
                        } else {
                            r_add(&idx0, &r_const_u64(k_off as u64))
                        };
                        entail(&st.facts, &idx_k, stream)?;
                        entail(
                            &st.facts,
                            &r_sub(&r_sub(&ctx.buf_len[bnm], &idx_k), &r_const_i64(1)),
                            stream,
                        )?;
                        let bk_row = get_byte(bnm, &idx_k, st, Some(stream))?;
                        acc = r_add(&acc, &r_scale(&mul, &bk_row));
                        mul *= 256u32;
                    }
                    if idx0.v.is_empty() && !idx0.c.is_negative() {
                        if let Some(oc) = idx0.c.to_usize() {
                            if let Some(cnt) = ctx.fn_decl.args.iter().find_map(|a| {
                                if a.name == *bnm {
                                    if let ArgKind::BytesConst(n) = a.kind {
                                        Some(n)
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            }) {
                                if oc.checked_add(msz).is_some_and(|end| end <= cnt) {
                                    for (rx, ro, rsz, rbd) in &ctx.fn_decl.reg_bounds {
                                        if rx == bnm && *ro == oc && *rsz == msz {
                                            st.facts.push(r_sub(&r_const(rbd - Int::one()), &acc));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    return Ok((TableVal::Row(acc), !ctx.buf_clean[bnm]));
                }
                // 4. Out / in-out word runs (or byte-mode mutable runs)
                if let Some((w, off, cnt)) = find_in_runs(&addr, &ctx.outs_list) {
                    if ctx.mut_run(w) {
                        let Some((mv, bc)) = st.muts.get(&MutKey::Out(w)).cloned() else {
                            return Err("a mutable byte run is not available at this point".to_string());
                        };
                        if !matches!(msz, 1 | 2 | 4 | 8) {
                            return Err("a read of a mutable byte run must be one, two, four or eight bytes".to_string());
                        }
                        entail(&st.facts, &off, stream)?;
                        let hi_row = r_sub(&r_const(Int::from(cnt) - Int::from(msz)), &off);
                        entail(&st.facts, &hi_row, stream)?;
                        st.facts.push(off.clone());
                        st.facts.push(hi_row);
                        let val = read_mut_bytes(ctx, st, &mv, &off, msz, stream)?;
                        let clean = st.facts.plain(&off)
                            && st.facts.plain(&r_sub(&r_const(Int::from(cnt) - Int::from(msz)), &off))
                            && ctx.mut_clean_span(&st.facts, bc, &mv, &off, msz);
                        return Ok((TableVal::Row(val), !clean));
                    }
                    if matches!(msz, 4 | 8) {
                        return Ok((
                            TableVal::Row(sym_load_word_scalar(ctx, st, &addr, msz, stream)?),
                            true,
                        ));
                    }
                    return Err("a read of a run given only to write".to_string());
                }
                // 5. Fixed read-only word runs
                if let Some((fj, foff, fcnt)) = find_in_runs(&addr, &ctx.fixeds_list) {
                    let fnm = &ctx.fixeds_list[fj].0;
                    let fmk = ctx.hidden.contains(fnm);
                    if msz == 4 {
                        return Ok((
                            TableVal::Row(sym_load_word_scalar(ctx, st, &addr, 4, stream)?),
                            fmk,
                        ));
                    }
                    if msz == 8 && foff.v.is_empty() {
                        if let Some(c) = foff.c.to_usize() {
                            if c.checked_add(8).is_some_and(|e| e <= fcnt) {
                                if let Some(&v) = st.known_load.get(&(fj, c)) {
                                    return Ok((TableVal::Row(r_var(v)), fmk));
                                }
                                let v = st.nvars;
                                st.nvars += 1;
                                let vr = r_var(v);
                                st.known_load.insert((fj, c), v);
                                st.known_load_of.insert(v, (fj, c));
                                st.facts.push(vr.clone());
                                st.facts.push(r_sub(&r_const_u64(M64_U64), &vr));
                                for (m_nm, m_off, m_bnd) in &ctx.fn_decl.mbounds {
                                    if m_nm == fnm && *m_off == c as i64 {
                                        st.facts.push(r_sub(&r_const(m_bnd - Int::one()), &vr));
                                    }
                                }
                                return Ok((TableVal::Row(vr), fmk));
                            }
                        }
                    }
                    return Err("a read of a fixed run that is not 4 or 8 bytes within it".to_string());
                }
                // 6. Read-only value arrays
                if matches!(msz, 4 | 8) {
                    for &(_, r_idx, _, _, _) in &ctx.val_arrays_list {
                        let d = r_sub(&addr, &r_var(r_idx));
                        if d.v.is_empty() && !d.c.is_negative() && rem_floor_pos(&d.c, &Int::from(4)).is_zero() {
                            return Ok((
                                TableVal::Row(sym_load_word_scalar(ctx, st, &addr, msz, stream)?),
                                true,
                            ));
                        }
                    }
                }
                // 7. Dynamic 1/2/4/8-byte load from a byte-output call's local stack buffer (`frameRuns`)
                if matches!(msz, 1 | 2 | 4 | 8) && !st.frame_runs.is_empty() {
                    return sym_load_frame_run(ctx, st, &addr, msz, stream);
                }
                Err(format!("{op} address does not fall in any contract buffer or stack slot"))
            }
            "on16" => {
                if let Some((r, mk)) = sym_reg_val(ctx, bind, st, ex)? {
                    return Ok((TableVal::Row(r), mk));
                }
                eval_table_expr(ctx, &args[0], bind, st, stream)
            }
            _ => Err(format!("table op `{op}` not handled in verify2-rs")),
            }
        },
        EffExpr::Lane(_, _) => Err(format!("unsupported scalar lane expr {ex:?}")),
    }
}

#[cfg(test)]
mod flat_xor_tests {
    use super::*;

    fn fresh_state() -> SymState {
        SymState {
            nvars: 4,
            ..Default::default()
        }
    }

    #[test]
    fn xor_flat_assoc_comm_and_cancel_matches_lean() {
        let mut st = fresh_state();
        let (a, b, c, d) = (r_var(0), r_var(1), r_var(2), r_var(3));
        for v in [&a, &b, &c, &d] {
            st.facts.push(v.clone());
            st.facts.push(r_sub(&r_const_i64(255), v));
        }
        // Build (((a ^ b) ^ c) ^ d)
        let ab = sym_xor_known(&mut st, &a, &b);
        let abc = sym_xor_known(&mut st, &ab, &c);
        let abcd = sym_xor_known(&mut st, &abc, &d);
        // Re-associated & permuted ((d ^ b) ^ (a ^ c)) must reuse exact same variable!
        let db = sym_xor_known(&mut st, &d, &b);
        let ac = sym_xor_known(&mut st, &a, &c);
        let perm = sym_xor_known(&mut st, &db, &ac);
        assert_eq!(perm, abcd);
        // Multi-level cancellation: ((a ^ b) ^ c) ^ (b ^ a) == c
        let ba = sym_xor_known(&mut st, &b, &a);
        let rem = sym_xor_known(&mut st, &abc, &ba);
        assert_eq!(rem, c);
        // Complete cancellation: ((a ^ b) ^ c) ^ (c ^ (b ^ a)) == 0
        let cba = sym_xor_known(&mut st, &c, &ba);
        let z = sym_xor_known(&mut st, &abc, &cba);
        assert_eq!(z, r_const_i64(0));
    }
}
