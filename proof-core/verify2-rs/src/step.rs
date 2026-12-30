//! Symbolic instruction-effect evaluation (scalar, memory, 128-bit & 512-bit SIMD).

use std::collections::HashMap;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    mask_field, mask_span, parse_int, pow2, r_add, r_const, r_const_i64, r_const_u64, r_high, r_scale, r_scale_i64, r_signed, r_sub, r_var, r_var_idx,
    r_word, rem_floor_pos, FactList, Int, Row, M64_U64, W32_U64,
};
use crate::expr::{
    cut_span, entail, is_native, is_word32_row, quot_rem, r_row_upper, read_buf_span, row_word32_upper, split_terms, sym_low, sym_quot, sym_ror64, sym_split,
};
use crate::parser::{ArgKind, ProofStream, SExpr};
use crate::memory::{area_of, load_number, number, quiet_at, readable, Area};
use crate::state::{FlagRel, FnCtx, KnownBinOp, Made, SymState};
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
            let hi = r_sub(&r_const_u64(W32_U64 - 1), &r);
            if !(st.facts.plain(&r) && st.facts.plain(&hi)) {
                st.facts.push(hi);
                st.facts.push(r.clone());
            }
            return r;
        }
    }
    if let Some(v) = st.var_to_term.iter().filter_map(|(&v, &t)| (t == tid).then_some(v)).max() {
        return r_var(v);
    }
    let v = st.nvars;
    st.nvars += 1;
    st.word32_vars.insert(v);
    st.var_to_term.insert(v, tid);
    r_var(v)
}

/// A row seen to be a word: at once, or by its parts, as a number made of four bytes is.
fn is_word_row(st: &SymState, r: &Row) -> bool {
    is_word32_row(st, r) || r_row_upper(&st.facts, r, &st.word32_vars).is_some_and(|u| u < Int::from(W32_U64))
}

/// Give the unknown that `r` is the term of its word, where an operation on bits made it of words and it has no
/// term yet. So a word is followed through the general registers.
pub fn note_word(st: &mut SymState, r: &Row) {
    let Some(v) = r_var_idx(r) else { return };
    if st.var_to_term.contains_key(&v) {
        return;
    }
    let Some(mut made) = st.made.get(&v).cloned() else { return };
    if let Made::Low(x, 32) = &made {
        // (the low half of a product of two words is their product as words)
        if let Some(Made::Bin(KnownBinOp::Mul64, a, b)) = r_var_idx(x).and_then(|w| st.made.get(&w)) {
            if is_word_row(st, a) && is_word_row(st, b) {
                made = Made::Mul(a.clone(), b.clone());
            }
        }
    }
    let (x, y) = match &made {
        Made::Bin(KnownBinOp::Xor | KnownBinOp::And | KnownBinOp::Or, x, y) | Made::Mul(x, y) => (x, Some(y)),
        Made::Shr(x, n) if *n < 32 => (x, None),
        Made::Low(x, n) if *n <= 32 => (x, None),
        Made::Rotr(x, _) => (x, None),
        _ => return,
    };
    if !matches!(&made, Made::Low(_, 32) | Made::Rotr(..)) && !is_word_row(st, x) || y.is_some_and(|y| !is_word_row(st, y)) {
        return;
    }
    let mut term = |r: &Row| st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, r);
    let a = term(x);
    let id = match &made {
        Made::Shr(_, n) => st.tab.w_shr(a, *n),
        Made::Low(_, 32) => a,
        Made::Rotr(_, n) => st.tab.w_rotr(a, *n),
        Made::Low(_, n) => {
            let m = st.tab.w_atom(&r_const_u64((1u64 << n) - 1));
            st.tab.w_and(a, m)
        }
        Made::Bin(op, _, y) => {
            let b = term(y);
            match op {
                KnownBinOp::Xor => st.tab.w_xor(a, b),
                KnownBinOp::And => st.tab.w_and(a, b),
                KnownBinOp::Or => st.tab.w_or(a, b),
                KnownBinOp::Mul64 => unreachable!(),
            }
        }
        Made::Mul(_, y) => {
            let b = term(y);
            st.tab.w_mul(a, b)
        }
    };
    st.word32_vars.insert(v);
    st.var_to_term.insert(v, id);
}

/// Words read at a place that is a number divisible by four: of a run given to read, of a run given to read and to write or of
/// the frame, where it is known what words stand there.
pub fn sym_load_words(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    addr: &Row,
    width: usize,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    let bytes = 4 * width;
    let place = |off: &Row, what: &str| -> Result<usize, String> {
        let c = number(off).ok_or_else(|| format!("{bytes} bytes at a place of {what} that is no number"))?;
        c.to_usize().filter(|c| c % 4 == 0).ok_or_else(|| format!("{bytes} bytes that are not whole words of {what}"))
    };
    let within = |c: usize, count: usize| c.checked_add(bytes).is_some_and(|end| end <= count);
    match area_of(ctx, addr) {
        Some((Area::Out(w), off)) => {
            let c = place(&off, "a run given to write")?;
            if !readable(ctx, Area::Out(w)) {
                return Err("a read of a run given only to write".to_string());
            }
            if !within(c, ctx.outs_list[w].2) {
                return Err(format!("{bytes} bytes that are not whole words of a run given to write"));
            }
            st.touch(ctx, w);
            st.words_at(Area::Out(w), &Int::from(c), width)
                .ok_or_else(|| format!("{bytes} bytes of a run of which it is not known what words they are"))
        }
        Some((Area::Frame, off)) if number(&off).is_some() && ctx.cur_sp_off(st).is_some() => {
            let (o, sp) = (off.c, Int::from(ctx.cur_sp_off(st).expect("asked above")));
            let end = &o + Int::from(bytes);
            if o < sp || end.is_positive() {
                return Err(format!("{bytes} bytes that are not in the frame in use"));
            }
            st.touch_frame(&o, &end);
            st.words_at(Area::Frame, &o, width).ok_or_else(|| format!("{bytes} bytes of the frame that are not known words"))
        }
        _ => {
            let Some(&(base, len)) = ctx.regions_list.iter().find(|(base, _)| addr.coeff_is_one(*base)) else {
                return Err(format!("{bytes} bytes that are of no run of words given to read"));
            };
            let c = place(&r_sub(addr, &r_var(base)), "a run given to read")?;
            entail(&st.facts, &r_sub(&len.row(), &r_const(Int::from(c) + Int::from(bytes))), stream)?;
            Ok((0..width).map(|i| st.tab.intern(WordNode::Input(base, c / 4 + i))).collect())
        }
    }
}

/// The number of `size` bytes from `o` on of a run of bytes given to read, little-endian: one width-`size` span. (`Core.readSpan`)
pub fn read_run(ctx: &FnCtx<'_>, st: &mut SymState, run: &str, o: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    read_buf_span(ctx, st, run, o, size, stream)
}

/// The low half of a number turned right: a new unknown, which is a word.
pub fn turned(st: &mut SymState, x: Row, n: u32) -> Row {
    st.made.insert(st.nvars, Made::Rotr(x, n));
    st.fresh_var(0, W32_U64 - 1)
}

/// Four bytes at a place where words are known, as a number.
pub fn sym_load_word(ctx: &FnCtx<'_>, st: &mut SymState, addr: &Row, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    let ids = sym_load_words(ctx, st, addr, 1, stream)?;
    Ok(val_of_term(st, ids[0]))
}

pub fn is_byte_ensure_value(ctx: &FnCtx<'_>, fuel: usize, val_e: &SExpr) -> bool {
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
            if is_native(fn_nm) {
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

fn sym_mem512(
    ctx: &FnCtx<'_>,
    bind: &HashMap<String, BindVal>,
    st: &mut SymState,
    op: &str,
    args: &[EffExpr],
    stream: &mut ProofStream<'_>,
) -> Result<Vec<usize>, String> {
    if op != "mem512" {
        return Err(format!("512-bit memory op `{op}` not handled"));
    }
    let a = sym_word_addr(ctx, bind, st, args)?;
    sym_load_words(ctx, st, &a, 16, stream)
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
        "mem512" => sym_mem512(ctx, bind, st, f, args, stream),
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

pub fn known_bin(st: &SymState, op: KnownBinOp, x: &Row, y: &Row) -> Option<Row> {
    st.made
        .iter()
        .filter_map(|(&idx, m)| match m {
            Made::Bin(op2, a, b) if *op2 == op && ((a == x && b == y) || (a == y && b == x)) => Some(idx),
            _ => None,
        })
        .max()
        .map(r_var)
}

fn plain_eq(st: &SymState, a: &Row, b: &Row) -> bool {
    a == b || (st.facts.plain(&r_sub(a, b)) && st.facts.plain(&r_sub(b, a)))
}

fn is_plain_zero(st: &SymState, r: &Row) -> bool {
    (r.v.is_empty() && r.c.is_zero())
        || st.facts.const_of(r).map_or(false, |k| k.is_zero())
}

pub fn known_bin_eq(st: &SymState, op: KnownBinOp, x: &Row, y: &Row) -> Option<Row> {
    st.made
        .iter()
        .filter_map(|(&idx, m)| match m {
            Made::Bin(op2, a, b)
                if *op2 == op
                    && ((plain_eq(st, a, x) && plain_eq(st, b, y))
                        || (plain_eq(st, a, y) && plain_eq(st, b, x))) =>
            {
                Some(idx)
            }
            _ => None,
        })
        .max()
        .map(r_var)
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

/// The product of two numbers is no greater than this, where it is known of each that it is below some number less than 2^64.
pub fn product_ceiling(st: &SymState, x: &Row, y: &Row) -> Option<Int> {
    let small = |r| bit_ceiling(&st.facts, r).filter(|most| *most < pow2(64) - Int::one());
    Some(small(x)? * small(y)?)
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
    if let Some(hit) = known_bin_eq(st, KnownBinOp::Xor, x, y) {
        return hit;
    }
    let idx = st.nvars;
    let v = st.fresh_var_u64();
    st.made.insert(idx, Made::Bin(KnownBinOp::Xor, x.clone(), y.clone()));
    st.facts.push(r_sub(&r_add(x, y), &v));
    st.facts.push(r_sub(&r_add(&v, x), y));
    st.facts.push(r_sub(&r_add(&v, y), x));
    bit_width_bound(st, x, y, &v);
    v
}

pub fn sym_mul64_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    match (st.facts.const_of(x), st.facts.const_of(y)) {
        (Some(cx), Some(cy)) => return r_const(rem_floor_pos(&(cx * cy), &pow2(64))),
        (Some(cx), None) => return sym_low(&r_scale(&cx, y), &pow2(64), st),
        (None, Some(cy)) => return sym_low(&r_scale(&cy, x), &pow2(64), st),
        (None, None) => {}
    }
    if let Some(hit) = known_bin_eq(st, KnownBinOp::Mul64, x, y) {
        return hit;
    }
    let idx = st.nvars;
    let top = pow2(64) - Int::one();
    let v = st.fresh_below(product_ceiling(st, x, y).map_or(top.clone(), |most| most.min(top)));
    st.made.insert(idx, Made::Bin(KnownBinOp::Mul64, x.clone(), y.clone()));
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
    if let Some(hit) = known_bin(st, KnownBinOp::And, x, y) {
        return hit;
    }
    let one = r_const_i64(1);
    st.made.insert(st.nvars, Made::Bin(KnownBinOp::And, x.clone(), y.clone()));
    let v = st.fresh_var_u64();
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
) -> Row {
    if is_bit(st, x) && is_bit(st, y) {
        return and_bit_known(st, x, y);
    }
    if x == y {
        return x.clone();
    }
    if let Some(hit) = known_bin(st, KnownBinOp::And, x, y) {
        return hit;
    }
    st.made.insert(st.nvars, Made::Bin(KnownBinOp::And, x.clone(), y.clone()));
    let v = st.fresh_var_u64();
    st.facts.push(r_sub(x, &v));
    st.facts.push(r_sub(y, &v));
    bit_width_bound(st, x, y, &v);
    v
}

/// Where the contract promises words, a word cut by a mask with gaps (as `x & 0xff00ff00`) stays one unknown, so that
/// it is a term, and is not taken apart into the mask's pieces.
fn stays_word(ctx: Option<&FnCtx<'_>>, st: &SymState, x: &Row, m: &Int) -> bool {
    ctx.is_some_and(|c| c.promises_words)
        && m.is_positive()
        && *m < Int::from(W32_U64)
        && mask_span(m).is_none()
        && is_word_row(st, x)
}

pub fn sym_and_scalar(
    ctx: Option<&FnCtx<'_>>,
    st: &mut SymState,
    a: &Row,
    b: &Row,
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
        (_, Some(bm)) if stays_word(ctx, st, a, &bm) => return Ok(sym_and_var(st, a, b)),
        (_, Some(bm)) => (a.clone(), bm),
        (Some(am), None) if stays_word(ctx, st, b, &am) => return Ok(sym_and_var(st, b, a)),
        (Some(am), None) => (b.clone(), am),
        (None, None) => return Ok(sym_and_var(st, a, b)),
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
            let split = sym_split(&st.facts, &val_x, &pow2(k + w), &st.word32_vars);
            if let Some((q, r)) = split.or_else(|| cut_span(&val_x, &pow2(k + w), st)) {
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
// before a known division, a loaded word byte by byte. A nonnegative
// residual bounds the low bits.
fn low_ceiling(st: &mut SymState, x: &Row, modulus: &Int) -> Row {
    let (a, c, d) = st.div_cache.iter().find_map(|((a, d), (q, r))| {
        if !d.is_positive() || !x.c.is_zero() || x.v.len() != 1 { return None; }
        if q == x { return Some((a.clone(), Int::one(), d.clone())); }
        let (idx, c) = &x.v[0];
        if r_var_idx(r) == Some(*idx) && rem_floor_pos(&(c * d), modulus).is_zero() {
            return Some((a.clone(), c.clone(), Int::one()));
        }
        None
    }).unwrap_or_else(|| (x.clone(), Int::one(), Int::one()));
    let byte = pow2(8);
    let a = cut_span(&a, &byte, st).map_or(a, |(q, r)| r_add(&r, &r_scale(&byte, &q)));
    let (_, rest) = split_terms(&r_scale(&c, &a), &(d * modulus));
    if r_row_upper(&st.facts, &rest, &st.word32_vars).is_some() { rest } else { x.clone() }
}

fn sym_and_field(ctx: Option<&FnCtx<'_>>, st: &mut SymState, x: &Row, k: u32, w: u32) -> Row {
    let field = extract_field(ctx, st, x, k, w);
    if let Some(Made::Bin(KnownBinOp::Or, a, b)) = r_var_idx(x).and_then(|v| st.made.get(&v)).cloned() {
        let modulus = pow2(k + w);
        let bound = r_add(&low_ceiling(st, &a, &modulus), &low_ceiling(st, &b, &modulus));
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
    if let Some(hit) = known_bin(st, KnownBinOp::Or, x, y) {
        return hit;
    }
    let one = r_const_i64(1);
    st.made.insert(st.nvars, Made::Bin(KnownBinOp::Or, x.clone(), y.clone()));
    let v = st.fresh_var_u64();
    st.facts.push(r_sub(&v, x));
    st.facts.push(r_sub(&v, y));
    st.facts.push(r_sub(&one, &v));
    st.facts.push(r_sub(&r_add(x, y), &v));
    v
}

fn or_known(st: &mut SymState, x: &Row, y: &Row) -> Row {
    if let Some(hit) = known_bin(st, KnownBinOp::Or, x, y) {
        return hit;
    }
    st.made.insert(st.nvars, Made::Bin(KnownBinOp::Or, x.clone(), y.clone()));
    let v = st.fresh_var_u64();
    st.facts.push(r_sub(&v, x));
    st.facts.push(r_sub(&v, y));
    st.facts.push(r_sub(&r_add(x, y), &v));
    bit_width_bound(st, x, y, &v);
    v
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
            if let Some(n) = sym_number(bind, ex) {
                return Ok((TableVal::Row(r_const_u64(n)), false));
            }
            if let Some(bv) = bind.get(nm) {
                let BindVal::Reg(r) = bv else { return Err(format!("`{nm}` stands for no register here")) };
                let rv = st.regs.get(r).ok_or_else(|| format!("unknown reg `{r}`"))?.clone();
                return Ok((TableVal::Row(rv), st.marks[r]));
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
                Ok((TableVal::Row(sym_xor_known(st, &a, &b)), mk))
            }
            "mul64" => {
                let (a, b, mk) = eval2(st, stream)?;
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
                let r = sym_and_scalar(Some(ctx), st, &a, &b)?;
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
            // The low half of a number turned right.
            "ror32" => {
                let (a, b, mk) = eval2(st, stream)?;
                let Some(n @ 0..=31) = st.facts.const_of(&b).and_then(|n| n.to_u32()) else {
                    return Err("a turn of a word by what is no number below 32".to_string());
                };
                Ok((TableVal::Row(turned(st, a, n)), mk))
            }
            // A 64-bit number turned right.
            "ror64" => {
                let (a, b, mk) = eval2(st, stream)?;
                let Some(n @ 0..=63) = st.facts.const_of(&b).and_then(|n| n.to_u32()) else {
                    return Err("a 64-bit turn by what is no number below 64".to_string());
                };
                Ok((TableVal::Row(sym_ror64(&a, n, st)), mk))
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
                // a run of bytes given to read
                for (bnm, bbase) in &ctx.buf_base {
                    if !counted_from(bbase, &addr) {
                        continue;
                    }
                    let idx0 = r_sub(&addr, bbase);
                    // (at a place that is a number, what a run of words holds is a word of the table: below)
                    if number(&idx0).is_some() && ctx.fixeds_list.iter().any(|(x, _, _)| x == bnm) {
                        continue;
                    }
                    let acc = read_run(ctx, st, bnm, &idx0, msz, stream)?;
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
                // the frame, or a run given to write
                if let Some((area, o)) = area_of(ctx, &addr) {
                    let r = load_number(ctx, st, area, &o, msz, stream)?;
                    let quiet = quiet_at(&st.facts, area, &st.mem, &o, &r_add(&o, &r_const_u64(msz as u64)));
                    return Ok((TableVal::Row(r), !quiet));
                }
                // a run of a fixed count given to read
                if let Some((fj, foff, fcnt)) = find_in_runs(&addr, &ctx.fixeds_list) {
                    let (fnm, base, _) = &ctx.fixeds_list[fj];
                    let fmk = ctx.hidden.contains(fnm);
                    if msz == 4 {
                        return Ok((
                            TableVal::Row(sym_load_word(ctx, st, &addr, stream)?),
                            fmk,
                        ));
                    }
                    if msz == 8 && foff.v.is_empty() {
                        if let Some(c) = foff.c.to_usize() {
                            if c.checked_add(8).is_some_and(|e| e <= fcnt) {
                                if let Some(&v) = st.known_load.get(&(*base, c)) {
                                    return Ok((TableVal::Row(r_var(v)), fmk));
                                }
                                let v = st.nvars;
                                st.nvars += 1;
                                let vr = r_var(v);
                                st.known_load.insert((*base, c), v);
                                st.facts.push(vr.clone());
                                st.facts.push(r_sub(&r_const_u64(M64_U64), &vr));
                                return Ok((TableVal::Row(vr), fmk));
                            }
                        }
                    }
                    return Err("a read of a fixed run that is not 4 or 8 bytes within it".to_string());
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
