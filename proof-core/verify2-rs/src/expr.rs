//! Linear entailment, specification S-expression evaluation, word-level evaluation (`weval`),
//! records, value arrays, and loop/place invariant assertions for `ode-verify2`.

use std::collections::{HashMap, HashSet};

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_exact_pos, div_floor_pos, mask_span, parse_int, pow2, r_add, r_const, r_const_i64,
    r_const_u64, r_has_high, r_high, r_neg, r_prim_neq, r_refutes_rows_in, r_scale,
    r_scale_i64, r_sub, r_var, r_var_idx, r_word, rem_floor_pos, FactList, Int, Row, M64_U64,
    W32_U64,
};
use crate::parser::{Place, ProofItem, ProofStream, SExpr};
use crate::state::{
    mut_all_clean, set_mut_put_clean, sexpr_is_num, FlatKey, FnCtx, MutKey, RangeState, RecField,
    RegionLen, SpecVal, SymState, WVal,
};
use crate::step::{
    and_bit_known, is_bit, known_and, known_xor, or_bit_known, row_split_mod, sym_and_scalar, sym_mul64_known,
    sym_or_scalar, sym_xor_known,
};
use crate::word::{merge_add, WordNode, WordTab};

fn refute(
    facts: &FactList,
    extra: &[Row],
    stream: &mut ProofStream<'_>,
    what: &str,
) -> Result<(), String> {
    match stream.pop()? {
        ProofItem::RefuteRows(start_rows, steps) => {
            if !r_refutes_rows_in(facts, extra, start_rows, steps) {
                return Err(format!("explicit-row arithmetic proof does not refute {what}"));
            }
            Ok(())
        }
        other => Err(format!("expected arithmetic proof for {what}, got {other:?}")),
    }
}

pub fn entail(facts: &FactList, g: &Row, stream: &mut ProofStream<'_>) -> Result<(), String> {
    if facts.plain(g) {
        return Ok(());
    }
    refute(facts, &[r_neg(g)], stream, "negated goal")
}

pub fn refute_dead(facts: &FactList, extra: &[Row], stream: &mut ProofStream<'_>) -> Result<(), String> {
    refute(facts, extra, stream, "dead branch")
}

pub fn entail_eq(facts: &FactList, a: &Row, b: &Row, stream: &mut ProofStream<'_>) -> Result<(), String> {
    entail(facts, &r_sub(a, b), stream)?;
    entail(facts, &r_sub(b, a), stream)
}

pub fn linpre_row<'a>(
    k: &Int,
    terms: &[(String, Int)],
    get: impl Fn(&str) -> Option<&'a Row>,
) -> Result<Row, String> {
    let mut row = r_const(k.clone());
    for (anm, coeff) in terms {
        let Some(v) = get(anm) else {
            return Err(format!("linear entry condition names `{anm}`, which is no number here"));
        };
        row = r_add(&row, &r_scale(coeff, v));
    }
    Ok(row)
}

pub fn r_same_row(facts: &FactList, a: &Row, b: &Row) -> bool {
    if a == b {
        return true;
    }
    facts.plain(&r_sub(a, b)) && facts.plain(&r_sub(b, a))
}

pub fn is_word32_row(st: &SymState, row: &Row) -> bool {
    if row.v.is_empty() {
        return !row.c.is_negative() && row.c < Int::from(W32_U64);
    }
    if let Some(vi) = r_var_idx(row) {
        if st.word32_vars.contains(&vi) {
            return true;
        }
    }
    st.facts.plain(row) && st.facts.plain(&r_sub(&r_const_u64(W32_U64 - 1), row))
}

pub fn row_word32_upper(st: &SymState, row: &Row) -> Option<Int> {
    if row.c.is_negative() || row.v.is_empty() {
        return None;
    }
    let wmax = Int::from(W32_U64 - 1);
    let mut tot = row.c.clone();
    for &(i, ref c) in &row.v {
        if c.is_negative() || !st.word32_vars.contains(&i) {
            return None;
        }
        tot += c * &wmax;
    }
    Some(tot)
}

pub fn r_row_upper(facts: &FactList, row: &Row, wvars: &HashSet<usize>) -> Option<Int> {
    if row.c.is_negative() {
        return None;
    }
    let wmax = Int::from(W32_U64 - 1);
    let mut total = row.c.clone();
    for &(i, ref c) in &row.v {
        if c.is_negative() {
            return None;
        }
        let vi = r_var(i);
        let ub = if facts.plain(&vi) {
            facts.bound_of(&vi).or_else(|| if wvars.contains(&i) { Some(wmax.clone()) } else { None })
        } else if wvars.contains(&i) {
            Some(wmax.clone())
        } else {
            None
        }?;
        total += c * ub;
    }
    Some(total)
}

/// Pull out whole multiples. The remaining terms need not yet be in [0,m).
pub fn split_terms(x: &Row, m: &Int) -> (Row, Row) {
    let mut q_cs = Vec::with_capacity(x.v.len());
    let mut r_cs = Vec::with_capacity(x.v.len());
    for &(i, ref c) in &x.v {
        if let Some(q) = div_exact_pos(c, m) {
            if !q.is_zero() {
                q_cs.push((i, q));
            }
        } else {
            r_cs.push((i, c.clone()));
        }
    }
    let q = Row { c: div_floor_pos(&x.c, m), v: q_cs };
    let r = Row { c: rem_floor_pos(&x.c, m), v: r_cs };
    (q, r)
}

pub fn sym_split(facts: &FactList, x: &Row, m: &Int, wvars: &HashSet<usize>) -> Option<(Row, Row)> {
    let (q, r) = split_terms(x, m);
    let ub = r_row_upper(facts, &r, wvars)?;
    if ub < *m {
        Some((q, r))
    } else {
        None
    }
}

pub fn quot_rem(x: &Row, m: &Int, st: &mut SymState, nonneg: bool) -> (Row, Row) {
    let key = (x.clone(), m.clone());
    if let Some(hit) = st.div_cache.get(&key) {
        return hit.clone();
    }
    let q_idx = st.nvars;
    let r_idx = q_idx + 1;
    st.nvars += 2;
    let q = r_var(q_idx);
    let rem = r_var(r_idx);
    st.facts.push(rem.clone());
    st.facts.push(r_sub(&r_const(m - Int::one()), &rem));
    let mq_rem = r_add(&r_scale(m, &q), &rem);
    st.facts.push(r_sub(x, &mq_rem));
    st.facts.push(r_sub(&mq_rem, x));
    if nonneg || (x.v.is_empty() && !x.c.is_negative()) || st.facts.contains_exact(x) {
        st.facts.push(q.clone());
        let mut best: Option<Int> = None;
        for fact in &st.facts.items {
            let s = r_add(fact, x);
            if s.v.is_empty() {
                if best.as_ref().map_or(true, |b| s.c < *b) {
                    best = Some(s.c);
                }
            }
        }
        if let Some(b) = best {
            st.facts.push(r_sub(&r_const(div_floor_pos(&b, m)), &q));
        }
    }
    st.div_cache.insert(key, (q.clone(), rem.clone()));
    if *m == Int::from(W32_U64) {
        st.known_div_rem.insert(r_idx, x.clone());
    }
    (q, rem)
}

pub fn sym_low(x: &Row, m: &Int, st: &mut SymState) -> Row {
    if x.v.iter().all(|(_, c)| rem_floor_pos(c, m).is_zero()) {
        return r_const(rem_floor_pos(&x.c, m));
    }
    if *m == Int::from(W32_U64) && is_word32_row(st, x) {
        return x.clone();
    }
    if st.facts.row_bounded_by(x, &(m - Int::one())) {
        return x.clone();
    }
    if let Some((_, r)) = sym_split(&st.facts, x, m, &st.word32_vars) {
        return r;
    }
    quot_rem(x, m, st, true).1
}

pub fn sym_quot(x: &Row, m: &Int, st: &mut SymState) -> Row {
    if x.v.iter().all(|(_, c)| rem_floor_pos(c, m).is_zero()) {
        let q_cs: Vec<(usize, Int)> = x
            .v
            .iter()
            .filter_map(|(i, c)| {
                let q = div_floor_pos(c, m);
                if q.is_zero() { None } else { Some((*i, q)) }
            })
            .collect();
        return Row { c: div_floor_pos(&x.c, m), v: q_cs };
    }
    if let Some((q, _)) = sym_split(&st.facts, x, m, &st.word32_vars) {
        return q;
    }
    quot_rem(x, m, st, true).0
}

pub fn get_byte(
    buf: &str,
    idx_row: &Row,
    st: &mut SymState,
    mut stream: Option<&mut ProofStream<'_>>,
) -> Result<Row, String> {
    let key = (buf.to_string(), idx_row.clone());
    if let Some(v) = st.byte_cache.get(&key).cloned() {
        if !st.facts.contains_exact(&v) {
            st.facts.push(v.clone());
            st.facts.push(r_sub(&r_const_u64(255), &v));
        }
        return Ok(v);
    }
    if let Some(ref mut strm) = stream {
        match strm.peek() {
            Some(ProofItem::Tag(tag, _)) if tag == "newbyte" => {
                strm.pos += 1;
            }
            Some(ProofItem::Tag(tag, want_v)) if tag == "samebyte" => {
                let want_v = *want_v;
                strm.pos += 1;
                let want_row = r_var(want_v);
                let found = st
                    .byte_cache
                    .iter()
                    .find(|((b2, _), v2)| b2 == buf && **v2 == want_row)
                    .map(|((_, o2), v2)| (o2.clone(), v2.clone()));
                let Some((o2, v2)) = found else {
                    return Err(format!("samebyte names unknown var v{want_v} not in buffer {buf}"));
                };
                entail(&st.facts, &r_sub(idx_row, &o2), strm)?;
                entail(&st.facts, &r_sub(&o2, idx_row), strm)?;
                if !st.facts.contains_exact(&v2) {
                    st.facts.push(v2.clone());
                    st.facts.push(r_sub(&r_const_u64(255), &v2));
                }
                return Ok(v2);
            }
            _ => {}
        }
    }
    let v = st.fresh_var(0, 255);
    st.byte_cache.insert(key, v.clone());
    Ok(v)
}

fn row_plain_eq(facts: &FactList, a: &Row, b: &Row) -> bool {
    a == b || (facts.plain(&r_sub(a, b)) && facts.plain(&r_sub(b, a)))
}

fn mut_arg_plain_eq(facts: &FactList, a: &SpecVal, b: &SpecVal) -> bool {
    match (a, b) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => row_plain_eq(facts, r1, r2),
        (SpecVal::Buf(b1), SpecVal::Buf(b2)) => b1 == b2,
        (SpecVal::Slice(b1, o1, l1), SpecVal::Slice(b2, o2, l2)) => {
            b1 == b2 && row_plain_eq(facts, o1, o2) && row_plain_eq(facts, l1, l2)
        }
        (SpecVal::InRun(w1), SpecVal::InRun(w2)) => w1 == w2,
        (SpecVal::MutCall(n1, f1, a1), SpecVal::MutCall(n2, f2, a2)) => {
            n1 == n2 && f1 == f2 && mut_args_plain_eq(facts, a1, a2)
        }
        (SpecVal::Put(b1, o1, v1, _), SpecVal::Put(b2, o2, v2, _)) => {
            mut_arg_plain_eq(facts, b1, b2)
                && row_plain_eq(facts, o1, o2)
                && row_plain_eq(facts, v1, v2)
        }
        _ => a == b,
    }
}

fn mut_args_plain_eq(facts: &FactList, a: &[SpecVal], b: &[SpecVal]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| mut_arg_plain_eq(facts, x, y))
}

fn mut_arg_plain_neq(facts: &FactList, a: &SpecVal, b: &SpecVal) -> bool {
    match (a, b) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => {
            facts.plain(&r_sub(r1, &r_add(r2, &r_const_i64(1))))
                || facts.plain(&r_sub(r2, &r_add(r1, &r_const_i64(1))))
        }
        (SpecVal::Buf(b1), SpecVal::Buf(b2)) => b1 != b2,
        (SpecVal::InRun(w1), SpecVal::InRun(w2)) => w1 != w2,
        _ => false,
    }
}

fn mut_args_plain_neq(facts: &FactList, a: &[SpecVal], b: &[SpecVal]) -> bool {
    a.iter()
        .zip(b.iter())
        .any(|(x, y)| mut_arg_plain_neq(facts, x, y))
}

fn mut_arg_eq(
    facts: &FactList,
    a: &SpecVal,
    b: &SpecVal,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    match (a, b) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => {
            entail(facts, &r_sub(r1, r2), stream)?;
            entail(facts, &r_sub(r2, r1), stream)
        }
        (SpecVal::Buf(b1), SpecVal::Buf(b2)) => {
            if b1 == b2 {
                Ok(())
            } else {
                Err("mutable byte-list call arguments differ".to_string())
            }
        }
        (SpecVal::Slice(b1, o1, l1), SpecVal::Slice(b2, o2, l2)) => {
            if b1 != b2 {
                return Err("mutable byte-list call arguments differ".to_string());
            }
            entail(facts, &r_sub(o1, o2), stream)?;
            entail(facts, &r_sub(o2, o1), stream)?;
            entail(facts, &r_sub(l1, l2), stream)?;
            entail(facts, &r_sub(l2, l1), stream)
        }
        (SpecVal::InRun(w1), SpecVal::InRun(w2)) => {
            if w1 == w2 {
                Ok(())
            } else {
                Err("mutable byte-list call arguments differ".to_string())
            }
        }
        (SpecVal::MutCall(n1, f1, a1), SpecVal::MutCall(n2, f2, a2)) => {
            if n1 == n2 && f1 == f2 {
                mut_args_eq(facts, a1, a2, stream)
            } else {
                Err("mutable byte-list call arguments differ".to_string())
            }
        }
        (SpecVal::Put(b1, o1, v1, _), SpecVal::Put(b2, o2, v2, _)) => {
            mut_arg_eq(facts, b1, b2, stream)?;
            entail(facts, &r_sub(o1, o2), stream)?;
            entail(facts, &r_sub(o2, o1), stream)?;
            entail(facts, &r_sub(v1, v2), stream)?;
            entail(facts, &r_sub(v2, v1), stream)
        }
        _ => {
            if a == b {
                Ok(())
            } else {
                Err("mutable byte-list call arguments differ".to_string())
            }
        }
    }
}

fn mut_args_eq(
    facts: &FactList,
    a: &[SpecVal],
    b: &[SpecVal],
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if a.len() != b.len() {
        return Err("mutable byte-list call argument count differs".to_string());
    }
    for (x, y) in a.iter().zip(b.iter()) {
        mut_arg_eq(facts, x, y, stream)?;
    }
    Ok(())
}

fn lookup_mut_byte(
    facts: &FactList,
    mv: &SpecVal,
    off: &Row,
    cache: &[(SpecVal, Row, Row)],
) -> Option<Row> {
    for (mv2, o2, v) in cache {
        if mut_arg_plain_eq(facts, mv, mv2) && row_plain_eq(facts, off, o2) {
            return Some(v.clone());
        }
    }
    None
}

fn lookup_mut_call_byte(
    facts: &FactList,
    f: &str,
    args: &[SpecVal],
    off: &Row,
    cache: &[(SpecVal, Row, Row)],
) -> Option<Row> {
    for (mv2, o2, v) in cache {
        if let SpecVal::MutCall(_, f2, args2) = mv2 {
            if f2 == f
                && mut_args_plain_eq(facts, args2, args)
                && row_plain_eq(facts, off, o2)
            {
                return Some(v.clone());
            }
        }
    }
    None
}

pub fn read_base_mut_byte(
    st: &mut SymState,
    mv: &SpecVal,
    n: usize,
    off: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    entail(&st.facts, off, stream)?;
    entail(&st.facts, &r_sub(&r_const(Int::from(n) - Int::one()), off), stream)?;
    if let Some(v) = lookup_mut_byte(&st.facts, mv, off, &st.mut_bytes) {
        return Ok(v);
    }
    let idx = st.nvars;
    st.nvars += 1;
    let v = r_var(idx);
    st.mut_bytes.insert(0, (mv.clone(), off.clone(), v.clone()));
    st.facts.push(r_sub(&r_const_u64(255), &v));
    st.facts.push(v.clone());
    Ok(v)
}

pub fn read_in_run_byte(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    w: usize,
    off: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    let Some(&(_, _, n)) = ctx.outs_list.get(w) else {
        return Err("no such mutable run of bytes".to_string());
    };
    read_base_mut_byte(st, &SpecVal::InRun(w), n, off, stream)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CmpOrd {
    Lt,
    Eq,
    Gt,
}

fn compare_rows(
    facts: &FactList,
    a: &Row,
    b: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<CmpOrd, String> {
    let diff = r_sub(a, b);
    if diff.v.is_empty() {
        return Ok(if diff.c.is_negative() {
            CmpOrd::Lt
        } else if diff.c.is_zero() {
            CmpOrd::Eq
        } else {
            CmpOrd::Gt
        });
    }
    let (tag, _) = stream.pop_tag()?;
    match tag {
        "eq" => {
            entail(facts, &r_sub(a, b), stream)?;
            entail(facts, &r_sub(b, a), stream)?;
            Ok(CmpOrd::Eq)
        }
        "lt" => {
            entail(facts, &r_sub(&r_sub(b, a), &r_const_i64(1)), stream)?;
            Ok(CmpOrd::Lt)
        }
        "gt" => {
            entail(facts, &r_sub(&r_sub(a, b), &r_const_i64(1)), stream)?;
            Ok(CmpOrd::Gt)
        }
        _ => Err(format!("expected `lt`/`eq`/`gt`, got `{tag}`")),
    }
}

pub fn read_mut_byte(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    mv: &SpecVal,
    idx: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    match mv {
        SpecVal::InRun(w) => read_in_run_byte(ctx, st, *w, idx, stream),
        SpecVal::MutCall(n, _, _) => read_base_mut_byte(st, mv, *n, idx, stream),
        SpecVal::Put(base, p, v, _) => {
            if st.facts.plain(&r_sub(p, idx)) && st.facts.plain(&r_sub(idx, p)) {
                return Ok(v.clone());
            }
            if st.facts.plain(&r_sub(p, &r_add(idx, &r_const_i64(1))))
                || st.facts.plain(&r_sub(idx, &r_add(p, &r_const_i64(1))))
            {
                return read_mut_byte(ctx, st, base, idx, stream);
            }
            match compare_rows(&st.facts, idx, p, stream)? {
                CmpOrd::Eq => {
                    st.facts.push(r_sub(idx, p));
                    st.facts.push(r_sub(p, idx));
                    Ok(v.clone())
                }
                CmpOrd::Lt => {
                    st.facts.push(r_sub(p, &r_add(idx, &r_const_i64(1))));
                    read_mut_byte(ctx, st, base, idx, stream)
                }
                CmpOrd::Gt => {
                    st.facts.push(r_sub(idx, &r_add(p, &r_const_i64(1))));
                    read_mut_byte(ctx, st, base, idx, stream)
                }
            }
        }
        _ => Err("a byte of what is no mutable run of bytes".to_string()),
    }
}

pub fn read_mut_bytes(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    mv: &SpecVal,
    off: &Row,
    size: usize,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    let mut acc = r_const_i64(0);
    let mut mul = Int::one();
    let mut cur_o = off.clone();
    for k in 0..size {
        let b = read_mut_byte(ctx, st, mv, &cur_o, stream)?;
        acc = r_add(&acc, &r_scale(&mul, &b));
        if k + 1 < size {
            cur_o = r_add(&cur_o, &r_const_i64(1));
            mul *= 256u32;
        }
    }
    Ok(acc)
}

fn apply_puts(
    facts: &FactList,
    n: usize,
    mut cur: SpecVal,
    ps: &[SpecVal],
    stream: &mut ProofStream<'_>,
) -> Result<SpecVal, String> {
    if ps.len() % 2 != 0 {
        return Err("a list with places replaced expects index-value pairs".to_string());
    }
    for pair in ps.chunks_exact(2) {
        let (SpecVal::Row(io), SpecVal::Row(vo)) = (&pair[0], &pair[1]) else {
            return Err("a list with places replaced expects index-value pairs".to_string());
        };
        entail(facts, io, stream)?;
        entail(facts, &r_sub(&r_const(Int::from(n) - Int::one()), io), stream)?;
        entail(facts, vo, stream)?;
        entail(facts, &r_sub(&r_const_u64(255), vo), stream)?;
        cur = SpecVal::Put(Box::new(cur), io.clone(), vo.clone(), false);
    }
    Ok(cur)
}

// ---------------------------------------------------------------------------
// Scalar/byte specification evaluator (`eval_sexpr`, `eval_cond`, `expand_eq`)
// ---------------------------------------------------------------------------

pub fn held_values(st: &SymState) -> Vec<(SpecVal, Row)> {
    let mut out = Vec::new();
    for (a, b) in &st.eqs {
        match (a, b) {
            (SpecVal::Call(_, _), SpecVal::Row(r)) => out.push((a.clone(), r.clone())),
            (SpecVal::Row(r), SpecVal::Call(_, _)) => out.push((b.clone(), r.clone())),
            _ => {}
        }
    }
    out
}

fn same_spec_val(
    ctx: &FnCtx<'_>,
    a1: &SpecVal,
    a2: &SpecVal,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if a1 == a2 {
        return Ok(());
    }
    match (a1, a2) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => entail_eq(&st.facts, r1, r2, stream),
        (SpecVal::Slice(b1, o1, l1), SpecVal::Slice(b2, o2, l2)) if b1 == b2 => {
            entail_eq(&st.facts, o1, o2, stream)?;
            entail_eq(&st.facts, l1, l2, stream)
        }
        (SpecVal::Slice(b1, o1, l1), SpecVal::Buf(b2)) if b1 == b2 && ctx.buf_len.contains_key(b1) => {
            entail_eq(&st.facts, o1, &r_const_i64(0), stream)?;
            entail_eq(&st.facts, l1, &ctx.buf_len[b1], stream)
        }
        (SpecVal::Buf(b1), SpecVal::Slice(b2, o2, l2)) if b1 == b2 && ctx.buf_len.contains_key(b1) => {
            entail_eq(&st.facts, &r_const_i64(0), o2, stream)?;
            entail_eq(&st.facts, &ctx.buf_len[b1], l2, stream)
        }
        _ if mut_arg_plain_eq(&st.facts, a1, a2) => Ok(()),
        _ => Err(format!("mismatched non-scalar call arg `{a1:?}` vs `{a2:?}`")),
    }
}

/// Fast necessary check matching `Core.lean:argsCouldMatch`:
/// rejects call pairs whose literal-constant or buffer arguments visibly disagree.
fn args_could_match(a: &[SpecVal], b: &[SpecVal]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b.iter()).all(|pair| match pair {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => {
            if r1.v.is_empty() && r2.v.is_empty() {
                r1.c == r2.c
            } else {
                true
            }
        }
        // Note: booleans are represented as `SpecVal::Row(0/1)`, covered above.
        (SpecVal::Buf(b1), SpecVal::Buf(b2)) => b1 == b2,
        _ => true,
    })
}

fn pair_key(a: &[SpecVal], b: &[SpecVal]) -> (bool, usize) {
    (
        args_could_match(a, b),
        a.iter().zip(b.iter()).filter(|(x, y)| x == y).count(),
    )
}

fn best_same_pair<'a>(r1: &'a [SpecVal], r2: &'a [SpecVal]) -> Option<(&'a [SpecVal], &'a [SpecVal])> {
    let mut best: Option<(&'a [SpecVal], &'a [SpecVal], (bool, usize))> = None;
    for a in r1 {
        let SpecVal::Call(fa, aa) = a else { continue };
        for b in r2 {
            let SpecVal::Call(fb, bb) = b else { continue };
            if fa == fb && aa.len() == bb.len() {
                let sc = pair_key(aa, bb);
                if best.map_or(true, |(_, _, bs)| sc > bs) {
                    best = Some((aa.as_slice(), bb.as_slice(), sc));
                }
            }
        }
    }
    best.map(|(aa, bb, _)| (aa, bb))
}

pub fn same_call(
    ctx: &FnCtx<'_>,
    c1: &SpecVal,
    c2: &SpecVal,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let eq_c1 = reach_calls(&st.eqs, c1);
    if c1 == c2 || eq_c1.contains(c2) {
        return Ok(());
    }
    let eq_c2 = reach_calls(&st.eqs, c2);
    let Some((aa, bb)) = best_same_pair(&eq_c1, &eq_c2) else {
        return Err(format!("mismatched call `{c1:?}` vs `{c2:?}`"));
    };
    for (a1, a2) in aa.iter().zip(bb.iter()) {
        same_spec_val(ctx, a1, a2, st, stream)?;
    }
    Ok(())
}

pub(crate) fn merge_hi(a: Option<Int>, b: Option<Int>) -> Option<Int> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x <= y { x } else { y }),
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

pub(crate) fn known_defined_nat(st: &SymState, c: &SpecVal) -> Option<Option<Int>> {
    let mut found: Option<Option<Int>> = None;
    for (c0, hi) in &st.defined_nat {
        if c0 == c {
            found = Some(match found {
                Some(prev) => merge_hi(prev, hi.clone()),
                None => hi.clone(),
            });
        }
    }
    found
}

fn open_hold_ok(st: &SymState, c: &SpecVal, args: &[SpecVal]) -> bool {
    let defined = known_defined_nat(st, c).is_some()
        || held_values(st).into_iter().any(|(c0, _)| c0 == *c);
    if !defined {
        return false;
    }
    args.iter().all(|a| match a {
        SpecVal::Row(r) => {
            r_var_idx(r).is_some_and(|vi| st.word32_vars.contains(&vi)) || st.facts.plain(r)
        }
        _ => true,
    })
}

pub(crate) fn hold_call_row(st: &mut SymState, call_val: SpecVal, hi: Option<Int>) -> Row {
    if let Some((_, rv)) = held_values(st).into_iter().find(|(c0, _)| *c0 == call_val) {
        if let Some(ref b) = hi {
            if b.is_positive() {
                st.facts.push(rv.clone());
                st.facts.push(r_sub(&r_const(b - Int::one()), &rv));
            }
        }
        return rv;
    }
    let vi = st.nvars;
    st.nvars += 1;
    let vr = r_var(vi);
    st.facts.push(vr.clone());
    if let Some(ref b) = hi {
        if b.is_positive() {
            st.facts.push(r_sub(&r_const(b - Int::one()), &vr));
        }
    }
    st.eqs.insert(0, (call_val, SpecVal::Row(vr.clone())));
    vr
}

fn as_num_with(
    ctx: &FnCtx<'_>,
    v: SpecVal,
    hi: Option<Int>,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: Option<&mut ProofStream<'_>>,
    fuel: usize,
    hold_ok: bool,
) -> Result<Row, String> {
    as_num_with_auto(ctx, v, hi, env, st, stream, fuel, hold_ok, true)
}

fn as_num_with_auto(
    ctx: &FnCtx<'_>,
    v: SpecVal,
    hi: Option<Int>,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    mut stream: Option<&mut ProofStream<'_>>,
    fuel: usize,
    hold_ok: bool,
    auto_known: bool,
) -> Result<Row, String> {
    match v {
        SpecVal::Row(r) => Ok(r),
        SpecVal::Call(_, _) => {
            if auto_known {
                for (c0, r0) in held_values(st) {
                    if c0 == v {
                        return Ok(r0);
                    }
                }
            }
            if fuel == 0 {
                return Err("definitions opened one inside another, too many deep".to_string());
            }
            let Some(ref mut strm) = stream else {
                return Err(format!("expected scalar number, got `{v:?}`"));
            };
            let (tag, idx) = strm.pop_tag()?;
            let tag = tag.to_string();
            if tag == "held" {
                let hv = held_values(st);
                let Some((c0, r0)) = hv.get(idx) else {
                    return Err(format!("`t held {idx}` out of range for {} held value(s)", hv.len()));
                };
                same_call(ctx, &v, c0, st, strm)?;
                return Ok(r0.clone());
            }
            if tag == "hold" {
                let kd = known_defined_nat(st, &v);
                if !(hold_ok || hi.is_some() || kd.is_some()) {
                    return Err("cannot hold a use of a definition here".to_string());
                }
                let eff_hi = match kd {
                    Some(hi2) => merge_hi(hi, hi2),
                    None => hi,
                };
                return Ok(hold_call_row(st, v, eff_hi));
            }
            if tag == "open" || tag == "open_eq" {
                let target_call = if tag == "open" {
                    v.clone()
                } else {
                    let rc = reach_calls(&st.eqs, &v);
                    rc.get(idx).cloned().ok_or_else(|| {
                        format!("`t open_eq {idx}` out of range for {} equal call(s)", rc.len())
                    })?
                };
                let SpecVal::Call(ref t_fn, ref t_args) = target_call else {
                    return Err(format!("`t open_eq {idx}` target is not a call"));
                };
                let def = ctx.defs.get(t_fn).ok_or_else(|| format!("unknown def `{t_fn}`"))?;
                if def.params.len() != t_args.len() {
                    return Err(format!("wrong arity for def `{t_fn}`"));
                }
                let sub_env: HashMap<String, SpecVal> =
                    def.params.iter().cloned().zip(t_args.iter().cloned()).collect();
                let open_hok = open_hold_ok(st, &target_call, t_args);
                let (val, hi2) = eval_sexpr_mode(ctx, &def.body, &sub_env, st, Some(strm), open_hok)?;
                return match val {
                    SpecVal::Row(r) => {
                        let hv = held_values(st);
                        for c0 in reach_calls(&st.eqs, &target_call) {
                            if let Some((_, r0)) = hv.iter().find(|(k, _)| *k == c0) {
                                st.facts.push(r_sub(r0, &r));
                                st.facts.push(r_sub(&r, r0));
                            }
                        }
                        st.eqs.insert(0, (target_call, SpecVal::Row(r.clone())));
                        Ok(r)
                    }
                    SpecVal::Call(_, _) => {
                        let eff_dn = match known_defined_nat(st, &target_call) {
                            Some(hi0) => Some(merge_hi(hi0, hi2.clone())),
                            None => if hi2.is_some() { Some(hi2.clone()) } else { None },
                        };
                        if let Some(hi_dn) = eff_dn {
                            st.defined_nat.insert(0, (val.clone(), hi_dn));
                        }
                        st.eqs.insert(0, (target_call, val.clone()));
                        as_num_with(ctx, val, merge_hi(hi, hi2), env, st, Some(strm), fuel - 1, hold_ok)
                    }
                    other => Err(format!(
                        "a use of a definition opened where a number is needed, and its value is still no number ({other:?})"
                    )),
                };
            }
            if tag == "open_held" {
                let hv = held_values(st);
                let (target_call, _) = hv.get(idx).cloned().ok_or_else(|| {
                    format!("`t open_held {idx}` out of range for {} held value(s)", hv.len())
                })?;
                let SpecVal::Call(ref t_fn, ref t_args) = target_call else {
                    return Err(format!("`t open_held {idx}` target is not a call"));
                };
                let def = ctx.defs.get(t_fn).ok_or_else(|| format!("unknown def `{t_fn}`"))?;
                if def.params.len() != t_args.len() {
                    return Err(format!("wrong arity for def `{t_fn}`"));
                }
                let sub_env: HashMap<String, SpecVal> =
                    def.params.iter().cloned().zip(t_args.iter().cloned()).collect();
                let open_hok = open_hold_ok(st, &target_call, t_args);
                let (val, hi2) = eval_sexpr_mode(ctx, &def.body, &sub_env, st, Some(strm), open_hok)?;
                match val {
                    SpecVal::Row(r) => {
                        let hv2 = held_values(st);
                        for c0 in reach_calls(&st.eqs, &target_call) {
                            if let Some((_, r0)) = hv2.iter().find(|(k, _)| *k == c0) {
                                st.facts.push(r_sub(r0, &r));
                                st.facts.push(r_sub(&r, r0));
                            }
                        }
                        st.eqs.insert(0, (target_call, SpecVal::Row(r)));
                    }
                    SpecVal::Call(_, _) => {
                        let eff_dn = match known_defined_nat(st, &target_call) {
                            Some(hi0) => Some(merge_hi(hi0, hi2.clone())),
                            None => if hi2.is_some() { Some(hi2.clone()) } else { None },
                        };
                        if let Some(hi_dn) = eff_dn {
                            st.defined_nat.insert(0, (val.clone(), hi_dn));
                        }
                        st.eqs.insert(0, (target_call, val));
                    }
                    other => {
                        return Err(format!(
                            "a use of a definition opened where a number is needed, and its value is still no number ({other:?})"
                        ));
                    }
                }
                return as_num_with_auto(ctx, v, hi, env, st, Some(strm), fuel - 1, hold_ok, false);
            }
            Err(format!("expected `held`, `hold`, `open`, `open_eq`, or `open_held` for `{v:?}`, got `{tag}`"))
        }
        other => Err(format!("expected scalar number, got `{other:?}`")),
    }
}

pub fn eval_sexpr(
    ctx: &FnCtx<'_>,
    e: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: Option<&mut ProofStream<'_>>,
) -> Result<SpecVal, String> {
    eval_sexpr_mode(ctx, e, env, st, stream, false).map(|(v, _)| v)
}

pub fn eval_sexpr_assume(
    ctx: &FnCtx<'_>,
    e: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: Option<&mut ProofStream<'_>>,
) -> Result<SpecVal, String> {
    eval_sexpr_mode(ctx, e, env, st, stream, true).map(|(v, _)| v)
}

pub fn eval_sexpr_num(
    ctx: &FnCtx<'_>,
    e: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    mut stream: Option<&mut ProofStream<'_>>,
) -> Result<Row, String> {
    let (v, is_byte) = eval_sexpr_mode(ctx, e, env, st, stream.as_deref_mut(), false)?;
    as_num_with(ctx, v, is_byte, env, st, stream, 64, false)
}

// Check every lane of the little-endian sum, including the two distinct formals.
fn le_reader(params: &[String], mut e: &SExpr, width: usize) -> bool {
    fn bin<'a>(e: &'a SExpr, op: &str) -> Option<(&'a SExpr, &'a SExpr)> {
        let [tag, name, l, r] = e.as_list()? else { return None };
        (tag.as_atom()? == "bin" && name.as_atom()? == op).then_some((l, r))
    }
    fn num(e: &SExpr) -> Option<u64> {
        let [tag, val] = e.as_list()? else { return None };
        if tag.as_atom()? != "num" { return None; }
        parse_int(val.as_atom()?).ok()?.to_u64()
    }
    fn name(e: &SExpr) -> Option<&str> {
        let [tag, val] = e.as_list()? else { return None };
        if tag.as_atom()? != "name" { return None; }
        val.as_atom()
    }
    let [b, o] = params else { return false };
    if b == o || !matches!(width, 2 | 4 | 8) { return false; }
    for k in (0..width).rev() {
        let index = if k == 0 { e } else {
            let Some((prev, term)) = bin(e, "+") else { return false };
            let Some((c, read)) = bin(term, "*") else { return false };
            if num(c) != Some(1 << (8 * k)) { return false; }
            e = prev;
            read
        };
        let Some([tag, buf, off]) = index.as_list() else { return false };
        if tag.as_atom() != Some("index") || name(buf) != Some(b) { return false; }
        if k == 0 { return name(off) == Some(o); }
        let Some((base, j)) = bin(off, "+") else { return false };
        if name(base) != Some(o) || num(j) != Some(k as u64) { return false; }
    }
    false
}

/// Core.sevalWith evaluates each `.cons` head before its tail, then calls
fn find_any_mut_call_in(
    facts: &FactList,
    f: &str,
    args: &[SpecVal],
    act: &SpecVal,
) -> Option<SpecVal> {
    match act {
        SpecVal::MutCall(_, f2, vs2) => {
            if f2 == f && mut_args_plain_eq(facts, vs2, args) {
                Some(act.clone())
            } else {
                for v in vs2 {
                    if let Some(found) = find_any_mut_call_in(facts, f, args, v) {
                        return Some(found);
                    }
                }
                None
            }
        }
        SpecVal::Put(base, _, _, _) => find_any_mut_call_in(facts, f, args, base),
        _ => None,
    }
}

fn find_witnessed_mut_call(st: &SymState, f: &str, args: &[SpecVal]) -> Option<SpecVal> {
    for (mv, _) in st.muts.values() {
        if let Some(found) = find_any_mut_call_in(&st.facts, f, args, mv) {
            return Some(found);
        }
    }
    for (a, b) in &st.eqs {
        for sv in [a, b] {
            if let SpecVal::Call(_, cargs) = sv {
                for arg in cargs {
                    if let Some(found) = find_any_mut_call_in(&st.facts, f, args, arg) {
                        return Some(found);
                    }
                }
            }
        }
    }
    for (sv, _) in &st.defined_nat {
        if let SpecVal::Call(_, cargs) = sv {
            for arg in cargs {
                if let Some(found) = find_any_mut_call_in(&st.facts, f, args, arg) {
                    return Some(found);
                }
            }
        }
    }
    for (mv, _, _) in &st.mut_bytes {
        if let Some(found) = find_any_mut_call_in(&st.facts, f, args, mv) {
            return Some(found);
        }
    }
    None
}

/// argumentV on the way back. Opening a call can consume proof records and
/// establish a value for an earlier item. Keep the result in source order.
fn eval_arguments(
    ctx: &FnCtx<'_>,
    items: &[SExpr],
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    mut stream: Option<&mut ProofStream<'_>>,
) -> Result<Vec<SpecVal>, String> {
    let mut raw = Vec::with_capacity(items.len());
    for e in items {
        raw.push(eval_sexpr_mode(ctx, e, env, st, stream.as_deref_mut(), false)?);
    }
    let mut args = Vec::with_capacity(raw.len());
    for (v, hi) in raw.into_iter().rev() {
        args.push(match v {
            SpecVal::Call(ref cf, ref cargs) => {
                if let Some(found) = find_witnessed_mut_call(st, cf, cargs) {
                    found
                } else {
                    SpecVal::Row(as_num_with(
                        ctx, v, hi, env, st, stream.as_deref_mut(), 64, false,
                    )?)
                }
            }
            other => other,
        });
    }
    args.reverse();
    Ok(args)
}

fn eval_sexpr_mode(
    ctx: &FnCtx<'_>,
    e: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    mut stream: Option<&mut ProofStream<'_>>,
    hold_ok: bool,
) -> Result<(SpecVal, Option<Int>), String> {
    let items = e.as_list().ok_or_else(|| format!("unsupported spec expr {e:?}"))?;
    let op = items
        .first()
        .and_then(|x| x.as_atom())
        .ok_or_else(|| format!("unsupported spec expr {e:?}"))?;

    match op {
        "num" => {
            if items.len() != 2 {
                return Err("malformed num".to_string());
            }
            let s = items[1].as_atom().ok_or("malformed num")?;
            let n = parse_int(s)?;
            if n.is_negative() {
                return Err(format!("negative specification number `{s}`"));
            }
            Ok((SpecVal::Row(r_const(n)), None))
        }
        "name" => {
            if items.len() != 2 {
                return Err("malformed name".to_string());
            }
            let nm = items[1].as_atom().ok_or("malformed name")?;
            let v = env
                .get(nm)
                .cloned()
                .ok_or_else(|| format!("unknown spec name `{nm}`"))?;
            Ok((v, None))
        }
        "bin" => {
            if items.len() != 4 {
                return Err(format!("malformed bin expr {e:?}"));
            }
            let bop = items[1].as_atom().ok_or("malformed bin op")?;
            let (raw_l, l_byte) =
                eval_sexpr_mode(ctx, &items[2], env, st, stream.as_deref_mut(), hold_ok)?;
            let (raw_r, r_byte) =
                eval_sexpr_mode(ctx, &items[3], env, st, stream.as_deref_mut(), hold_ok)?;
            let lv = as_num_with(ctx, raw_l, l_byte, env, st, stream.as_deref_mut(), 64, hold_ok)?;
            let rv = as_num_with(ctx, raw_r, r_byte, env, st, stream.as_deref_mut(), 64, hold_ok)?;
            let out = match bop {
                "+" => SpecVal::Row(r_add(&lv, &rv)),
                "-" => {
                    let res = r_sub(&lv, &rv);
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &res, strm)?;
                    }
                    SpecVal::Row(res)
                }
                "*" => {
                    if lv.v.is_empty() {
                        SpecVal::Row(r_scale(&lv.c, &rv))
                    } else if rv.v.is_empty() {
                        SpecVal::Row(r_scale(&rv.c, &lv))
                    } else {
                        return Err(format!("nonlinear multiply in spec: {e:?}"));
                    }
                }
                "%" | "/" => {
                    if !rv.v.is_empty() || !rv.c.is_positive() {
                        return Err(format!("unsupported divisor in `{bop}`: {rv:?}"));
                    }
                    if lv.v.is_empty() && !lv.c.is_negative() {
                        let val = if bop == "%" {
                            rem_floor_pos(&lv.c, &rv.c)
                        } else {
                            div_floor_pos(&lv.c, &rv.c)
                        };
                        return Ok((SpecVal::Row(r_const(val)), None));
                    }
                    if !lv.v.is_empty() {
                        if let Some((q, rem)) = sym_split(&st.facts, &lv, &rv.c, &st.word32_vars) {
                            return Ok((SpecVal::Row(if bop == "%" { rem } else { q }), None));
                        }
                    }
                    let nn = (lv.v.is_empty() && !lv.c.is_negative()) || st.facts.contains_exact(&lv);
                    let (q, rem) = quot_rem(&lv, &rv.c, st, nn);
                    SpecVal::Row(if bop == "%" { rem } else { q })
                }
                "^" | "&" | "|" | "*%" => {
                    let m64 = r_const_u64(M64_U64);
                    let lv_hi = r_sub(&m64, &lv);
                    let rv_hi = r_sub(&m64, &rv);
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &lv, strm)?;
                        entail(&st.facts, &lv_hi, strm)?;
                        entail(&st.facts, &rv, strm)?;
                        entail(&st.facts, &rv_hi, strm)?;
                    } else if !st.facts.plain(&lv)
                        || !st.facts.plain(&lv_hi)
                        || !st.facts.plain(&rv)
                        || !st.facts.plain(&rv_hi)
                    {
                        return Err(format!("operands of `{bop}` must lie in [0, 2^64)"));
                    }
                    let res = match bop {
                        "^" => sym_xor_known(st, &lv, &rv),
                        "*%" => sym_mul64_known(st, &lv, &rv),
                        "&" => sym_and_scalar(None, st, &lv, &rv, stream)?,
                        "|" => sym_or_scalar(st, &lv, &rv),
                        _ => unreachable!(),
                    };
                    SpecVal::Row(res)
                }
                _ => return Err(format!("unsupported binary spec op `{bop}`")),
            };
            Ok((out, None))
        }
        "call" => {
            if items.len() < 2 {
                return Err(format!("malformed call expr {e:?}"));
            }
            let fn_nm = items[1].as_atom().ok_or("malformed call name")?;
            let args = eval_arguments(ctx, &items[2..], env, st, stream.as_deref_mut())?;
            if fn_nm == "len" {
                if args.len() == 1 {
                    match &args[0] {
                        SpecVal::Buf(b) => {
                            if let Some(bl) = ctx.buf_len.get(b) {
                                return Ok((SpecVal::Row(bl.clone()), None));
                            }
                        }
                        SpecVal::Slice(b, _, slen) if ctx.buf_len.contains_key(b) => {
                            if let Some(ref mut strm) = stream {
                                entail(&st.facts, slen, strm)?;
                            }
                            return Ok((SpecVal::Row(slen.clone()), None));
                        }
                        SpecVal::Seq(len, _, _, eb) => {
                            return Ok((SpecVal::Row(r_const_u64((*len * *eb) as u64)), None));
                        }
                        SpecVal::InRun(_) | SpecVal::Put(_, _, _, _) | SpecVal::MutCall(_, _, _) => {
                            if let Some(n) = ctx.mut_val_len(&args[0]) {
                                return Ok((SpecVal::Row(r_const_u64(n as u64)), None));
                            }
                        }
                        _ => {}
                    }
                }
                return Err(format!("cannot take `len` of {:?}", items.get(2)));
            }
            if is_wown(fn_nm) {
                return Err(format!("`{fn_nm}` is not a scalar definition"));
            }
            let def = ctx.defs.get(fn_nm).ok_or_else(|| format!("no definition {fn_nm}"))?;
            if def.params.len() != args.len() {
                return Err(format!("{fn_nm} takes another number of things"));
            }
            if args.is_empty() {
                if let Some(bl) = def.body.as_list() {
                    if bl.len() == 2 && bl[0].as_atom() == Some("num") {
                        if let Some(ns) = bl[1].as_atom() {
                            let kval = parse_int(ns)?;
                            if !kval.is_negative() {
                                return Ok((SpecVal::Row(r_const(kval)), None));
                            }
                        }
                    }
                }
            }
            if let [SpecVal::Seq(len, g, seq_args, eb), SpecVal::Row(off)] = args.as_slice() {
                if le_reader(&def.params, &def.body, *eb) {
                    let (q, rem) = row_split_mod(off, *eb as i64);
                    if rem.v.is_empty() && rem.c.is_zero() {
                        let strm = stream.ok_or("sequence read needs a proof stream")?;
                        entail(&st.facts, &q, strm)?;
                        entail(&st.facts, &r_sub(&r_const(Int::from(*len) - 1), &q), strm)?;
                        let actual = seq_args.iter()
                            .map(|a| a.clone().unwrap_or_else(|| SpecVal::Row(q.clone())))
                            .collect();
                        return Ok((SpecVal::Call(g.clone(), actual), Some(pow2((8 * *eb) as u32))));
                    }
                }
            }
            Ok((SpecVal::Call(fn_nm.to_string(), args), None))
        }
        "index" => {
            if items.len() != 3 {
                return Err(format!("malformed index expr {e:?}"));
            }
            let (bv, _) = eval_sexpr_mode(ctx, &items[1], env, st, stream.as_deref_mut(), false)?;
            let (idx_raw, idx_byte) =
                eval_sexpr_mode(ctx, &items[2], env, st, stream.as_deref_mut(), hold_ok)?;
            let idx = as_num_with(ctx, idx_raw, idx_byte, env, st, stream.as_deref_mut(), 64, hold_ok)?;
            if let SpecVal::Seq(len, f_nm, sargs, eb) = &bv {
                let total = *len * *eb;
                if let Some(ref mut strm) = stream {
                    entail(&st.facts, &idx, strm)?;
                    entail(&st.facts, &r_sub(&r_const_i64(total as i64 - 1), &idx), strm)?;
                }
                if *eb == 1 {
                    let args: Vec<SpecVal> = sargs
                        .iter()
                        .map(|a| a.clone().unwrap_or_else(|| SpecVal::Row(idx.clone())))
                        .collect();
                    return Ok((SpecVal::Call(f_nm.clone(), args), Some(Int::from(256u32))));
                } else if matches!(*eb, 2 | 4 | 8) {
                    let (q_row, rem_row) = row_split_mod(&idx, *eb as i64);
                    let lane_opt = if rem_row.v.is_empty() {
                        rem_row.c.to_i64()
                    } else {
                        None
                    };
                    let Some(lane) = lane_opt.filter(|&l| 0 <= l && l < (*eb as i64)) else {
                        return Err("a byte of a strided local buffer requires a constant byte lane".to_string());
                    };
                    let args: Vec<SpecVal> = sargs
                        .iter()
                        .map(|a| a.clone().unwrap_or_else(|| SpecVal::Row(q_row.clone())))
                        .collect();
                    let bound = pow2((8 * *eb) as u32);
                    let v_row = as_num_with(
                        ctx,
                        SpecVal::Call(f_nm.clone(), args),
                        Some(bound),
                        env,
                        st,
                        stream.as_deref_mut(),
                        64,
                        true,
                    )?;
                    let m256 = Int::from(256u32);
                    let mut cur = v_row;
                    let mut byte_r = r_const_i64(0);
                    for _ in 0..=(lane as usize) {
                        let (q, r) = quot_rem(&cur, &m256, st, true);
                        cur = q;
                        byte_r = r;
                    }
                    return Ok((SpecVal::Row(byte_r), None));
                }
                return Err("a byte of what is no run of bytes".to_string());
            }
            if let SpecVal::Slice(buf, off, slen) = &bv {
                if let Some(bl) = ctx.buf_len.get(buf) {
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, off, strm)?;
                        entail(&st.facts, &idx, strm)?;
                        entail(&st.facts, &r_sub(&r_sub(slen, &r_const_i64(1)), &idx), strm)?;
                    }
                    let total = r_add(off, &idx);
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &total, strm)?;
                        entail(&st.facts, &r_sub(&r_sub(bl, &r_const_i64(1)), &total), strm)?;
                    }
                    return Ok((SpecVal::Row(get_byte(buf, &total, st, stream)?), None));
                }
            }
            if let SpecVal::InRun(w) = &bv {
                let strm = stream.ok_or("reading a mutable byte run needs a proof stream")?;
                let v = read_in_run_byte(ctx, st, *w, &idx, strm)?;
                return Ok((SpecVal::Row(v), None));
            }
            if let SpecVal::MutCall(n, _, _) = &bv {
                let strm = stream.ok_or("reading a mutable byte run needs a proof stream")?;
                let v = read_base_mut_byte(st, &bv, *n, &idx, strm)?;
                return Ok((SpecVal::Row(v), None));
            }
            if let SpecVal::Put(base, _, _, _) = &bv {
                let Some(n) = ctx.mut_val_len(base) else {
                    return Err("a byte of what is no run of bytes".to_string());
                };
                let strm = stream.ok_or("reading a mutable byte run needs a proof stream")?;
                entail(&st.facts, &idx, strm)?;
                entail(&st.facts, &r_sub(&r_const(Int::from(n) - Int::one()), &idx), strm)?;
                let b = read_mut_byte(ctx, st, &bv, &idx, strm)?;
                return Ok((SpecVal::Row(b), None));
            }
            if let SpecVal::Call(f, args) = &bv {
                if let Some(v) = lookup_mut_call_byte(&st.facts, f, args, &idx, &st.mut_bytes) {
                    return Ok((SpecVal::Row(v), None));
                }
            }
            let SpecVal::Buf(buf) = &bv else {
                return Err(format!("index on non-buffer {:?}", items[1]));
            };
            if let Some(ref mut strm) = stream {
                entail(&st.facts, &idx, strm)?;
                let bl = ctx.buf_len.get(buf).ok_or_else(|| format!("unknown buf `{buf}`"))?;
                entail(&st.facts, &r_sub(&r_sub(bl, &idx), &r_const_i64(1)), strm)?;
            }
            Ok((SpecVal::Row(get_byte(buf, &idx, st, stream)?), None))
        }
        "slice" => {
            if items.len() != 4 {
                return Err(format!("malformed slice expr {e:?}"));
            }
            let (bv, _) = eval_sexpr_mode(ctx, &items[1], env, st, stream.as_deref_mut(), false)?;
            let (lo_raw, lo_byte) =
                eval_sexpr_mode(ctx, &items[2], env, st, stream.as_deref_mut(), false)?;
            let (hi_raw, hi_byte) =
                eval_sexpr_mode(ctx, &items[3], env, st, stream.as_deref_mut(), false)?;
            let lo = as_num_with(ctx, lo_raw, lo_byte, env, st, stream.as_deref_mut(), 64, false)?;
            let hi = as_num_with(ctx, hi_raw, hi_byte, env, st, stream.as_deref_mut(), 64, false)?;
            match bv {
                SpecVal::Buf(buf) if ctx.buf_len.contains_key(&buf) => {
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &lo, strm)?;
                        entail(&st.facts, &r_sub(&hi, &lo), strm)?;
                        entail(&st.facts, &r_sub(&ctx.buf_len[&buf], &hi), strm)?;
                    }
                    let slen = r_sub(&hi, &lo);
                    Ok((SpecVal::Slice(buf, lo, slen), None))
                }
                SpecVal::Slice(buf, off, slen) if ctx.buf_len.contains_key(&buf) => {
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &off, strm)?;
                        entail(&st.facts, &lo, strm)?;
                        entail(&st.facts, &r_sub(&hi, &lo), strm)?;
                        entail(&st.facts, &r_sub(&slen, &hi), strm)?;
                    }
                    Ok((SpecVal::Slice(buf, r_add(&off, &lo), r_sub(&hi, &lo)), None))
                }
                _ => Err(format!("slice on non-buffer {:?}", items[1])),
            }
        }
        "ifx" => {
            if items.len() != 4 {
                return Err(format!("malformed ifx expr {e:?}"));
            }
            let strm = stream.ok_or("ifx evaluation requires proof stream")?;
            match eval_cond_val_mode(ctx, &items[1], env, st, strm, hold_ok)? {
                CondVal::Bool(taken) => eval_sexpr_mode(
                    ctx,
                    if taken { &items[2] } else { &items[3] },
                    env,
                    st,
                    Some(strm),
                    hold_ok,
                ),
                CondVal::Bit(r) => {
                    let (raw_a, a_byte) = eval_sexpr_mode(ctx, &items[2], env, st, Some(strm), false)?;
                    let (raw_b, b_byte) = eval_sexpr_mode(ctx, &items[3], env, st, Some(strm), false)?;
                    let xa = as_num_with(ctx, raw_a, a_byte, env, st, Some(strm), 64, false)?;
                    let xb = as_num_with(ctx, raw_b, b_byte, env, st, Some(strm), 64, false)?;
                    let one = r_const_i64(1);
                    let is_const = |row: &Row, k: i64| row.v.is_empty() && row.c == Int::from(k);
                    let out = if xa.v.is_empty() && xb.v.is_empty() {
                        let diff = &xa.c - &xb.c;
                        SpecVal::Row(r_add(&r_const(xb.c), &r_scale(&diff, &r)))
                    } else if is_const(&xa, 0) && is_bit(st, &xb) {
                        SpecVal::Row(and_bit_known(st, &r_sub(&one, &r), &xb))
                    } else if is_const(&xb, 0) && is_bit(st, &xa) {
                        SpecVal::Row(and_bit_known(st, &r, &xa))
                    } else if is_const(&xa, 1) && is_bit(st, &xb) {
                        SpecVal::Row(or_bit_known(st, &r, &xb))
                    } else if is_const(&xb, 1) && is_bit(st, &xa) {
                        SpecVal::Row(or_bit_known(st, &r_sub(&one, &r), &xa))
                    } else {
                        let lt = is_below(&st.facts, &r, &one, strm)?;
                        SpecVal::Row(if lt { xb } else { xa })
                    };
                    Ok((out, None))
                }
            }
        }
        "let" => {
            if items.len() != 4 {
                return Err(format!("malformed let expr {e:?}"));
            }
            let nm = items[1].as_atom().ok_or("malformed let name")?;
            let (raw_v, hi) =
                eval_sexpr_mode(ctx, &items[2], env, st, stream.as_deref_mut(), false)?;
            let bound_v = match raw_v {
                SpecVal::Call(ref cf, ref cargs) => {
                    if let Some(found) = find_witnessed_mut_call(st, cf, cargs) {
                        found
                    } else {
                        SpecVal::Row(as_num_with(
                            ctx,
                            raw_v,
                            hi,
                            env,
                            st,
                            stream.as_deref_mut(),
                            64,
                            false,
                        )?)
                    }
                }
                other => other,
            };
            let mut inner = env.clone();
            inner.insert(nm.to_string(), bound_v);
            eval_sexpr_mode(ctx, &items[3], &inner, st, stream, hold_ok)
        }
        "with" => {
            if items.len() < 2 {
                return Err(format!("malformed with expr {e:?}"));
            }
            let (base, _) = eval_sexpr_mode(ctx, &items[1], env, st, stream.as_deref_mut(), false)?;
            let ps = eval_arguments(ctx, &items[2..], env, st, stream.as_deref_mut())?;
            let Some(n) = ctx.mut_val_len(&base) else {
                return Err("a list with places replaced: expected a mutable byte run".to_string());
            };
            let strm = stream.ok_or("`with` requires a proof stream")?;
            let mv = apply_puts(&st.facts, n, base, &ps, strm)?;
            Ok((mv, None))
        }
        _ => Err(format!("unsupported spec expr {e:?}")),
    }
}

pub enum CondVal {
    Bool(bool),
    Bit(Row),
}

fn bit_cmp(st: &SymState, cop: &str, lv: &Row, rv: &Row) -> Option<Row> {
    if cop != "==" && cop != "!=" {
        return None;
    }
    let check = |r: &Row, k: &Int| -> Option<Row> {
        if st.facts.const_of(r).is_none() && is_bit(st, r) {
            let one = Int::one();
            let zero = Int::zero();
            if (cop == "==" && *k == one) || (cop == "!=" && *k == zero) {
                Some(r.clone())
            } else if (cop == "==" && *k == zero) || (cop == "!=" && *k == one) {
                Some(r_sub(&r_const_i64(1), r))
            } else {
                None
            }
        } else {
            None
        }
    };
    if rv.v.is_empty() {
        check(lv, &rv.c)
    } else if lv.v.is_empty() {
        check(rv, &lv.c)
    } else {
        None
    }
}

fn is_below(
    facts: &FactList,
    a: &Row,
    b: &Row,
    stream: &mut ProofStream<'_>,
) -> Result<bool, String> {
    let diff = r_sub(a, b);
    if diff.v.is_empty() {
        return Ok(diff.c.is_negative());
    }
    let (tag, _) = stream.pop_tag()?;
    match tag {
        "lt" => {
            entail(facts, &r_sub(&r_sub(b, a), &r_const_i64(1)), stream)?;
            Ok(true)
        }
        "ge" => {
            entail(facts, &diff, stream)?;
            Ok(false)
        }
        _ => Err(format!("expected `lt`/`ge`, got `{tag}`")),
    }
}

fn eval_cond_val_mode(
    ctx: &FnCtx<'_>,
    cond: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    hold_ok: bool,
) -> Result<CondVal, String> {
    let items = cond.as_list().ok_or_else(|| format!("unsupported ifx condition {cond:?}"))?;
    let op = items.first().and_then(|x| x.as_atom()).ok_or("malformed condition")?;
    if op == "let" {
        if items.len() != 4 {
            return Err(format!("malformed let cond {cond:?}"));
        }
        let nm = items[1].as_atom().ok_or("malformed let name")?;
        let (raw_v, hi) = eval_sexpr_mode(ctx, &items[2], env, st, Some(stream), false)?;
        let bound_v = match raw_v {
            SpecVal::Call(_, _) => {
                SpecVal::Row(as_num_with(ctx, raw_v, hi, env, st, Some(stream), 64, false)?)
            }
            other => other,
        };
        let mut inner = env.clone();
        inner.insert(nm.to_string(), bound_v);
        return eval_cond_val_mode(ctx, &items[3], &inner, st, stream, hold_ok);
    }
    if op == "ifx" {
        if items.len() != 4 {
            return Err(format!("malformed ifx cond {cond:?}"));
        }
        return match eval_cond_val_mode(ctx, &items[1], env, st, stream, hold_ok)? {
            CondVal::Bool(c_taken) => eval_cond_val_mode(
                ctx,
                if c_taken { &items[2] } else { &items[3] },
                env,
                st,
                stream,
                hold_ok,
            ),
            CondVal::Bit(r) => {
                let ra = eval_cond_val_mode(ctx, &items[2], env, st, stream, false)?;
                let rb = eval_cond_val_mode(ctx, &items[3], env, st, stream, false)?;
                let one = r_const_i64(1);
                match (ra, rb) {
                    (CondVal::Bit(xa), CondVal::Bool(false)) => {
                        Ok(CondVal::Bit(and_bit_known(st, &r, &xa)))
                    }
                    (CondVal::Bool(true), CondVal::Bit(xb)) => {
                        Ok(CondVal::Bit(or_bit_known(st, &r, &xb)))
                    }
                    (CondVal::Bool(false), CondVal::Bit(xb)) => {
                        Ok(CondVal::Bit(and_bit_known(st, &r_sub(&one, &r), &xb)))
                    }
                    (CondVal::Bit(xa), CondVal::Bool(true)) => {
                        Ok(CondVal::Bit(or_bit_known(st, &r_sub(&one, &r), &xa)))
                    }
                    (CondVal::Bool(true), CondVal::Bool(false)) => Ok(CondVal::Bit(r)),
                    (CondVal::Bool(false), CondVal::Bool(true)) => Ok(CondVal::Bit(r_sub(&one, &r))),
                    (CondVal::Bool(true), CondVal::Bool(true)) => Ok(CondVal::Bool(true)),
                    (CondVal::Bool(false), CondVal::Bool(false)) => Ok(CondVal::Bool(false)),
                    (CondVal::Bit(xa), CondVal::Bit(xb)) => {
                        let lt = is_below(&st.facts, &r, &one, stream)?;
                        Ok(CondVal::Bit(if lt { xb } else { xa }))
                    }
                }
            }
        };
    }
    if op != "bin" || items.len() != 4 {
        return Err(format!("unsupported ifx condition {cond:?}"));
    }
    let cop = items[1].as_atom().ok_or("malformed cond op")?;
    let (raw_l, l_byte) = eval_sexpr_mode(ctx, &items[2], env, st, Some(stream), hold_ok)?;
    let (raw_r, r_byte) = eval_sexpr_mode(ctx, &items[3], env, st, Some(stream), hold_ok)?;
    let lv = as_num_with(ctx, raw_l, l_byte, env, st, Some(stream), 64, hold_ok)?;
    let rv = as_num_with(ctx, raw_r, r_byte, env, st, Some(stream), 64, hold_ok)?;
    let diff = r_sub(&lv, &rv);
    let rdiff = r_sub(&rv, &lv);
    if (cop == "==" || cop == "!=") && (st.neq.contains(&r_prim_neq(&diff)) || st.neq.contains(&r_prim_neq(&rdiff))) {
        return Ok(CondVal::Bool(cop == "!="));
    }
    if let Some(br) = bit_cmp(st, cop, &lv, &rv) {
        return Ok(CondVal::Bit(br));
    }
    if diff.v.is_empty() {
        let k = &diff.c;
        return match cop {
            "==" => Ok(CondVal::Bool(k.is_zero())),
            "!=" => Ok(CondVal::Bool(!k.is_zero())),
            "<" => Ok(CondVal::Bool(k.is_negative())),
            "<=" => Ok(CondVal::Bool(!k.is_positive())),
            ">" => Ok(CondVal::Bool(k.is_positive())),
            ">=" => Ok(CondVal::Bool(!k.is_negative())),
            _ => Err(format!("unsupported ifx op `{cop}`")),
        };
    }
    let (tag, _) = stream.pop_tag()?;
    let tag = tag.to_string();
    match cop {
        "<" | ">=" => match tag.as_str() {
            "lt" => {
                entail(&st.facts, &r_sub(&rdiff, &r_const_i64(1)), stream)?;
                Ok(CondVal::Bool(cop == "<"))
            }
            "ge" => {
                entail(&st.facts, &diff, stream)?;
                Ok(CondVal::Bool(cop == ">="))
            }
            _ => Err(format!("expected `lt`/`ge` for `{cop}`, got `{tag}`")),
        },
        ">" | "<=" => match tag.as_str() {
            "lt" => {
                entail(&st.facts, &r_sub(&diff, &r_const_i64(1)), stream)?;
                Ok(CondVal::Bool(cop == ">"))
            }
            "ge" => {
                entail(&st.facts, &rdiff, stream)?;
                Ok(CondVal::Bool(cop == "<="))
            }
            _ => Err(format!("expected `lt`/`ge` for `{cop}`, got `{tag}`")),
        },
        "==" | "!=" => match tag.as_str() {
            "eq" => {
                entail_eq(&st.facts, &lv, &rv, stream)?;
                Ok(CondVal::Bool(cop == "=="))
            }
            "lt" => {
                entail(&st.facts, &r_sub(&rdiff, &r_const_i64(1)), stream)?;
                Ok(CondVal::Bool(cop == "!="))
            }
            "gt" => {
                entail(&st.facts, &r_sub(&diff, &r_const_i64(1)), stream)?;
                Ok(CondVal::Bool(cop == "!="))
            }
            _ => Err(format!("expected `eq`/`lt`/`gt` for `{cop}`, got `{tag}`")),
        },
        _ => Err(format!("unsupported ifx op `{cop}`")),
    }
}

/// Exact fixed-point pass matching Lean `Core.lean`'s `reach s.spec (s.spec.length + 1) [c]`
/// so `t open_eq K` indexes the identical call in both verifiers.
fn reach_calls(eqs: &[(SpecVal, SpecVal)], c: &SpecVal) -> Vec<SpecVal> {
    let mut seen = vec![c.clone()];
    for _ in 0..=eqs.len() {
        let prev_len = seen.len();
        for (a, b) in eqs {
            if matches!(a, SpecVal::Call(_, _)) && matches!(b, SpecVal::Call(_, _)) {
                if seen.contains(a) {
                    if !seen.contains(b) {
                        seen.push(b.clone());
                    }
                } else if seen.contains(b) && !seen.contains(a) {
                    seen.push(a.clone());
                }
            }
        }
        if seen.len() == prev_len {
            break;
        }
    }
    seen
}

fn holds_spec(eqs: &[(SpecVal, SpecVal)], lhs: &SpecVal, rhs: &SpecVal) -> bool {
    match (lhs, rhs) {
        (SpecVal::Call(_, _), SpecVal::Call(_, _)) => reach_calls(eqs, lhs).contains(rhs),
        (SpecVal::Call(_, _), SpecVal::Row(_)) => {
            let cs = reach_calls(eqs, lhs);
            cs.iter()
                .any(|c| eqs.iter().any(|(a, b)| (a == c && b == rhs) || (a == rhs && b == c)))
        }
        (SpecVal::Row(_), SpecVal::Call(_, _)) => {
            let cs = reach_calls(eqs, rhs);
            cs.iter()
                .any(|c| eqs.iter().any(|(a, b)| (a == c && b == lhs) || (a == lhs && b == c)))
        }
        _ => lhs == rhs,
    }
}

fn push_call_if_absent(v: &SpecVal, out: &mut Vec<SpecVal>) {
    if matches!(v, SpecVal::Call(_, _)) && !out.contains(v) {
        out.push(v.clone());
    }
}

pub fn expand_eq(
    ctx: &FnCtx<'_>,
    lhs: &SpecVal,
    rhs: &SpecVal,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for _ in 0..64 {
        if holds_spec(&st.eqs, lhs, rhs) {
            return Ok(());
        }
        if let (SpecVal::Row(lr), SpecVal::Row(rr)) = (lhs, rhs) {
            entail_eq(&st.facts, lr, rr, stream)?;
            return Ok(());
        }
        let mut calls = Vec::new();
        for (a, b) in st.eqs.iter().rev() {
            push_call_if_absent(a, &mut calls);
            push_call_if_absent(b, &mut calls);
        }
        push_call_if_absent(lhs, &mut calls);
        push_call_if_absent(rhs, &mut calls);
        let (tag, idx) = stream.pop_tag()?;
        let tag = tag.to_string();
        if tag == "same" {
            let ci_idx = idx / 256;
            let cj_idx = idx % 256;
            if ci_idx >= calls.len() || cj_idx >= calls.len() {
                return Err(format!("`t same {idx}` out of range for {} call(s)", calls.len()));
            }
            same_call(ctx, &calls[ci_idx], &calls[cj_idx], st, stream)?;
            st.eqs.insert(0, (calls[ci_idx].clone(), calls[cj_idx].clone()));
            continue;
        }
        if tag == "carry" {
            let hv = held_values(st);
            let Some((c0, r0)) = hv.get(idx) else {
                return Err(format!("`t carry {idx}` out of range for {} held value(s)", hv.len()));
            };
            let (goal_call, goal_val) = match (lhs, rhs) {
                (SpecVal::Row(gv), SpecVal::Call(_, _)) => (rhs, gv),
                (SpecVal::Call(_, _), SpecVal::Row(gv)) => (lhs, gv),
                _ => return Err("`t carry` requires one call and one scalar value".to_string()),
            };
            same_call(ctx, goal_call, c0, st, stream)?;
            entail_eq(&st.facts, goal_val, r0, stream)?;
            return Ok(());
        }
        if tag != "open" {
            return Err(format!("expected `open` or `carry`, got `{tag}`"));
        }
        if calls.is_empty() {
            return Err("cannot prove spec equality: no call to open".to_string());
        }
        if idx >= calls.len() {
            return Err(format!("`t open {idx}` out of range for {} call(s)", calls.len()));
        }
        let c = calls[idx].clone();
        let SpecVal::Call(ref fn_nm, ref args) = c else { unreachable!() };
        let def = ctx.defs.get(fn_nm).ok_or_else(|| format!("unknown def `{fn_nm}`"))?;
        if def.params.len() != args.len() {
            return Err(format!("wrong arity for def `{fn_nm}`"));
        }
        let sub_env: HashMap<String, SpecVal> =
            def.params.iter().cloned().zip(args.iter().cloned()).collect();
        let open_hok = open_hold_ok(st, &c, args);
        let (val, hi2) = eval_sexpr_mode(ctx, &def.body, &sub_env, st, Some(stream), open_hok)?;
        if let SpecVal::Row(ref r) = val {
            let hv = held_values(st);
            for c0 in reach_calls(&st.eqs, &c) {
                if let Some((_, r0)) = hv.iter().find(|(k, _)| *k == c0) {
                    st.facts.push(r_sub(r0, r));
                    st.facts.push(r_sub(r, r0));
                }
            }
        } else if matches!(val, SpecVal::Call(_, _)) {
            let eff_dn = match known_defined_nat(st, &c) {
                Some(hi0) => Some(merge_hi(hi0, hi2.clone())),
                None => if hi2.is_some() { Some(hi2) } else { None },
            };
            if let Some(hi_dn) = eff_dn {
                st.defined_nat.insert(0, (val.clone(), hi_dn));
            }
        } else {
            return Err(format!("definition `{fn_nm}` does not yield a number"));
        }
        st.eqs.insert(0, (c, val));
    }
    Err("spec equality exceeded open limit".to_string())
}

enum Assertion {
    Rows(Vec<Row>),
    Equation(SpecVal, SpecVal),
}

// A place must mean the same thing on arrival and in its general state.
// Classify the values, not the syntax: e.g. len(s) produces a row.
fn assertion(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Assertion, String> {
    let Some([bin, op, a, b]) = fact.as_list() else { return Err("expected a comparison".into()) };
    if bin.as_atom() != Some("bin") {
        return Err(format!("unsupported fact {fact:?}"));
    }
    let op = op.as_atom().ok_or("malformed fact op")?;
    let x = eval_sexpr(ctx, a, env, st, Some(stream))?;
    let y = eval_sexpr(ctx, b, env, st, Some(stream))?;
    match (&x, &y) {
        (SpecVal::Row(l), SpecVal::Row(r)) => Ok(Assertion::Rows(match op {
            "<=" => vec![r_sub(r, l)],
            "<" => vec![r_sub(&r_sub(r, l), &r_const_i64(1))],
            ">=" => vec![r_sub(l, r)],
            ">" => vec![r_sub(&r_sub(l, r), &r_const_i64(1))],
            "==" => vec![r_sub(l, r), r_sub(r, l)],
            _ => return Err(format!("unsupported fact op `{op}`")),
        })),
        (SpecVal::Call(..), SpecVal::Call(..) | SpecVal::Row(_))
        | (SpecVal::Row(_), SpecVal::Call(..)) if op == "==" => Ok(Assertion::Equation(x, y)),
        _ => Err(format!("expected a numerical comparison or a call equality: {fact:?}")),
    }
}

pub const MAX_DISJ_BRANCHES: usize = 8;

fn check_fact_atom(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    match assertion(ctx, fact, env, st, stream)? {
        Assertion::Rows(rows) => rows.iter().try_for_each(|r| entail(&st.facts, r, stream)),
        Assertion::Equation(x, y) => expand_eq(ctx, &x, &y, st, stream),
    }
}

fn check_fact_core(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    fuel: usize,
) -> Result<(), String> {
    if let Some([bin, op, a, b]) = fact.as_list() {
        if bin.as_atom() == Some("bin") {
            match op.as_atom() {
                Some("&&") => {
                    check_fact_core(ctx, a, env, st, stream, fuel)?;
                    return check_fact_core(ctx, b, env, st, stream, fuel);
                }
                Some("||") => {
                    let Some(tok) = stream.peek() else {
                        return Err("need disj\n".to_string());
                    };
                    stream.pos += 1;
                    return match tok {
                        ProofItem::Tag(nm, 0) if nm == "left" => {
                            check_fact_core(ctx, a, env, st, stream, fuel)
                        }
                        ProofItem::Tag(nm, 0) if nm == "right" => {
                            check_fact_core(ctx, b, env, st, stream, fuel)
                        }
                        ProofItem::Tag(nm, _) if nm == "split" => {
                            if fuel == 0 {
                                return Err("disjunctive split depth limit exceeded".to_string());
                            }
                            let row = match stream.pop()? {
                                ProofItem::Know(r) => r.clone(),
                                _ => return Err("split expects a row (`k ...`)".to_string()),
                            };
                            if row.max_var() > st.nvars {
                                return Err("split row references an unknown variable".to_string());
                            }
                            let mut st_pos = st.clone();
                            st_pos.facts.push(row.clone());
                            check_fact_core(ctx, fact, env, &mut st_pos, stream, fuel - 1)?;
                            let mut st_neg = st.clone();
                            st_neg.facts.push(r_sub(&r_const_i64(-1), &row));
                            check_fact_core(ctx, fact, env, &mut st_neg, stream, fuel - 1)?;
                            Ok(())
                        }
                        _ => Err(
                            "expected `left`, `right`, or `split` for a disjunctive assertion"
                                .to_string(),
                        ),
                    };
                }
                _ => {}
            }
        }
    }
    check_fact_atom(ctx, fact, env, st, stream)
}

pub fn check_fact(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    check_fact_core(ctx, fact, env, st, stream, 4)
}

pub fn assume_fact(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    match assertion(ctx, fact, env, st, stream)? {
        Assertion::Rows(rows) => st.facts.extend_rows(rows),
        Assertion::Equation(x, y) => st.eqs.insert(0, (x, y)),
    }
    Ok(())
}

pub fn prune_branch(
    st: SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<SymState>, String> {
    if st.facts.plain(&r_const_i64(-1)) {
        return Ok(Vec::new());
    }
    if matches!(stream.peek(), Some(ProofItem::Tag(nm, 0)) if nm == "dead") {
        stream.pos += 1;
        entail(&st.facts, &r_const_i64(-1), stream)?;
        return Ok(Vec::new());
    }
    Ok(vec![st])
}

pub fn assume_fact_list(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    mut st: SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<SymState>, String> {
    if let Some([bin, op, a, b]) = fact.as_list() {
        if bin.as_atom() == Some("bin") {
            match op.as_atom() {
                Some("&&") => {
                    let ga = assume_fact_list(ctx, a, env, st, stream)?;
                    let mut out = Vec::new();
                    for g in ga {
                        let gb = assume_fact_list(ctx, b, env, g, stream)?;
                        if out.len() + gb.len() > MAX_DISJ_BRANCHES {
                            return Err(format!(
                                "disjunctive assertions exceeded branch cap ({MAX_DISJ_BRANCHES})"
                            ));
                        }
                        out.extend(gb);
                    }
                    return Ok(out);
                }
                Some("||") => {
                    let mut ga = assume_fact_list(ctx, a, env, st.clone(), stream)?;
                    let gb = assume_fact_list(ctx, b, env, st, stream)?;
                    if ga.len() + gb.len() > MAX_DISJ_BRANCHES {
                        return Err(format!(
                            "disjunctive assertions exceeded branch cap ({MAX_DISJ_BRANCHES})"
                        ));
                    }
                    ga.extend(gb);
                    return Ok(ga);
                }
                _ => {}
            }
        }
    }
    assume_fact(ctx, fact, env, &mut st, stream)?;
    prune_branch(st, stream)
}

pub fn assume_facts_many(
    ctx: &FnCtx<'_>,
    facts: &[SExpr],
    env: &HashMap<String, SpecVal>,
    mut states: Vec<SymState>,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<SymState>, String> {
    for fact in facts {
        let mut next = Vec::new();
        for g in states {
            let gs = assume_fact_list(ctx, fact, env, g, stream)?;
            if next.len() + gs.len() > MAX_DISJ_BRANCHES {
                return Err(format!(
                    "disjunctive assertions exceeded branch cap ({MAX_DISJ_BRANCHES})"
                ));
            }
            next.extend(gs);
        }
        states = next;
    }
    Ok(states)
}

pub fn sym_reveal_reg(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    reg_nm: &str,
    e: &SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if !st.regs.contains_key(reg_nm) {
        return Err(format!("a trace-clear step names unknown register `{reg_nm}`"));
    }
    if ctx.fn_decl.trace_exprs.is_empty() {
        return Err("a trace-clear step requires a computed value listed in `trace depends on`".to_string());
    }
    if !ctx.trace_clean(e) {
        return Err("a trace-clear step names an expression that may depend on values kept out of the trace".to_string());
    }
    let mut s1 = st.clone();
    let res = eval_sexpr(ctx, e, &ctx.env, &mut s1, Some(stream))?;
    let rv = s1.regs[reg_nm].clone();
    match res {
        SpecVal::Row(v) => {
            entail_eq(&s1.facts, &v, &rv, stream)?;
        }
        SpecVal::Call(_, _) => {
            expand_eq(ctx, &res, &SpecVal::Row(rv), &mut s1, stream)?;
        }
        _ => return Err("a trace-clear step names an expression that is not a number".to_string()),
    }
    st.marks.insert(reg_nm.to_string(), false);
    Ok(())
}

// ---------------------------------------------------------------------------
// Word-level specification evaluator (`weval`, `ensuresw`, `lanes`, `cells`)
// ---------------------------------------------------------------------------

pub const WOWN: &[&str] = &["word", "counter", "lo", "hi", "words", "bytes_of", "le_bytes", "number.le"];

pub fn is_wown(name: &str) -> bool {
    WOWN.contains(&name)
}

pub fn run_at(r_idx: usize, runs: &[(String, usize, usize)]) -> Option<usize> {
    runs.iter().position(|(_, ri, _)| *ri == r_idx)
}

pub fn w_id_of(tab: &WordTab, xs: &[(usize, u32)]) -> Option<usize> {
    match xs {
        [] => tab.find(&WordNode::Atom(r_const_u64(0))),
        [(i, 1)] => Some(*i),
        _ => tab.find(&WordNode::Add(xs.to_vec())),
    }
}

pub fn w_atom_id(tab: &WordTab, st: &SymState, r: &Row) -> Option<usize> {
    let wr = r_word(r);
    if let Some(i) = tab.find(&WordNode::Atom(wr.clone())) {
        return Some(i);
    }
    if let Some(vi) = r_var_idx(&wr) {
        if let Some(&tid) = st.var_to_term.get(&vi) {
            if tid < tab.arr.len() {
                return Some(tid);
            }
        }
    }
    if let Some((_, rem)) = st.div_cache.get(&(r.clone(), Int::from(W32_U64))) {
        return tab.find(&WordNode::Atom(rem.clone()));
    }
    None
}

pub fn w_quot_of(st: &SymState, r: &Row, m: &Int) -> Option<Row> {
    if r.v.iter().all(|(_, c)| rem_floor_pos(c, m).is_zero()) {
        let v: Vec<(usize, Int)> = r
            .v
            .iter()
            .filter_map(|(i, c)| {
                let q = div_floor_pos(c, m);
                if q.is_zero() { None } else { Some((*i, q)) }
            })
            .collect();
        return Some(Row { c: div_floor_pos(&r.c, m), v });
    }
    if let Some((q, _)) = sym_split(&st.facts, r, m, &st.word32_vars) {
        return Some(q);
    }
    st.div_cache.get(&(r.clone(), m.clone())).map(|(q, _)| q.clone())
}

pub fn w_low_of(st: &SymState, r: &Row, m: &Int) -> Option<Row> {
    if r.v.iter().all(|(_, c)| rem_floor_pos(c, m).is_zero()) {
        return Some(r_const(rem_floor_pos(&r.c, m)));
    }
    if st.facts.plain(r) && st.facts.plain(&r_sub(&r_const(m - Int::one()), r)) {
        return Some(r.clone());
    }
    if *m == Int::from(W32_U64) && is_word32_row(st, r) {
        return Some(r.clone());
    }
    if let Some((_, rem)) = sym_split(&st.facts, r, m, &st.word32_vars) {
        return Some(rem);
    }
    st.div_cache.get(&(r.clone(), m.clone())).map(|(_, rem)| rem.clone())
}

pub fn w_high_of(st: &SymState, r: &Row) -> Option<Row> {
    let w32 = Int::from(W32_U64);
    let rh = r_high(r);
    if rh.c.is_zero() && rh.v.is_empty() && !r.v.is_empty() {
        if let Some((q, _)) = st.div_cache.get(&(r.clone(), w32.clone())) {
            return Some(q.clone());
        }
        return w_quot_of(st, r, &w32);
    }
    if r_word(r).v.is_empty() || (r_has_high(r) && is_word32_row(st, &r_word(r))) {
        return Some(rh);
    }
    if let Some((q, _)) = st.div_cache.get(&(r.clone(), w32.clone())) {
        return Some(q.clone());
    }
    w_quot_of(st, r, &w32)
}

pub fn w_known_or(st: &SymState, x: &Row, y: &Row) -> Option<Row> {
    st.or_cache
        .get(&(x.clone(), y.clone()))
        .or_else(|| st.or_cache.get(&(y.clone(), x.clone())))
        .cloned()
}

fn w_hi_plus(tab: &WordTab, st: &SymState, r: &Row) -> Option<usize> {
    if r.c.is_positive() && r.c < Int::from(W32_U64) {
        let base = Row { c: Int::zero(), v: r.v.clone() };
        if st.facts.plain(&base) {
            let a = w_atom_id(tab, st, r)?;
            let l = w_atom_id(tab, st, &base)?;
            let hq = w_high_of(st, &base)?;
            let h = w_atom_id(tab, st, &hq)?;
            let one = tab.find(&WordNode::Atom(r_word(&r_const_i64(1))))?;
            let m = tab.find(&WordNode::Ult(a, l))?;
            let h1 = w_id_of(tab, &merge_add(tab.addends(&[(h, 1)]), tab.addends(&[(one, 1)])))?;
            return tab.find(&WordNode::Sel(m, h1, h));
        }
    }
    None
}

pub fn w_input_word_id(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, j: usize, k: usize) -> Option<usize> {
    if let Some(i) = tab.find(&WordNode::Input(j, k)) {
        return Some(i);
    }
    if let Some((_, r_idx, _)) = ctx.word_runs.get(j) {
        if let Some(fj) = run_at(*r_idx, &ctx.fixeds_list) {
            if let Some(&v) = st.known_load.get(&(fj, 4 * k)) {
                if let Some(i2) = w_atom_id(tab, st, &r_var(v)) {
                    return Some(i2);
                }
            }
            if k > 0 {
                if let Some(&v2) = st.known_load.get(&(fj, 4 * (k - 1))) {
                    if let Some(hq) = w_high_of(st, &r_var(v2)) {
                        return w_atom_id(tab, st, &hq);
                    }
                }
            }
        }
    }
    None
}

// Keep the position of a defined word, even when no instruction made its
// term. Other cannot justify any output word, call key or operation.
fn word_value(term: Option<usize>) -> WVal {
    match term {
        Some(i) => WVal::Word(vec![(i, 1)]),
        None => WVal::Other,
    }
}

fn input_words(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, reg: usize, off: usize, n: usize) -> Option<WVal> {
    let j = run_at(reg, &ctx.word_runs)?;
    let mut words = Vec::new();
    words.try_reserve_exact(n / 4).ok()?;
    for k in 0..n / 4 {
        words.push(word_value(w_input_word_id(ctx, tab, st, j, off / 4 + k)));
    }
    Some(WVal::List(words))
}

pub fn w_env(ctx: &FnCtx<'_>) -> HashMap<String, WVal> {
    use crate::parser::ArgKind;
    let mut we = HashMap::new();
    for (idx_a, a) in ctx.fn_decl.args.iter().enumerate() {
        let r_idx = ctx.reg_to_idx[&ctx.arg_regs[idx_a]];
        match &a.kind {
            ArgKind::Number => {
                we.insert(a.name.clone(), WVal::Num(r_var(r_idx)));
            }
            ArgKind::Bytes(len_nm) => {
                if let Some(&l_idx) = ctx.arg_reg_idx_by_name.get(len_nm) {
                    we.insert(a.name.clone(), WVal::Region(r_idx, RegionLen::Reg(l_idx)));
                }
            }
            ArgKind::BytesConst(cnt) => {
                we.insert(a.name.clone(), WVal::Run(r_idx, *cnt));
            }
            ArgKind::Fixed(cnt_s) | ArgKind::Inout(cnt_s) => {
                if let Ok(cnt) = cnt_s.parse::<usize>() {
                    we.insert(a.name.clone(), WVal::Run(r_idx, cnt));
                }
            }
            _ => {}
        }
    }
    for (&j_f, (fnm, cnt8, l_idx)) in &ctx.tables_by_j {
        we.insert(fnm.clone(), WVal::Lanes(j_f, *cnt8, *l_idx));
    }
    we
}

fn w_num_op(st: &SymState, op: &str, x: &Row, y: &Row) -> Option<WVal> {
    let f = &st.facts;
    match op {
        "+" => Some(WVal::Num(r_add(x, y))),
        "-" => {
            let d = r_sub(x, y);
            if f.plain(&d) { Some(WVal::Num(d)) } else { None }
        }
        "==" => {
            if r_same_row(f, x, y) {
                Some(WVal::Bool(true))
            } else if f.plain(&r_sub(&r_sub(x, y), &r_const_i64(1)))
                || f.plain(&r_sub(&r_sub(y, x), &r_const_i64(1)))
            {
                Some(WVal::Bool(false))
            } else {
                None
            }
        }
        "<" => {
            if f.plain(&r_sub(&r_sub(y, x), &r_const_i64(1))) {
                Some(WVal::Bool(true))
            } else if f.plain(&r_sub(x, y)) {
                Some(WVal::Bool(false))
            } else {
                None
            }
        }
        ">=" => {
            if f.plain(&r_sub(x, y)) {
                Some(WVal::Bool(true))
            } else if f.plain(&r_sub(&r_sub(y, x), &r_const_i64(1))) {
                Some(WVal::Bool(false))
            } else {
                None
            }
        }
        "<=" => {
            if f.plain(&r_sub(y, x)) {
                Some(WVal::Bool(true))
            } else if f.plain(&r_sub(&r_sub(x, y), &r_const_i64(1))) {
                Some(WVal::Bool(false))
            } else {
                None
            }
        }
        ">" => {
            if f.plain(&r_sub(&r_sub(x, y), &r_const_i64(1))) {
                Some(WVal::Bool(true))
            } else if f.plain(&r_sub(y, x)) {
                Some(WVal::Bool(false))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn w_int_bin(op: &str, a: &Int, b: &Int) -> Option<WVal> {
    match op {
        "+" => Some(WVal::Int(a + b)),
        "-" => if a >= b { Some(WVal::Int(a - b)) } else { None },
        "*" => Some(WVal::Int(a * b)),
        "/" => if b.is_positive() { Some(WVal::Int(div_floor_pos(a, b))) } else { None },
        "%" => if b.is_positive() { Some(WVal::Int(rem_floor_pos(a, b))) } else { None },
        "|" => if !a.is_negative() && !b.is_negative() { Some(WVal::Int(a | b)) } else { None },
        "&" => if !a.is_negative() && !b.is_negative() { Some(WVal::Int(a & b)) } else { None },
        "^" => if !a.is_negative() && !b.is_negative() { Some(WVal::Int(a ^ b)) } else { None },
        "*%" => if !a.is_negative() && !b.is_negative() { Some(WVal::Int((a * b) % pow2(64))) } else { None },
        "==" => Some(WVal::Bool(a == b)),
        "!=" => Some(WVal::Bool(a != b)),
        "<" => Some(WVal::Bool(a < b)),
        "<=" => Some(WVal::Bool(a <= b)),
        ">" => Some(WVal::Bool(a > b)),
        ">=" => Some(WVal::Bool(a >= b)),
        _ => None,
    }
}

fn w_bit_num_int(st: &SymState, op: &str, r: &Row, m: &Int) -> Option<WVal> {
    match op {
        "|" => {
            if m.is_zero() && st.facts.plain(r) {
                return Some(WVal::Num(r.clone()));
            }
            if let Some(kv) = w_known_or(st, r, &r_const(m.clone())) {
                return Some(WVal::Num(kv));
            }
            let r_nonneg = st.facts.plain(r)
                || r_var_idx(r).is_some_and(|vi| st.word32_vars.contains(&vi));
            if !m.is_negative() && r_nonneg {
                let cm = r_const(m.clone());
                if crate::step::disjoint_or(st, r, &cm) || crate::step::disjoint_or(st, &cm, r) {
                    return Some(WVal::Num(r_add(r, &cm)));
                }
            }
            for jbits in [8u32, 16, 32] {
                let powj = pow2(jbits);
                if *m >= powj
                    && st.facts.plain(r)
                    && st.facts.plain(&r_sub(&r_const(&powj - Int::one()), r))
                {
                    let rem = rem_floor_pos(m, &powj);
                    if rem.is_zero() {
                        return Some(WVal::Num(r_add(r, &r_const(m.clone()))));
                    }
                    if let Some(kv2) = w_known_or(st, r, &r_const(rem.clone())) {
                        return Some(WVal::Num(r_add(&kv2, &r_const(m - rem))));
                    }
                    break;
                }
            }
            None
        }
        "&" => {
            if m.is_zero() && st.facts.plain(r) {
                return Some(WVal::Num(r_const_i64(0)));
            }
            if let Some(kv) = known_and(st, r, &r_const(m.clone())) {
                return Some(WVal::Num(kv));
            }
            if let Some((0, w)) = mask_span(m) {
                if st.facts.plain(r) {
                    return w_low_of(st, r, &pow2(w)).map(WVal::Num);
                }
            }
            None
        }
        "^" => {
            if m.is_zero() && st.facts.plain(r) {
                Some(WVal::Num(r.clone()))
            } else {
                known_xor(st, r, &r_const(m.clone())).map(WVal::Num)
            }
        }
        _ => None,
    }
}

fn lookup_known_block(tab: &WordTab, st: &SymState, jf: usize, p: usize, off_r: &Row) -> Option<WVal> {
    for (bj, bc, boff, bvs) in &st.known_block {
        if *bj == jf && *bc == p && r_same_row(&st.facts, boff, off_r) {
            let mut ws = Vec::with_capacity(bvs.len());
            for &bvi in bvs {
                let tid = tab.find(&WordNode::Atom(r_word(&r_var(bvi))))?;
                ws.push(WVal::Word(vec![(tid, 1)]));
            }
            return Some(WVal::List(ws));
        }
    }
    None
}

fn search_the_val(
    ctx: &FnCtx<'_>,
    tab: &WordTab,
    st: &SymState,
    wenv: &HashMap<String, WVal>,
    xnm: &str,
    which: &str,
    mut vals: Vec<Int>,
    body: &SExpr,
    fuel: usize,
) -> Option<WVal> {
    if which == "greatest" {
        vals.reverse();
    }
    for n in vals {
        let mut ne = wenv.clone();
        ne.insert(xnm.to_string(), WVal::Int(n.clone()));
        match weval(ctx, tab, st, &ne, body, fuel)? {
            WVal::Bool(true) => return Some(WVal::Int(n)),
            WVal::Bool(false) => continue,
            _ => return None,
        }
    }
    None
}

pub fn weval(
    ctx: &FnCtx<'_>,
    tab: &WordTab,
    st: &SymState,
    wenv: &HashMap<String, WVal>,
    e: &SExpr,
    fuel: usize,
) -> Option<WVal> {
    if fuel == 0 {
        return None;
    }
    let items = e.as_list()?;
    let tag = items.first()?.as_atom()?;
    match tag {
        "num" => {
            let n = parse_int(items.get(1)?.as_atom()?).ok()?;
            if !n.is_negative() { Some(WVal::Int(n)) } else { None }
        }
        "name" => wenv.get(items.get(1)?.as_atom()?).cloned(),
        "bin" => {
            if items.len() != 4 {
                return None;
            }
            let op = items[1].as_atom()?;
            let xv = weval(ctx, tab, st, wenv, &items[2], fuel - 1)?;
            let yv = weval(ctx, tab, st, wenv, &items[3], fuel - 1)?;
            match (&xv, &yv) {
                (WVal::Int(a), WVal::Int(b)) => w_int_bin(op, a, b),
                (WVal::Word(xs), WVal::Word(ys)) => match op {
                    "+" => Some(WVal::Word(merge_add(tab.addends(xs), tab.addends(ys)))),
                    "^" | "&" => {
                        let term = w_id_of(tab, xs).zip(w_id_of(tab, ys)).and_then(|(x, y)| {
                            let (a, b) = (x.min(y), x.max(y));
                            tab.find(&if op == "^" { WordNode::Xor(a, b) } else { WordNode::Band(a, b) })
                        });
                        Some(word_value(term))
                    }
                    _ => None,
                },
                (WVal::Word(xs), WVal::Int(n_bi)) => {
                    let n = n_bi.to_u32()?;
                    // The contract defines these two word/number operations,
                    // not every shift instruction of the machine.
                    let node = match op {
                        ">>>" if n <= 32 => WordNode::Rotr,
                        ">>" if n < 32 => WordNode::Shr,
                        _ => return None,
                    };
                    Some(word_value(w_id_of(tab, xs).and_then(|a| tab.find(&node(a, n)))))
                }
                (WVal::Num(r), WVal::Int(m)) => match op {
                    "*" if !m.is_negative() => Some(WVal::Num(r_scale(m, r))),
                    "%" if m.is_positive() => w_low_of(st, r, m).map(WVal::Num),
                    "/" if m.is_positive() => w_quot_of(st, r, m).map(WVal::Num),
                    "|" | "&" | "^" => w_bit_num_int(st, op, r, m),
                    _ => w_num_op(st, op, r, &r_const(m.clone())),
                },
                (WVal::Int(m), WVal::Num(r)) => match op {
                    "*" if !m.is_negative() => Some(WVal::Num(r_scale(m, r))),
                    "|" | "&" | "^" => w_bit_num_int(st, op, r, m),
                    _ => w_num_op(st, op, &r_const(m.clone()), r),
                },
                (WVal::Num(xr), WVal::Num(yr)) => match op {
                    "|" => {
                        if xr == yr && st.facts.plain(xr) {
                            Some(WVal::Num(xr.clone()))
                        } else {
                            w_known_or(st, xr, yr).map(WVal::Num)
                        }
                    }
                    "&" => {
                        if xr == yr && st.facts.plain(xr) {
                            Some(WVal::Num(xr.clone()))
                        } else {
                            known_and(st, xr, yr).map(WVal::Num)
                        }
                    }
                    "^" => {
                        if xr == yr && st.facts.plain(xr) {
                            Some(WVal::Num(r_const_i64(0)))
                        } else {
                            known_xor(st, xr, yr).map(WVal::Num)
                        }
                    }
                    _ => w_num_op(st, op, xr, yr),
                },
                (WVal::Counter(cr), WVal::Int(m)) => {
                    if op == "+" && !m.is_negative() {
                        Some(WVal::Counter(if m.is_zero() {
                            cr.clone()
                        } else {
                            r_add(cr, &r_const(m.clone()))
                        }))
                    } else {
                        None
                    }
                }
                (WVal::List(xs), WVal::List(ys)) if op == "++" => {
                    let mut out = xs.clone();
                    out.extend_from_slice(ys);
                    Some(WVal::List(out))
                }
                _ => None,
            }
        }
        "ifx" => {
            if items.len() != 4 {
                return None;
            }
            match weval(ctx, tab, st, wenv, &items[1], fuel - 1)? {
                WVal::Bool(true) => weval(ctx, tab, st, wenv, &items[2], fuel - 1),
                WVal::Bool(false) => weval(ctx, tab, st, wenv, &items[3], fuel - 1),
                _ => None,
            }
        }
        "index" => {
            if items.len() != 3 {
                return None;
            }
            let av = weval(ctx, tab, st, wenv, &items[1], fuel - 1)?;
            let iv = weval(ctx, tab, st, wenv, &items[2], fuel - 1)?;
            match (&av, &iv) {
                (WVal::List(xs), WVal::Int(k)) => {
                    let ku = k.to_usize()?;
                    xs.get(ku).cloned()
                }
                (WVal::Run(r, n), WVal::Int(k)) => {
                    let ku = k.to_usize()?;
                    if ku < *n { Some(WVal::PByte(*r, ku)) } else { None }
                }
                (WVal::Part(r, off, n), WVal::Int(k)) => {
                    let ku = k.to_usize()?;
                    if ku < *n { Some(WVal::PByte(*r, off + ku)) } else { None }
                }
                (WVal::Span(r, off_r, slen_r), WVal::Int(k)) => {
                    if off_r.v.is_empty() && !off_r.c.is_negative() && !k.is_negative() {
                        let ku = k.to_usize()?;
                        let offu = off_r.c.to_usize()?;
                        if st.facts.plain(&r_sub(slen_r, &r_const_u64((ku + 1) as u64))) {
                            return Some(WVal::PByte(*r, offu + ku));
                        }
                    }
                    None
                }
                (WVal::Lanes(jf, cnt8, l_idx), WVal::Int(k)) => {
                    let ku = k.to_usize()?;
                    if ku < *cnt8 { Some(WVal::Lane(*jf, 8 * ku, *l_idx)) } else { None }
                }
                (WVal::Lane(jf, p, _), WVal::Int(k)) => {
                    if k.is_negative() {
                        return None;
                    }
                    lookup_known_block(tab, st, *jf, *p, &r_const(Int::from(64) * k))
                }
                (WVal::Lane(jf, p, _), WVal::Num(kr)) => {
                    lookup_known_block(tab, st, *jf, *p, &r_scale_i64(64, kr))
                }
                _ => None,
            }
        }
        "call" => {
            if items.len() < 2 {
                return None;
            }
            let fn_nm = items[1].as_atom()?;
            let mut vs = Vec::with_capacity(items.len() - 2);
            for ae in &items[2..] {
                vs.push(weval(ctx, tab, st, wenv, ae, fuel - 1)?);
            }
            if fn_nm == "len" && vs.len() == 1 {
                return match &vs[0] {
                    WVal::Region(_, lr) => Some(WVal::Num(lr.row())),
                    WVal::Span(_, _, sl) => Some(WVal::Num(sl.clone())),
                    WVal::Run(_, n) | WVal::Part(_, _, n) => Some(WVal::Int(Int::from(*n))),
                    WVal::List(xs) => Some(WVal::Int(Int::from(xs.len()))),
                    WVal::WBytes(ids) => Some(WVal::Int(Int::from(4 * ids.len()))),
                    _ => None,
                };
            }
            if is_wown(fn_nm) {
                if vs.len() != 1 {
                    return None;
                }
                return match &vs[0] {
                    WVal::Int(n) => {
                        if fn_nm == "word" && !n.is_negative() {
                            let r = r_word(&r_const(n.clone()));
                            let zero = r.c.is_zero();
                            match tab.find(&WordNode::Atom(r)) {
                                Some(i) => Some(WVal::Word(vec![(i, 1)])),
                                None if zero => Some(WVal::Word(Vec::new())),
                                None => None,
                            }
                        } else if fn_nm == "counter" && !n.is_negative() {
                            Some(WVal::Counter(r_const(n.clone())))
                        } else {
                            None
                        }
                    }
                    WVal::Num(r) => {
                        // A packed number is nonnegative if both pieces are.
                        if !(st.facts.plain(r) || (st.facts.plain(&r_word(r)) && st.facts.plain(&r_high(r)))) {
                            return None;
                        }
                        if fn_nm == "word" {
                            let i = w_atom_id(tab, st, r)?;
                            Some(WVal::Word(vec![(i, 1)]))
                        } else if fn_nm == "counter" {
                            Some(WVal::Counter(r.clone()))
                        } else {
                            None
                        }
                    }
                    WVal::Word(_) if fn_nm == "word" => Some(vs[0].clone()),
                    WVal::Counter(r) => match fn_nm {
                        "counter" => Some(vs[0].clone()),
                        "lo" => {
                            let i = w_atom_id(tab, st, r)?;
                            Some(WVal::Word(vec![(i, 1)]))
                        }
                        "hi" => {
                            if let Some(hq) = w_high_of(st, r) {
                                if let Some(i) = w_atom_id(tab, st, &hq) {
                                    return Some(WVal::Word(vec![(i, 1)]));
                                }
                            }
                            let i2 = w_hi_plus(tab, st, r)?;
                            Some(WVal::Word(vec![(i2, 1)]))
                        }
                        _ => None,
                    },
                    WVal::Run(r_idx, n) if fn_nm == "words" && (n % 4) == 0 => {
                        input_words(ctx, tab, st, *r_idx, 0, *n)
                    }
                    WVal::Part(r_idx, off, n) => {
                        if fn_nm == "words" && (off % 4) == 0 && (n % 4) == 0 {
                            return input_words(ctx, tab, st, *r_idx, *off, *n);
                        }
                        if fn_nm == "number.le" && *n == 8 {
                            if let Some(fj) = run_at(*r_idx, &ctx.fixeds_list) {
                                if let Some(&v) = st.known_load.get(&(fj, *off)) {
                                    return Some(WVal::Num(r_var(v)));
                                }
                            }
                        }
                        None
                    }
                    WVal::WBytes(ids) => {
                        if fn_nm == "words" {
                            return Some(WVal::List(
                                ids.iter().map(|&i| WVal::Word(vec![(i, 1)])).collect(),
                            ));
                        }
                        if fn_nm == "number.le" && ids.len() == 2 {
                            let (a, b) = (ids[0], ids[1]);
                            if let (Some(WordNode::Atom(r1)), Some(WordNode::Atom(r2))) =
                                (tab.arr.get(a), tab.arr.get(b))
                            {
                                if is_word32_row(st, r1) && is_word32_row(st, r2) {
                                    return Some(WVal::Num(r_add(r1, &r_scale(&Int::from(W32_U64), r2))));
                                }
                            }
                        }
                        None
                    }
                    WVal::List(xs) if fn_nm == "bytes_of" => word_ids(tab, xs).map(WVal::WBytes),
                    WVal::List(xs) if fn_nm == "words" && !xs.is_empty() => {
                        let WVal::PByte(r0, off0) = xs[0] else { return None };
                        let n = xs.len();
                        if (off0 % 4) == 0
                            && (n % 4) == 0
                            && xs
                                .iter()
                                .enumerate()
                                .all(|(idx_b, b)| *b == WVal::PByte(r0, off0 + idx_b))
                        {
                            return input_words(ctx, tab, st, r0, off0, n);
                        }
                        None
                    }
                    _ => None,
                };
            }
            if st.known_held.has_fn(fn_nm) || st.known_held_b.has_fn(fn_nm) || st.known_use.has_fn(fn_nm) {
                if let Some(ks) = flat_keys(tab, &vs) {
                    if let Some(ids0) = st.known_held.find(&st.facts, fn_nm, &ks, same_keys) {
                        return Some(WVal::List(
                            ids0.iter().map(|&i| WVal::Word(vec![(i, 1)])).collect(),
                        ));
                    }
                    if let Some(ids0) = st.known_held_b.find(&st.facts, fn_nm, &ks, same_keys) {
                        return Some(WVal::WBytes(ids0.clone()));
                    }
                    if let Some(&h0) = st.known_use.find(&st.facts, fn_nm, &ks, same_keys) {
                        return Some(WVal::Use(h0));
                    }
                }
            }
            if let Some(def) = ctx.defs.get(fn_nm) {
                if def.params.len() == vs.len() {
                    let sub_env: HashMap<String, WVal> =
                        def.params.iter().cloned().zip(vs).collect();
                    return weval(ctx, tab, st, &sub_env, &def.body, fuel - 1);
                }
            }
            None
        }
        "list" => {
            let mut out = Vec::with_capacity(items.len() - 1);
            for it in &items[1..] {
                out.push(weval(ctx, tab, st, wenv, it, fuel - 1)?);
            }
            Some(WVal::List(out))
        }
        "let" => {
            if items.len() != 4 {
                return None;
            }
            let nm = items[1].as_atom()?;
            let v = weval(ctx, tab, st, wenv, &items[2], fuel - 1)?;
            let mut ne = wenv.clone();
            ne.insert(nm.to_string(), v);
            weval(ctx, tab, st, &ne, &items[3], fuel - 1)
        }
        "each" => {
            if items.len() != 5 {
                return None;
            }
            let xnm = items[2].as_atom()?;
            let WVal::Int(lo) = weval(ctx, tab, st, wenv, &items[3], fuel - 1)? else { return None };
            let WVal::Int(hi) = weval(ctx, tab, st, wenv, &items[4], fuel - 1)? else { return None };
            let lo_i = lo.to_i64()?;
            let hi_i = hi.to_i64()?;
            if hi_i < lo_i {
                return Some(WVal::List(Vec::new()));
            }
            if (hi_i as i128) - (lo_i as i128) > 65536 {
                return None;
            }
            let mut out = Vec::new();
            for idx_i in lo_i..hi_i {
                let mut ne = wenv.clone();
                ne.insert(xnm.to_string(), WVal::Int(Int::from(idx_i)));
                out.push(weval(ctx, tab, st, &ne, &items[1], fuel - 1)?);
            }
            Some(WVal::List(out))
        }
        "with" => {
            if items.len() < 2 {
                return None;
            }
            let WVal::List(mut lst) = weval(ctx, tab, st, wenv, &items[1], fuel - 1)? else {
                return None;
            };
            let rest = &items[2..];
            if rest.len() % 2 != 0 {
                return None;
            }
            for pair in rest.chunks_exact(2) {
                let WVal::Int(iv) = weval(ctx, tab, st, wenv, &pair[0], fuel - 1)? else {
                    return None;
                };
                let xv = weval(ctx, tab, st, wenv, &pair[1], fuel - 1)?;
                let idx = iv.to_usize()?;
                if idx >= lst.len() {
                    return None;
                }
                lst[idx] = xv;
            }
            Some(WVal::List(lst))
        }
        "slice" => {
            if items.len() != 4 {
                return None;
            }
            let av = weval(ctx, tab, st, wenv, &items[1], fuel - 1)?;
            let lo_v = weval(ctx, tab, st, wenv, &items[2], fuel - 1)?;
            let hi_v = weval(ctx, tab, st, wenv, &items[3], fuel - 1)?;
            match (&lo_v, &hi_v) {
                (WVal::Int(i_bi), WVal::Int(j_bi)) => {
                    let i = i_bi.to_usize()?;
                    let j = j_bi.to_usize()?;
                    if i > j {
                        return None;
                    }
                    match av {
                        WVal::Run(r, n) if j <= n => Some(WVal::Part(r, i, j - i)),
                        WVal::Part(r, off, n) if j <= n => Some(WVal::Part(r, off + i, j - i)),
                        WVal::Region(r, lr) if st.facts.plain(&r_sub(&lr.row(), &r_const_u64(j as u64))) => {
                            Some(WVal::Part(r, i, j - i))
                        }
                        WVal::Span(r, off_r, slen_r)
                            if st.facts.plain(&r_sub(&slen_r, &r_const_u64(j as u64))) =>
                        {
                            if off_r.v.is_empty() && !off_r.c.is_negative() {
                                let offu = off_r.c.to_usize()?;
                                Some(WVal::Part(r, offu + i, j - i))
                            } else {
                                Some(WVal::Span(
                                    r,
                                    r_add(&off_r, &r_const_u64(i as u64)),
                                    r_const_u64((j - i) as u64),
                                ))
                            }
                        }
                        WVal::List(xs) if j <= xs.len() => Some(WVal::List(xs[i..j].to_vec())),
                        WVal::WBytes(ids)
                            if (i % 4) == 0 && (j % 4) == 0 && (j / 4) <= ids.len() =>
                        {
                            Some(WVal::WBytes(ids[i / 4..j / 4].to_vec()))
                        }
                        _ => None,
                    }
                }
                (WVal::Int(i_bi), WVal::Num(jr)) => {
                    if i_bi.is_negative() {
                        return None;
                    }
                    let ir = r_const(i_bi.clone());
                    if let WVal::Region(r, lr) = av {
                        if st.facts.plain(&r_sub(jr, &ir)) && st.facts.plain(&r_sub(&lr.row(), jr)) {
                            return Some(WVal::Span(r, ir.clone(), r_sub(jr, &ir)));
                        }
                    }
                    None
                }
                (WVal::Num(ir), WVal::Num(jr)) => match av {
                    WVal::Region(r, lr)
                        if st.facts.plain(ir)
                            && st.facts.plain(&r_sub(jr, ir))
                            && st.facts.plain(&r_sub(&lr.row(), jr)) =>
                    {
                        Some(WVal::Span(r, ir.clone(), r_sub(jr, ir)))
                    }
                    WVal::Span(r, off_r, slen_r)
                        if st.facts.plain(ir)
                            && st.facts.plain(&r_sub(jr, ir))
                            && st.facts.plain(&r_sub(&slen_r, jr)) =>
                    {
                        Some(WVal::Span(r, r_add(&off_r, ir), r_sub(jr, ir)))
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        "record" => {
            let mut fvs = Vec::with_capacity(items.len() - 1);
            for fp in &items[1..] {
                let ps = fp.as_list()?;
                if ps.len() != 2 {
                    return None;
                }
                let fnm = ps[0].as_atom()?.to_string();
                let v = weval(ctx, tab, st, wenv, &ps[1], fuel - 1)?;
                fvs.push((fnm, v));
            }
            for (h_rec, rfields, rids) in &st.known_record {
                if rec_matches(&st.facts, &tab.arr, rfields, rids, &fvs) {
                    return Some(WVal::Use(*h_rec));
                }
            }
            Some(WVal::Record(fvs))
        }
        "field" => {
            if items.len() != 3 {
                return None;
            }
            let fnm = items[2].as_atom()?;
            let WVal::Record(fvs) = weval(ctx, tab, st, wenv, &items[1], fuel - 1)? else {
                return None;
            };
            fvs.into_iter().find(|(k, _)| k == fnm).map(|(_, v)| v)
        }
        "thenumber" => {
            if items.len() != 6 {
                return None;
            }
            let which = items[1].as_atom()?;
            let xnm = items[2].as_atom()?;
            let WVal::Int(lo) = weval(ctx, tab, st, wenv, &items[3], fuel - 1)? else { return None };
            let WVal::Int(hi) = weval(ctx, tab, st, wenv, &items[4], fuel - 1)? else { return None };
            let (lo_i, hi_i) = (lo.to_i64()?, hi.to_i64()?);
            if hi_i < lo_i || (hi_i as i128) - (lo_i as i128) > 65536 {
                return None;
            }
            let vals = (lo_i..hi_i).map(Int::from).collect();
            search_the_val(ctx, tab, st, wenv, xnm, which, vals, &items[5], fuel - 1)
        }
        "thepower" => {
            if items.len() != 4 {
                return None;
            }
            let which = items[1].as_atom()?;
            let xnm = items[2].as_atom()?;
            let vals = (0u32..64).map(|k| Int::from(1u64 << k)).collect();
            search_the_val(ctx, tab, st, wenv, xnm, which, vals, &items[3], fuel - 1)
        }
        _ => None,
    }
}

fn word_ids(tab: &WordTab, xs: &[WVal]) -> Option<Vec<usize>> {
    xs.iter().map(|it| match it {
        WVal::Word(ws) => w_id_of(tab, ws),
        _ => None,
    }).collect()
}

pub fn flat_key(tab: &WordTab, v: &WVal) -> Option<FlatKey> {
    match v {
        WVal::Int(n) => Some(FlatKey::Num(r_const(n.clone()))),
        WVal::Num(r) => Some(FlatKey::Num(r.clone())),
        WVal::Counter(r) => Some(FlatKey::Counter(r.clone())),
        WVal::List(xs) => word_ids(tab, xs).map(FlatKey::Words),
        WVal::Lane(a, b, c) => Some(FlatKey::Lane(*a, *b, *c)),
        WVal::Use(h) => Some(FlatKey::Use(*h)),
        WVal::Span(r, o, l) => Some(FlatKey::Span(*r, o.clone(), l.clone())),
        WVal::Region(r, lr) => Some(FlatKey::Span(*r, r_const_i64(0), lr.row())),
        WVal::Run(r, n) => Some(FlatKey::Span(*r, r_const_i64(0), r_const_u64(*n as u64))),
        WVal::Part(r, off, n) => {
            Some(FlatKey::Span(*r, r_const_u64(*off as u64), r_const_u64(*n as u64)))
        }
        WVal::WBytes(ids) => Some(FlatKey::WBytes(ids.clone())),
        _ => None,
    }
}

pub fn flat_keys(tab: &WordTab, vs: &[WVal]) -> Option<Vec<FlatKey>> {
    vs.iter().map(|v| flat_key(tab, v)).collect()
}

pub fn key_ok(k: &FlatKey, nvars: usize, ntab: usize) -> bool {
    match k {
        FlatKey::Num(r) | FlatKey::Counter(r) => r.max_var() <= nvars,
        FlatKey::Words(ids) | FlatKey::WBytes(ids) => ids.iter().all(|&i| i < ntab),
        FlatKey::Lane(_, _, _) => true,
        FlatKey::Span(_, o, l) => o.max_var() <= nvars && l.max_var() <= nvars,
        FlatKey::Use(h) => *h < nvars,
    }
}

pub fn same_key(facts: &FactList, a: &FlatKey, b: &FlatKey) -> bool {
    match (a, b) {
        (FlatKey::Num(x), FlatKey::Num(y)) | (FlatKey::Counter(x), FlatKey::Counter(y)) => {
            r_same_row(facts, x, y)
        }
        (FlatKey::Span(r1, o1, l1), FlatKey::Span(r2, o2, l2)) => {
            r1 == r2 && r_same_row(facts, o1, o2) && r_same_row(facts, l1, l2)
        }
        _ => a == b,
    }
}

pub fn same_keys(facts: &FactList, ks1: &[FlatKey], ks2: &[FlatKey]) -> bool {
    ks1.len() == ks2.len() && ks1.iter().zip(ks2.iter()).all(|(a, b)| same_key(facts, a, b))
}

pub fn wval_ok(v: &WVal, nvars: usize, ntab: usize) -> bool {
    match v {
        WVal::Int(_) | WVal::Bool(_) | WVal::Run(_, _) | WVal::Part(_, _, _) | WVal::PByte(_, _) | WVal::Other => true,
        WVal::Num(r) | WVal::Counter(r) => r.max_var() <= nvars,
        WVal::Word(ps) => ps.iter().all(|(i, _)| *i < ntab),
        WVal::List(xs) => xs.iter().all(|x| wval_ok(x, nvars, ntab)),
        WVal::Use(h) => *h < nvars,
        WVal::WBytes(ids) => ids.iter().all(|&i| i < ntab),
        _ => false,
    }
}

fn can_name(e: &SExpr) -> bool {
    let Some(items) = e.as_list() else { return false };
    match items.first().and_then(|x| x.as_atom()) {
        Some("bin" | "ifx" | "call") => true,
        Some("let") => items.get(3).map_or(false, can_name),
        _ => false,
    }
}

pub fn nameval(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    wenv_c: &HashMap<String, WVal>,
    e: &SExpr,
    fuel: usize,
    skip_weval: bool,
) -> Option<WVal> {
    if fuel == 0 {
        return None;
    }
    if !skip_weval {
        if let Some(mut v0) = weval(ctx, &st.tab, st, wenv_c, e, 1000) {
            if let WVal::Num(ref r) = v0 {
                if r.v.is_empty() {
                    v0 = WVal::Int(r.c.clone());
                }
            }
            return if wval_ok(&v0, st.nvars, st.tab.arr.len()) { Some(v0) } else { None };
        }
    }
    let items = e.as_list()?;
    let tag = items.first()?.as_atom()?;
    match tag {
        "bin" => {
            if items.len() != 4 {
                return None;
            }
            let op = items[1].as_atom()?;
            let xv = nameval(ctx, st, wenv_c, &items[2], fuel - 1, false)?;
            let yv = nameval(ctx, st, wenv_c, &items[3], fuel - 1, false)?;
            let mut tmp_env = HashMap::new();
            tmp_env.insert("__x".to_string(), xv.clone());
            tmp_env.insert("__y".to_string(), yv.clone());
            let syn = SExpr::List(vec![
                SExpr::Atom("bin".to_string()),
                SExpr::Atom(op.to_string()),
                SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom("__x".to_string())]),
                SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom("__y".to_string())]),
            ]);
            if let Some(rv) = weval(ctx, &st.tab, st, &tmp_env, &syn, 4) {
                return if wval_ok(&rv, st.nvars, st.tab.arr.len()) { Some(rv) } else { None };
            }
            if op == "|" {
                if let (WVal::Num(a_r), WVal::Int(k)) = (&xv, &yv) {
                    if !k.is_negative()
                        && st.facts.plain(a_r)
                        && st.facts.plain(&r_sub(&r_const_u64(M64_U64), a_r))
                    {
                        let b_r = r_const(k.clone());
                        if let Some(hit) = w_known_or(st, a_r, &b_r) {
                            return Some(WVal::Num(hit));
                        }
                        let nv = st.fresh_var_u64();
                        st.or_cache.insert((a_r.clone(), b_r.clone()), nv.clone());
                        st.facts.push(r_sub(&nv, a_r));
                        st.facts.push(r_sub(&nv, &b_r));
                        st.facts.push(r_sub(&r_add(a_r, &b_r), &nv));
                        return Some(WVal::Num(nv));
                    }
                }
            }
            None
        }
        "ifx" => {
            if items.len() != 4 {
                return None;
            }
            match weval(ctx, &st.tab, st, wenv_c, &items[1], 1000)? {
                WVal::Bool(true) => nameval(ctx, st, wenv_c, &items[2], fuel - 1, true),
                WVal::Bool(false) => nameval(ctx, st, wenv_c, &items[3], fuel - 1, true),
                _ => None,
            }
        }
        "let" => {
            if items.len() != 4 {
                return None;
            }
            let nm = items[1].as_atom()?;
            let nv0 = st.nvars;
            let xv = nameval(ctx, st, wenv_c, &items[2], fuel - 1, false)?;
            let mut ne = wenv_c.clone();
            ne.insert(nm.to_string(), xv);
            nameval(ctx, st, &ne, &items[3], fuel - 1, st.nvars == nv0)
        }
        "call" => {
            if items.len() < 2 {
                return None;
            }
            let fn_nm = items[1].as_atom()?;
            if fn_nm == "len" || is_wown(fn_nm) {
                return None;
            }
            let def = ctx.defs.get(fn_nm)?;
            let nv0 = st.nvars;
            let mut vs = Vec::with_capacity(items.len() - 2);
            for ae in &items[2..] {
                vs.push(nameval(ctx, st, wenv_c, ae, fuel - 1, false)?);
            }
            if vs.len() != def.params.len() {
                return None;
            }
            let Some(ks) = flat_keys(&st.tab, &vs) else {
                let sub: HashMap<String, WVal> = def.params.iter().cloned().zip(vs).collect();
                return nameval(ctx, st, &sub, &def.body, fuel - 1, st.nvars == nv0);
            };
            if let Some(ids0) = st.known_held.find(&st.facts, fn_nm, &ks, same_keys).cloned() {
                if ids0.iter().all(|&i| i < st.tab.arr.len()) {
                    return Some(WVal::List(
                        ids0.into_iter().map(|i| WVal::Word(vec![(i, 1)])).collect(),
                    ));
                }
                return None;
            }
            if let Some(&h0) = st.known_use.find(&st.facts, fn_nm, &ks, same_keys) {
                return if h0 < st.nvars { Some(WVal::Use(h0)) } else { None };
            }
            if can_name(&def.body) {
                let sub: HashMap<String, WVal> = def.params.iter().cloned().zip(vs).collect();
                if let Some(rv) = nameval(ctx, st, &sub, &def.body, fuel - 1, st.nvars == nv0) {
                    return Some(rv);
                }
            }
            if ks.iter().all(|k| key_ok(k, st.nvars, st.tab.arr.len())) {
                let h_new = st.nvars;
                st.nvars += 1;
                st.known_use.add(fn_nm, ks, h_new);
                return Some(WVal::Use(h_new));
            }
            None
        }
        _ => None,
    }
}

pub fn sym_know(st: &mut SymState, stream: &mut ProofStream<'_>, limit: usize) -> Result<(), String> {
    for _ in 0..limit {
        match stream.peek() {
            Some(ProofItem::Know(g)) => {
                let g = g.clone();
                stream.pos += 1;
                if g.max_var() > st.nvars {
                    return Err("`k` row speaks of an unknown variable not in use".to_string());
                }
                entail(&st.facts, &g, stream)?;
                st.facts.push(g);
            }
            Some(ProofItem::Tag(t, _)) if t == "next" => {
                stream.pos += 1;
                break;
            }
            _ => break,
        }
    }
    Ok(())
}

pub fn rec_matches(
    facts: &FactList,
    arr: &[WordNode],
    fields: &[RecField],
    ids: &[usize],
    fvs: &[(String, WVal)],
) -> bool {
    if fields.len() != fvs.len() {
        return false;
    }
    let mut pos = 0usize;
    for (rf, (x, v)) in fields.iter().zip(fvs.iter()) {
        if rf.name() != x {
            return false;
        }
        match rf {
            RecField::Words(_, n) => {
                let WVal::List(ws) = v else { return false };
                if ws.len() != *n || pos + n > ids.len() {
                    return false;
                }
                for (k_w, wv) in ws.iter().enumerate() {
                    let WVal::Word(ps) = wv else { return false };
                    if ps.len() != 1 || ps[0] != (ids[pos + k_w], 1) {
                        return false;
                    }
                }
                pos += n;
            }
            RecField::Bytes(_, n) => {
                let WVal::WBytes(bs) = v else { return false };
                if (n % 4) != 0 || pos + n / 4 > ids.len() || bs.as_slice() != &ids[pos..pos + n / 4] {
                    return false;
                }
                pos += n / 4;
            }
            RecField::U64(_, _) => {
                let WVal::Num(vr) = v else { return false };
                if pos + 2 > ids.len() {
                    return false;
                }
                let (Some(WordNode::Atom(r1)), Some(WordNode::Atom(r2))) =
                    (arr.get(ids[pos]), arr.get(ids[pos + 1]))
                else {
                    return false;
                };
                let wmax = r_const_u64(W32_U64 - 1);
                if !(facts.plain(r1)
                    && facts.plain(&r_sub(&wmax, r1))
                    && facts.plain(r2)
                    && facts.plain(&r_sub(&wmax, r2))
                    && r_same_row(facts, vr, &r_add(r1, &r_scale(&Int::from(W32_U64), r2))))
                {
                    return false;
                }
                pos += 2;
            }
        }
    }
    pos == ids.len()
}

fn parse_rec_part(x: &str, e: &SExpr) -> Option<RecField> {
    let items = e.as_list()?;
    if items.len() != 4 || items[0].as_atom() != Some("ifx") {
        return None;
    }
    // Else must be `(index (list (num 0)) (num 1))`
    let want_else = SExpr::List(vec![
        SExpr::Atom("index".to_string()),
        SExpr::List(vec![
            SExpr::Atom("list".to_string()),
            SExpr::List(vec![SExpr::Atom("num".to_string()), SExpr::Atom("0".to_string())]),
        ]),
        SExpr::List(vec![SExpr::Atom("num".to_string()), SExpr::Atom("1".to_string())]),
    ]);
    if items[3] != want_else {
        return None;
    }
    let cond = items[1].as_list()?;
    if cond.len() != 4 || cond[0].as_atom() != Some("bin") {
        return None;
    }
    let op = cond[1].as_atom()?;
    let rhs = cond[3].as_list()?;
    if rhs.len() != 2 || rhs[0].as_atom() != Some("num") {
        return None;
    }
    let k = parse_int(rhs[1].as_atom()?).ok()?;
    let name_x = SExpr::List(vec![SExpr::Atom("name".to_string()), SExpr::Atom(x.to_string())]);
    if op == "==" {
        let lhs = cond[2].as_list()?;
        if lhs.len() == 3 && lhs[0].as_atom() == Some("call") && lhs[1].as_atom() == Some("len") {
            let fl = lhs[2].as_list()?;
            if fl.len() == 3 && fl[0].as_atom() == Some("field") && fl[1] == name_x {
                let fn1 = fl[2].as_atom()?.to_string();
                let ku = k.to_usize()?;
                let field_e = SExpr::List(vec![
                    SExpr::Atom("field".to_string()),
                    name_x.clone(),
                    SExpr::Atom(fn1.clone()),
                ]);
                if items[2] == field_e {
                    return Some(RecField::Words(fn1, ku));
                }
                let words_field = SExpr::List(vec![
                    SExpr::Atom("call".to_string()),
                    SExpr::Atom("words".to_string()),
                    field_e,
                ]);
                if items[2] == words_field && (ku % 4) == 0 {
                    return Some(RecField::Bytes(fn1, ku));
                }
            }
        }
    }
    if op == "<" {
        let fl = cond[2].as_list()?;
        if fl.len() == 3 && fl[0].as_atom() == Some("field") && fl[1] == name_x {
            let fn1 = fl[2].as_atom()?.to_string();
            let ctr = SExpr::List(vec![
                SExpr::Atom("call".to_string()),
                SExpr::Atom("counter".to_string()),
                SExpr::List(vec![
                    SExpr::Atom("field".to_string()),
                    name_x,
                    SExpr::Atom(fn1.clone()),
                ]),
            ]);
            let want_thn = SExpr::List(vec![
                SExpr::Atom("list".to_string()),
                SExpr::List(vec![
                    SExpr::Atom("call".to_string()),
                    SExpr::Atom("lo".to_string()),
                    ctr.clone(),
                ]),
                SExpr::List(vec![
                    SExpr::Atom("call".to_string()),
                    SExpr::Atom("hi".to_string()),
                    ctr,
                ]),
            ]);
            if items[2] == want_thn && k.is_positive() && k <= pow2(64) {
                return Some(RecField::U64(fn1, k));
            }
        }
    }
    None
}

pub fn parse_rec_body(x: &str, e: &SExpr) -> Option<Vec<RecField>> {
    if let Some(items) = e.as_list() {
        if items.len() == 4 && items[0].as_atom() == Some("bin") && items[1].as_atom() == Some("++") {
            let mut out = vec![parse_rec_part(x, &items[2])?];
            out.extend(parse_rec_body(x, &items[3])?);
            return Some(out);
        }
    }
    Some(vec![parse_rec_part(x, e)?])
}

pub fn returns_record(names: &[&str], e: &SExpr) -> bool {
    let Some(items) = e.as_list() else { return false };
    match items.first().and_then(|x| x.as_atom()) {
        Some("let") => items.len() == 4 && returns_record(names, &items[3]),
        Some("ifx") => items.len() == 4 && returns_record(names, &items[2]) && returns_record(names, &items[3]),
        Some("record") => {
            let got: Vec<&str> = items[1..]
                .iter()
                .filter_map(|p| p.as_list()?.first()?.as_atom())
                .collect();
            got.len() == items.len() - 1 && got.as_slice() == names
        }
        _ => false,
    }
}

pub fn rec_bound_facts(base: usize, fields: &[RecField]) -> Vec<Row> {
    let mut out = Vec::new();
    let mut off = 0usize;
    let w32 = Int::from(W32_U64);
    for rf in fields {
        if let RecField::U64(_, bound) = rf {
            out.push(r_sub(
                &r_const(bound - Int::one()),
                &r_add(&r_var(base + off), &r_scale(&w32, &r_var(base + off + 1))),
            ));
        }
        off += rf.nwords();
    }
    out
}

pub fn register_val_arg(
    ctx: &FnCtx<'_>,
    wenv_v: &HashMap<String, WVal>,
    fuel: usize,
    st_v: &mut SymState,
    e: &SExpr,
) -> Option<FlatKey> {
    if let Some(v) = weval(ctx, &st_v.tab, st_v, wenv_v, e, 1000) {
        if let Some(k) = flat_key(&st_v.tab, &v) {
            if key_ok(&k, st_v.nvars, st_v.tab.arr.len()) {
                return Some(k);
            }
        }
    }
    if fuel > 0 {
        let items = e.as_list()?;
        if items.len() >= 2 && items[0].as_atom() == Some("call") {
            let fn_nm = items[1].as_atom()?;
            if fn_nm != "len" && !is_wown(fn_nm) {
                let def = ctx.defs.get(fn_nm)?;
                let mut ks = Vec::with_capacity(items.len() - 2);
                for ae in &items[2..] {
                    ks.push(register_val_arg(ctx, wenv_v, fuel - 1, st_v, ae)?);
                }
                if def.params.len() == ks.len() {
                    if let Some(&h_hit) = st_v.known_use.find(&st_v.facts, fn_nm, &ks, same_keys) {
                        return Some(FlatKey::Use(h_hit));
                    }
                    let h_new = st_v.nvars;
                    st_v.nvars += 1;
                    st_v.known_use.add(fn_nm, ks, h_new);
                    return Some(FlatKey::Use(h_new));
                }
            }
        }
    }
    None
}

pub fn attach_val_arrays(ctx: &FnCtx<'_>, st_r: &mut SymState) {
    if ctx.val_arrays_list.is_empty() {
        return;
    }
    for (jf, (_, _, n_f)) in ctx.fixeds_list.iter().enumerate() {
        for kw in 0..(n_f / 4) {
            st_r.tab.intern(WordNode::Input(jf, kw));
        }
    }
    let base_j = ctx.fixeds_list.len() + ctx.inouts_list.len() + ctx.regions_list.len();
    let vs_map: HashMap<&str, (&str, &SExpr)> = ctx
        .fn_decl
        .valspecs
        .iter()
        .map(|(nm, idx_nm, ex)| (nm.as_str(), (idx_nm.as_str(), ex)))
        .collect();
    for (k_va, (xnm, _, l_idx, ch, el)) in ctx.val_arrays_list.iter().enumerate() {
        let Some(&(idx_nm, expr)) = vs_map.get(xnm.as_str()) else { continue };
        let j = base_j + k_va;
        let nw = el / 4;
        if nw == 0 || *ch == 0 {
            continue;
        }
        let mut idxs = Vec::new();
        let mut seen_i = HashSet::new();
        for nd in &st_r.tab.arr {
            if let WordNode::Input(nj, nk) = *nd {
                if nj == j {
                    let ii = nk / nw;
                    if seen_i.insert(ii) {
                        idxs.push(ii);
                    }
                }
            }
        }
        for ii in idxs {
            if !st_r
                .facts
                .plain(&r_sub(&r_var(*l_idx), &r_const_u64(((ii + 1) * ch) as u64)))
            {
                continue;
            }
            let mut ids = Vec::with_capacity(nw);
            let mut ok_ids = true;
            for kw in 0..nw {
                match st_r.tab.find(&WordNode::Input(j, ii * nw + kw)) {
                    Some(tid) => ids.push(tid),
                    None => {
                        ok_ids = false;
                        break;
                    }
                }
            }
            if !ok_ids {
                continue;
            }
            if let Some(items) = expr.as_list() {
                if items.len() >= 2 && items[0].as_atom() == Some("call") {
                    if let Some(fn_nm) = items[1].as_atom() {
                        if fn_nm != "len" && !is_wown(fn_nm) {
                            if let Some(def) = ctx.defs.get(fn_nm) {
                                let mut we = w_env(ctx);
                                we.insert(idx_nm.to_string(), WVal::Int(Int::from(ii)));
                                let mut ks = Vec::new();
                                let mut ok_k = true;
                                for ae in &items[2..] {
                                    match register_val_arg(ctx, &we, 4, st_r, ae) {
                                        Some(ak) => ks.push(ak),
                                        None => {
                                            ok_k = false;
                                            break;
                                        }
                                    }
                                }
                                if ok_k && ks.len() == def.params.len() {
                                    st_r.known_held.add(fn_nm, ks, ids);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn find_out_run(ctx: &FnCtx<'_>, run_nm: &str) -> Option<(usize, usize)> {
    ctx.outs_list
        .iter()
        .enumerate()
        .find(|(_, (onm, _, _))| onm == run_nm)
        .map(|(idx, &(_, _, out_n))| (idx, out_n))
}

pub fn check_ensuresw(
    ctx: &FnCtx<'_>,
    st_r: &mut SymState,
    run_nm: &str,
    part: Option<(usize, usize)>,
    val_e: &SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    sym_know(st_r, stream, 200)?;
    attach_val_arrays(ctx, st_r);
    let items = val_e.as_list().ok_or("`ensuresw` value must be `(call bytes_of ...)`")?;
    if items.len() != 3 || items[0].as_atom() != Some("call") || items[1].as_atom() != Some("bytes_of") {
        return Err("`ensuresw` value must be `(call bytes_of ...)`".to_string());
    }
    let Some((w_idx, out_n)) = find_out_run(ctx, run_nm) else {
        return Err(format!("`ensuresw` names unknown output run `{run_nm}`"));
    };
    let (first, size) = part.unwrap_or((0, out_n));
    let we = w_env(ctx);
    let Some(WVal::List(lst)) = weval(ctx, &st_r.tab, st_r, &we, &items[2], 1000) else {
        return Err("the specification's words are not followed on the terms the function made".to_string());
    };
    if (first % 4) != 0 || lst.len() * 4 != size || first + size > out_n {
        return Err("a word of the run is not known to hold what the specification says".to_string());
    }
    for (k_w, wv) in lst.iter().enumerate() {
        let WVal::Word(ps) = wv else {
            return Err("a word of the run is not known to hold what the specification says".to_string());
        };
        let Some(tid) = w_id_of(&st_r.tab, ps) else {
            return Err("a word of the run is not known to hold what the specification says".to_string());
        };
        if st_r.wrote_w.get(&(w_idx, first / 4 + k_w)) != Some(&tid) {
            return Err("a word of the run is not known to hold what the specification says".to_string());
        }
    }
    Ok(())
}

/// A word store may promise the bytes of a call result or a copy of an
/// input. Do not expand a claimed input beyond the words actually stored.
fn promised_words(ctx: &FnCtx<'_>, st: &SymState, v: WVal) -> Option<Vec<usize>> {
    let (reg, off, len) = match v {
        WVal::WBytes(ids) => return Some(ids),
        WVal::Run(reg, len) => (reg, 0, len),
        WVal::Part(reg, off, len) => (reg, off, len),
        _ => return None,
    };
    if off % 4 != 0 || len % 4 != 0 || len / 4 > st.wrote_w.len() {
        return None;
    }
    let WVal::List(words) = input_words(ctx, &st.tab, st, reg, off, len)? else { return None };
    word_ids(&st.tab, &words)
}

/// Check the entire promised byte range against the recorded word stores.
pub fn check_ensure_bytes_w(
    ctx: &FnCtx<'_>,
    st_r: &SymState,
    run_nm: &str,
    lo_e: &SExpr,
    hi_e: &SExpr,
    val_e: &SExpr,
) -> bool {
    if ctx.fn_decl.result.is_some()
        || !ctx.fn_decl.lanes.is_empty()
        || ctx
            .fn_decl
            .args
            .iter()
            .any(|a| matches!(a.kind, crate::parser::ArgKind::Fixed(_) | crate::parser::ArgKind::Inout(_)))
    {
        return false;
    }
    let Some((w_idx, out_n)) = find_out_run(ctx, run_nm) else {
        return false;
    };
    let parse_num = |e: &SExpr| -> Option<i64> {
        let items = e.as_list()?;
        if items.len() == 2 && items[0].as_atom() == Some("num") {
            items[1].as_atom()?.parse::<i64>().ok()
        } else {
            None
        }
    };
    let (Some(a), Some(b)) = (parse_num(lo_e), parse_num(hi_e)) else {
        return false;
    };
    if a < 0 || a % 4 != 0 || a > b || (b - a) % 4 != 0 || b > out_n as i64 {
        return false;
    }
    let we = w_env(ctx);
    let Some(ids) = weval(ctx, &st_r.tab, st_r, &we, val_e, 1000)
        .and_then(|v| promised_words(ctx, st_r, v)) else {
        return false;
    };
    if ids.len() * 4 != (b - a) as usize {
        return false;
    }
    let first_w = (a as usize) / 4;
    for (k_w, &tid) in ids.iter().enumerate() {
        if st_r.wrote_w.get(&(w_idx, first_w + k_w)) != Some(&tid) {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Place / loop invariant helpers (`lanes`, `cells`, `wrote` range)
// ---------------------------------------------------------------------------

fn place_wenv(ctx: &FnCtx<'_>, pl: &Place, st_p: &SymState) -> Result<HashMap<String, WVal>, String> {
    let mut we = w_env(ctx);
    for (nm, rn) in &pl.names {
        let r = st_p
            .regs
            .get(rn)
            .ok_or_else(|| format!("at place {} register `{rn}` is out of range", pl.pc))?;
        we.insert(nm.clone(), WVal::Num(r.clone()));
    }
    Ok(we)
}

pub fn lanes_shown(ctx: &FnCtx<'_>, pl: &Place, st_p: &SymState) -> Result<(), String> {
    let we = place_wenv(ctx, pl, st_p)?;
    for pln in &pl.lanes {
        let mut call_items = vec![
            SExpr::Atom("call".to_string()),
            SExpr::Atom(pln.f_name.clone()),
        ];
        call_items.extend(pln.arg_exprs.iter().cloned());
        let call_e = SExpr::List(call_items);
        for i in 0..16usize {
            let mut ne = we.clone();
            ne.insert(pln.x_var.clone(), WVal::Int(Int::from(i)));
            let Some(WVal::List(ws)) = weval(ctx, &st_p.tab, st_p, &ne, &call_e, 1000) else {
                return Err(format!("at place {} vector lanes `{}` do not match lane {i}", pl.pc, pln.f_name));
            };
            if ws.len() != pln.vregs.len() {
                return Err(format!("at place {} vector lanes `{}` do not match lane {i}", pl.pc, pln.f_name));
            }
            for (&vr, wv) in pln.vregs.iter().zip(ws.iter()) {
                let WVal::Word(ps) = wv else {
                    return Err(format!("at place {} lane {i} is not a word", pl.pc));
                };
                let tid = w_id_of(&st_p.tab, ps)
                    .ok_or_else(|| format!("at place {} vector register v{vr} lane {i} does not match `{}`", pl.pc, pln.f_name))?;
                let vec_v = st_p.vec.get(&vr)
                    .ok_or_else(|| format!("at place {} vector register v{vr} lane {i} does not match `{}`", pl.pc, pln.f_name))?;
                if vec_v.get(i) != Some(&tid) {
                    return Err(format!("at place {} vector register v{vr} lane {i} does not match `{}`", pl.pc, pln.f_name));
                }
            }
        }
    }
    Ok(())
}

pub fn cells_shown(ctx: &FnCtx<'_>, pl: &Place, st_p: &SymState) -> Result<(), String> {
    let we = place_wenv(ctx, pl, st_p)?;
    let sp_diff = r_sub(&st_p.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]);
    for cl in &pl.cells {
        let c_row = r_add(&sp_diff, &r_const_i64(cl.offset));
        let Some(held) = st_p.spill.get(&c_row) else {
            return Err(format!("at place {} stack cell at +{} is not stored", pl.pc, cl.offset));
        };
        if held.len() != 16 {
            return Err(format!("at place {} stack cell at +{} is not stored", pl.pc, cl.offset));
        }
        for i in 0..16usize {
            let mut ne = we.clone();
            ne.insert(cl.var.clone(), WVal::Int(Int::from(i)));
            let Some(WVal::Word(ps)) = weval(ctx, &st_p.tab, st_p, &ne, &cl.expr, 1000) else {
                return Err(format!("at place {} stack cell +{} lane {i} is not a word", pl.pc, cl.offset));
            };
            let tid = w_id_of(&st_p.tab, &ps)
                .ok_or_else(|| format!("at place {} stack cell +{} lane {i} does not match", pl.pc, cl.offset))?;
            if tid != held[i] {
                return Err(format!("at place {} stack cell +{} lane {i} does not match", pl.pc, cl.offset));
            }
        }
    }
    Ok(())
}

pub fn suppose_lanes_cells(ctx: &FnCtx<'_>, pl: &Place, st_p: &mut SymState) -> Result<(), String> {
    let we = place_wenv(ctx, pl, st_p)?;
    for pln in &pl.lanes {
        if pln.f_name == "len" || is_wown(&pln.f_name) {
            return Err("a place's lanes must name a specification definition".to_string());
        }
        let mut lane_keys = Vec::with_capacity(16);
        for i in 0..16usize {
            let mut ne = we.clone();
            ne.insert(pln.x_var.clone(), WVal::Int(Int::from(i)));
            let mut vs = Vec::with_capacity(pln.arg_exprs.len());
            for ae in &pln.arg_exprs {
                let v = weval(ctx, &st_p.tab, st_p, &ne, ae, 1000)
                    .ok_or_else(|| format!("at place {} lane {i} arguments not followed", pl.pc))?;
                vs.push(v);
            }
            let ks = flat_keys(&st_p.tab, &vs)
                .ok_or_else(|| format!("at place {} lane {i} keys not followed", pl.pc))?;
            if !ks.iter().all(|k| key_ok(k, st_p.nvars, st_p.tab.arr.len())) {
                return Err(format!("at place {} lane {i} keys not followed", pl.pc));
            }
            lane_keys.push(ks);
        }
        let m = pln.vregs.len();
        let base_u = st_p.nvars;
        st_p.nvars += 16 * m;
        let made: Vec<usize> = (0..(16 * m))
            .map(|u| st_p.tab.w_atom(&r_var(base_u + u)))
            .collect();
        for (k_r, &vr) in pln.vregs.iter().enumerate() {
            st_p.vec.insert(vr, (0..16).map(|i| made[m * i + k_r]).collect());
        }
        for i in 0..16usize {
            let vals: Vec<usize> = (0..m).map(|k_r| made[m * i + k_r]).collect();
            st_p.known_held.add(&pln.f_name, lane_keys[i].clone(), vals);
        }
    }
    let sp_diff = r_sub(&st_p.regs[ctx.sp_reg], &ctx.entry_regs[ctx.sp_reg]);
    for cl in &pl.cells {
        let c_row = r_add(&sp_diff, &r_const_i64(cl.offset));
        let mut ids = Vec::with_capacity(16);
        for i in 0..16usize {
            let mut ne = we.clone();
            ne.insert(cl.var.clone(), WVal::Int(Int::from(i)));
            let Some(WVal::Word(ps)) = weval(ctx, &st_p.tab, st_p, &ne, &cl.expr, 1000) else {
                return Err(format!("at place {} general stack cell +{} lane {i} not followed", pl.pc, cl.offset));
            };
            let tid = w_id_of(&st_p.tab, &ps)
                .filter(|&id| id < st_p.tab.arr.len())
                .ok_or_else(|| format!("at place {} general stack cell +{} lane {i} not in table", pl.pc, cl.offset))?;
            ids.push(tid);
        }
        st_p.spill.insert(c_row, ids);
    }
    Ok(())
}

pub const DEEP: usize = 8;

/// Built-in names (`len` + `Contract.own`) that never expand as user `each` definitions.
fn is_builtin_each_skip(name: &str) -> bool {
    matches!(
        name,
        "len" | "word" | "counter" | "lo" | "hi" | "words" | "bytes_of" | "le_bytes" | "number.le"
    )
}

/// Match `(each body x 0 hi)` (`0 <= hi`) -> `Some((x, body, hi))`.
fn match_each_zero<'a>(expr: &'a SExpr) -> Option<(&'a str, &'a SExpr, usize)> {
    let items = expr.as_list()?;
    if items.len() != 5 || items[0].as_atom() != Some("each") {
        return None;
    }
    let lo_is_zero = items[3]
        .as_list()
        .map_or(false, |v| v.len() == 2 && v[0].as_atom() == Some("num") && v[1].as_atom() == Some("0"));
    if !lo_is_zero {
        return None;
    }
    let hi_list = items[4].as_list()?;
    if hi_list.len() != 2 || hi_list[0].as_atom() != Some("num") {
        return None;
    }
    let hi = parse_int(hi_list[1].as_atom()?).ok()?.to_usize()?;
    let x_var = items[2].as_atom()?;
    Some((x_var, &items[1], hi))
}

/// Match `(call le_bytes (num eb) (each body x 0 hi))` with `eb in {1,2,4,8}`.
fn match_le_bytes_each<'a>(expr: &'a SExpr) -> Option<(&'a str, &'a SExpr, usize, usize)> {
    let items = expr.as_list()?;
    if items.len() != 4 || items[0].as_atom() != Some("call") || items[1].as_atom() != Some("le_bytes") {
        return None;
    }
    let eb_list = items[2].as_list()?;
    if eb_list.len() != 2 || eb_list[0].as_atom() != Some("num") {
        return None;
    }
    let eb = parse_int(eb_list[1].as_atom()?).ok()?.to_usize()?;
    if !matches!(eb, 1 | 2 | 4 | 8) {
        return None;
    }
    let (x_var, body, hi) = match_each_zero(&items[3])?;
    Some((x_var, body, hi, eb))
}

/// Syntactically check whether `f_name` reaches an `(each b x 0 hi)` or `(call le_bytes eb (each b x 0 hi))`
/// definition through at most `fuel` forwarding calls (excluding `len` and `own`). Pure `bool`.
pub fn is_each_def(ctx: &FnCtx<'_>, fuel: usize, f_name: &str) -> bool {
    if fuel == 0 || is_builtin_each_skip(f_name) {
        return false;
    }
    let Some(def) = ctx.defs.get(f_name) else {
        return false;
    };
    if match_each_zero(&def.body).is_some() || match_le_bytes_each(&def.body).is_some() {
        return true;
    }
    let Some(items) = def.body.as_list() else {
        return false;
    };
    if items.len() >= 2 && items[0].as_atom() == Some("call") {
        return items[1].as_atom().map_or(false, |g| is_each_def(ctx, fuel - 1, g));
    }
    false
}

/// Follow up to `fuel` forwarding definition calls (`def f(p) { g(args) }`) to reach an
/// `(each b x 0 hi)` or `(call le_bytes eb (each b x 0 hi))` (`0 <= hi`) definition.
pub fn resolve_each_call<'a>(
    ctx: &'a FnCtx<'a>,
    err_msg: &str,
    fuel: usize,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    f_name: &'a str,
    arg_exprs: &'a [SExpr],
    stream: &mut ProofStream<'_>,
) -> Result<(&'a str, Vec<SpecVal>), String> {
    if fuel == 0 || is_builtin_each_skip(f_name) {
        return Err(err_msg.to_string());
    }
    let Some(def) = ctx.defs.get(f_name) else {
        return Err(err_msg.to_string());
    };
    let vs = eval_arguments(ctx, arg_exprs, env, st, Some(stream))?;
    if def.params.len() != vs.len() {
        return Err(err_msg.to_string());
    }
    if each_of_strided(ctx, f_name, vs.len()).is_some() {
        return Ok((f_name, vs));
    }
    let Some(items) = def.body.as_list() else {
        return Err(err_msg.to_string());
    };
    if items.len() >= 2 && items[0].as_atom() == Some("call") {
        let Some(g_name) = items[1].as_atom() else {
            return Err(err_msg.to_string());
        };
        let sub_env: HashMap<String, SpecVal> = def.params.iter().cloned().zip(vs).collect();
        return resolve_each_call(ctx, err_msg, fuel - 1, &sub_env, st, g_name, &items[2..], stream);
    }
    Err(err_msg.to_string())
}

pub fn each_of_strided<'a>(
    ctx: &'a FnCtx<'a>,
    f_name: &str,
    nargs: usize,
) -> Option<(&'a [String], &'a str, &'a SExpr, usize, usize)> {
    if is_builtin_each_skip(f_name) {
        return None;
    }
    let def = ctx.defs.get(f_name)?;
    if def.params.len() != nargs {
        return None;
    }
    if let Some((x_var, body, hi)) = match_each_zero(&def.body) {
        return Some((&def.params, x_var, body, hi, 1));
    }
    if let Some((x_var, body, hi, eb)) = match_le_bytes_each(&def.body) {
        return Some((&def.params, x_var, body, hi, eb));
    }
    None
}

/// Evaluate an explicit byte-list specification expression (`list`, `++`, `ifx`, or non-`own` `def`
/// call returning a list), matching `Core.lean:slist` + `numbers` (entailing `v >= 0` for each element),
/// while rejecting lists exceeding `max_len` incrementally to prevent exponential `++` blowup.
pub fn eval_slist(
    ctx: &FnCtx<'_>,
    fuel: usize,
    max_len: usize,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    e: &SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<Row>, String> {
    if fuel == 0 {
        return Err("a list defined deeper than this verifier follows".to_string());
    }
    let items = e.as_list().ok_or_else(|| "a list is expected".to_string())?;
    let head = items
        .first()
        .and_then(|x| x.as_atom())
        .ok_or_else(|| "a list is expected".to_string())?;
    match head {
        "list" => {
            let n = items.len().saturating_sub(1);
            if n > max_len {
                return Err("ensures list longer than output buffer".to_string());
            }
            let mut rows = Vec::with_capacity(n);
            for v in eval_arguments(ctx, &items[1..], env, st, Some(stream))? {
                let SpecVal::Row(r) = v else {
                    return Err("a list written out of what are no numbers".to_string());
                };
                entail(&st.facts, &r, stream)?;
                rows.push(r);
            }
            Ok(rows)
        }
        "bin" if items.len() == 4 && items[1].as_atom() == Some("++") => {
            let mut a = eval_slist(ctx, fuel - 1, max_len, env, st, &items[2], stream)?;
            if a.len() > max_len {
                return Err("ensures list longer than output buffer".to_string());
            }
            let b = eval_slist(ctx, fuel - 1, max_len - a.len(), env, st, &items[3], stream)?;
            a.extend(b);
            Ok(a)
        }
        "ifx" if items.len() == 4 => match eval_cond_val_mode(ctx, &items[1], env, st, stream, false)? {
            CondVal::Bool(taken) => eval_slist(
                ctx,
                fuel - 1,
                max_len,
                env,
                st,
                if taken { &items[2] } else { &items[3] },
                stream,
            ),
            CondVal::Bit(_) => Err("a condition that is not true or false".to_string()),
        },
        "let" if items.len() == 4 => {
            let nm = items[1]
                .as_atom()
                .ok_or_else(|| "malformed let name".to_string())?;
            let (raw_v, hi) = eval_sexpr_mode(ctx, &items[2], env, st, Some(stream), false)?;
            let bound_v = match raw_v {
                SpecVal::Call(_, _) => {
                    SpecVal::Row(as_num_with(ctx, raw_v, hi, env, st, Some(stream), 64, false)?)
                }
                other => other,
            };
            let mut inner = env.clone();
            inner.insert(nm.to_string(), bound_v);
            eval_slist(ctx, fuel - 1, max_len, &inner, st, &items[3], stream)
        }
        "each" if items.len() == 5 => {
            let x = items[2]
                .as_atom()
                .ok_or_else(|| "a list is expected".to_string())?;
            let lo = items[3]
                .as_list()
                .filter(|v| v.len() == 2 && v[0].as_atom() == Some("num"))
                .and_then(|v| v[1].as_atom())
                .and_then(|s| parse_int(s).ok())
                .ok_or_else(|| "a list is expected".to_string())?;
            let hi = items[4]
                .as_list()
                .filter(|v| v.len() == 2 && v[0].as_atom() == Some("num"))
                .and_then(|v| v[1].as_atom())
                .and_then(|s| parse_int(s).ok())
                .ok_or_else(|| "a list is expected".to_string())?;
            if !lo.is_zero() || hi.is_negative() {
                return Err("a list is expected".to_string());
            }
            let hi_usize = hi
                .to_usize()
                .ok_or_else(|| "ensures list longer than output buffer".to_string())?;
            if hi_usize > max_len {
                return Err("ensures list longer than output buffer".to_string());
            }
            let mut rows = Vec::with_capacity(hi_usize);
            for k in 0..hi_usize {
                let mut inner = env.clone();
                inner.insert(x.to_string(), SpecVal::Row(r_const_u64(k as u64)));
                let (raw_v, hi_v) = eval_sexpr_mode(ctx, &items[1], &inner, st, Some(stream), false)?;
                let r = as_num_with(ctx, raw_v, hi_v, &inner, st, Some(stream), 64, false)?;
                entail(&st.facts, &r, stream)?;
                rows.push(r);
            }
            Ok(rows)
        }
        "call" if items.len() >= 2 => {
            let f_name = items[1]
                .as_atom()
                .ok_or_else(|| "a list is expected".to_string())?;
            let vs = eval_arguments(ctx, &items[2..], env, st, Some(stream))?;
            if matches!(
                f_name,
                "len" | "word" | "counter" | "lo" | "hi" | "words" | "bytes_of" | "le_bytes" | "number.le"
            ) {
                return Err(format!("{f_name}, of the language's own: not here yet"));
            }
            let Some(def) = ctx.defs.get(f_name) else {
                return Err(format!("no definition {f_name}"));
            };
            if def.params.len() != vs.len() {
                return Err(format!("{f_name} takes another number of things"));
            }
            let sub_env: HashMap<String, SpecVal> = def.params.iter().cloned().zip(vs).collect();
            eval_slist(ctx, fuel - 1, max_len, &sub_env, st, &def.body, stream)
        }
        _ => Err(format!("a list is expected in ensures: {e:?}")),
    }
}

pub fn wrote_at(wrote_list: &[(String, Row, Row)], run_nm: &str, place_row: &Row) -> Option<Row> {
    for (w_nm, o_row, b_val) in wrote_list {
        if w_nm == run_nm {
            let d = r_sub(o_row, place_row);
            if d.v.is_empty() && d.c.is_zero() {
                return Some(b_val.clone());
            }
        }
    }
    None
}

/// Prefer a syntactic offset match across `wrote_list`; fall back to `facts.const_of` equality
/// only on a syntactic miss (matches `Core.lean:wroteAtWith`).
pub fn wrote_at_with(
    facts: &FactList,
    wrote_list: &[(String, Row, Row)],
    run_nm: &str,
    place_row: &Row,
) -> Option<Row> {
    if let Some(b_val) = wrote_at(wrote_list, run_nm, place_row) {
        return Some(b_val);
    }
    for (w_nm, o_row, b_val) in wrote_list {
        if w_nm == run_nm {
            let d = r_sub(o_row, place_row);
            if !d.v.is_empty() && facts.const_of(&d).map_or(false, |k| k.is_zero()) {
                return Some(b_val.clone());
            }
        }
    }
    None
}

pub fn wrote_elem_at(
    facts: &FactList,
    wrote: &[(String, Row, Row)],
    run_name: &str,
    byte_off: &Row,
    elem_bytes: usize,
) -> Option<Row> {
    match elem_bytes {
        0 => Some(r_const_i64(0)),
        1 => wrote_at_with(facts, wrote, run_name, byte_off),
        n => {
            let b0 = wrote_at_with(facts, wrote, run_name, byte_off)?;
            let next_off = r_add(byte_off, &r_const_i64(1));
            let hi = wrote_elem_at(facts, wrote, run_name, &next_off, n - 1)?;
            Some(r_add(&b0, &r_scale(&Int::from(256u32), &hi)))
        }
    }
}

/// Does `st` hold any specification call value (scalar or sequence) that `filled_bytes` can match via `expand_eq`?
pub fn has_seq_held(st: &SymState) -> bool {
    !held_values(st).is_empty()
}

/// Verify `count` consecutive elements (each `elem_bytes` little-endian bytes) of `run_name`
/// starting at element index `start` against the body `body` of an `(each body x_var 0 hi)` definition.
pub fn filled_bytes(
    ctx: &FnCtx<'_>,
    run_name: &str,
    params: &[String],
    vs: &[SpecVal],
    x_var: &str,
    body: &SExpr,
    start: &Row,
    elem_bytes: usize,
    use_spec: bool,
    count: usize,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for k_step in 0..count {
        let here = r_add(start, &r_const_u64(k_step as u64));
        let byte_off = if elem_bytes == 1 {
            here.clone()
        } else {
            r_scale(&Int::from(elem_bytes as u64), &here)
        };
        let Some(b_val) = wrote_elem_at(&st.facts, &st.wrote, run_name, &byte_off, elem_bytes) else {
            return Err(format!("filled bytes: byte at offset +{k_step} not known written"));
        };
        let mut benv: HashMap<String, SpecVal> =
            params.iter().cloned().zip(vs.iter().cloned()).collect();
        benv.insert(x_var.to_string(), SpecVal::Row(here));
        let (raw_v, raw_hi) = eval_sexpr_mode(ctx, body, &benv, st, Some(stream), false)?;
        match raw_v {
            SpecVal::Row(ev_row) => {
                entail_eq(&st.facts, &ev_row, &b_val, stream)?;
            }
            SpecVal::Call(f_nm, cargs) => {
                if use_spec {
                    expand_eq(ctx, &SpecVal::Call(f_nm, cargs), &SpecVal::Row(b_val), st, stream)?;
                } else {
                    let ev_row = as_num_with(
                        ctx,
                        SpecVal::Call(f_nm, cargs),
                        raw_hi,
                        &benv,
                        st,
                        Some(stream),
                        64,
                        false,
                    )?;
                    entail_eq(&st.facts, &ev_row, &b_val, stream)?;
                }
            }
            _ => {
                return Err("a number is expected (or a use of a definition whose value is held)".to_string());
            }
        }
    }
    Ok(())
}

fn eval_place_wrote_args<'a>(
    ctx: &'a FnCtx<'a>,
    pw: &'a crate::parser::PlaceWrote,
    penv: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(usize, Row, &'a str, Vec<SpecVal>), String> {
    let Some(&out_len) = ctx.out_len.get(&pw.run_name) else {
        return Err(format!("place wrote names unknown out buffer `{}`", pw.run_name));
    };
    let lo_val = eval_sexpr_num(ctx, &pw.lo_expr, penv, st, Some(stream))?;
    let err_msg = "a place says what is written by what is no list made thing by thing from 0 on";
    let (f_res, vs) = resolve_each_call(ctx, err_msg, DEEP, penv, st, &pw.f_name, &pw.arg_exprs, stream)?;
    Ok((out_len, lo_val, f_res, vs))
}

pub fn range_shown(
    ctx: &FnCtx<'_>,
    pl: &Place,
    penv: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let Some(pw) = &pl.wrote else { return Ok(()) };
    let (out_len, lo_val, f_res, vs) = eval_place_wrote_args(ctx, pw, penv, st, stream)?;
    let Some((params, x_var, body, hi, eb)) = each_of_strided(ctx, f_res, vs.len()) else {
        return Err(format!("place wrote `{f_res}` is not an `(each ... 0 hi)` list definition"));
    };
    let Some(byte_len) = hi.checked_mul(eb) else {
        return Err("place wrote exceeds output buffer length".to_string());
    };
    if out_len < byte_len {
        return Err("place wrote exceeds output buffer length".to_string());
    }
    entail(&st.facts, &lo_val, stream)?;
    let base = match &st.range {
        Some(rg)
            if rg.run_name == pw.run_name
                && rg.f_name == f_res
                && rg.args == vs
                && rg.from_start == pw.from_start
                && rg.elem_bytes == eb =>
        {
            rg.lo_row.clone()
        }
        _ => r_const_u64(if pw.from_start { 0 } else { hi as u64 }),
    };
    let diff = if pw.from_start {
        r_sub(&lo_val, &base)
    } else {
        r_sub(&base, &lo_val)
    };
    let Some(k) = st.facts.const_of(&diff) else {
        return Err("place wrote step is not a constant in 0..64".to_string());
    };
    if k.is_negative() || k > Int::from(64) {
        return Err("place wrote step is not a constant in 0..64".to_string());
    }
    let count = k.to_usize().unwrap();
    let start = if pw.from_start { base } else { lo_val };
    filled_bytes(ctx, &pw.run_name, params, &vs, x_var, body, &start, eb, false, count, st, stream)
}

pub fn suppose_range(
    ctx: &FnCtx<'_>,
    pl: &Place,
    penv: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let Some(pw) = &pl.wrote else { return Ok(()) };
    let (_, lo_val, f_res, vs) = eval_place_wrote_args(ctx, pw, penv, st, stream)?;
    if ctx.mut_run_for(&pw.run_name).is_some() {
        return Err("a place `wrote` range on a byte-mode mutable run: not here yet".to_string());
    }
    let Some((_, _, _, _, eb)) = each_of_strided(ctx, f_res, vs.len()) else {
        return Err(format!("place wrote `{f_res}` is not an `(each ... 0 hi)` list definition"));
    };
    st.range = Some(RangeState {
        run_name: pw.run_name.clone(),
        lo_row: lo_val,
        f_name: f_res.to_string(),
        args: vs,
        from_start: pw.from_start,
        elem_bytes: eb,
        bounds: Vec::new(),
    });
    Ok(())
}

fn peel_puts(mv: &SpecVal) -> (SpecVal, Vec<(Row, Row)>) {
    let mut cur = mv;
    let mut puts = Vec::new();
    while let SpecVal::Put(base, o, v, _) = cur {
        puts.push((o.clone(), v.clone()));
        cur = base;
    }
    (cur.clone(), puts)
}

fn find_mut_call_in(
    facts: &FactList,
    f: &str,
    args: &[SpecVal],
    act: &SpecVal,
) -> Option<SpecVal> {
    match act {
        SpecVal::MutCall(_, f2, vs2) => {
            if f2 == f && mut_args_plain_eq(facts, vs2, args) {
                Some(act.clone())
            } else {
                for v in vs2 {
                    if let Some(found) = find_mut_call_in(facts, f, args, v) {
                        return Some(found);
                    }
                }
                None
            }
        }
        SpecVal::Put(base, _, _, _) => find_mut_call_in(facts, f, args, base),
        _ => None,
    }
}

fn eval_mut_arg(
    ctx: &FnCtx<'_>,
    _n: usize,
    act_base: &SpecVal,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    raw: SpecVal,
    hi: Option<Int>,
    stream: &mut ProofStream<'_>,
) -> Result<SpecVal, String> {
    match raw {
        SpecVal::Call(ref f, ref args) => {
            if let Some(found) = find_mut_call_in(&st.facts, f, args, act_base) {
                return Ok(found);
            }
            let r = as_num_with(ctx, raw, hi, env, st, Some(stream), 64, false)?;
            Ok(SpecVal::Row(r))
        }
        other => Ok(other),
    }
}

fn eval_mut_arg_list(
    ctx: &FnCtx<'_>,
    n: usize,
    act_base: &SpecVal,
    arg_exprs: &[SExpr],
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<Vec<SpecVal>, String> {
    let mut out = Vec::with_capacity(arg_exprs.len());
    for a in arg_exprs {
        let (raw, hi) = eval_sexpr_mode(ctx, a, env, st, Some(stream), false)?;
        let v = eval_mut_arg(ctx, n, act_base, env, st, raw, hi, stream)?;
        out.push(v);
    }
    Ok(out)
}

fn eval_mut_spec(
    ctx: &FnCtx<'_>,
    n: usize,
    act_base: &SpecVal,
    fuel: usize,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    e: &SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<SpecVal, String> {
    if fuel == 0 {
        return Err("mutable byte-list specification exceeded expansion depth".to_string());
    }
    let Some(items) = e.as_list() else {
        return Err("an `ensures` on a mutable run expects `old(...)`, `with`, `let`, `if`, or a definition call".to_string());
    };
    let Some(tag) = items.first().and_then(|x| x.as_atom()) else {
        return Err("an `ensures` on a mutable run expects `old(...)`, `with`, `let`, `if`, or a definition call".to_string());
    };
    match tag {
        "name" if items.len() == 2 => {
            let x = items[1].as_atom().ok_or("malformed name")?;
            let Some(v) = env.get(x) else {
                return Err(format!("the name {x} stands for nothing here"));
            };
            if ctx.mut_val_len(v) == Some(n) {
                Ok(v.clone())
            } else {
                Err("an `ensures` on a mutable run expects a byte list of the run's length".to_string())
            }
        }
        "let" if items.len() == 4 => {
            let x = items[1].as_atom().ok_or("malformed let name")?;
            let (raw_v, hi) = eval_sexpr_mode(ctx, &items[2], env, st, Some(stream), false)?;
            let bound_v = eval_mut_arg(ctx, n, act_base, env, st, raw_v, hi, stream)?;
            let mut inner = env.clone();
            inner.insert(x.to_string(), bound_v);
            eval_mut_spec(ctx, n, act_base, fuel - 1, &inner, st, &items[3], stream)
        }
        "ifx" if items.len() == 4 => match eval_cond_val_mode(ctx, &items[1], env, st, stream, false)? {
            CondVal::Bool(t) => eval_mut_spec(
                ctx,
                n,
                act_base,
                fuel - 1,
                env,
                st,
                if t { &items[2] } else { &items[3] },
                stream,
            ),
            CondVal::Bit(r) => {
                let lt = is_below(&st.facts, &r, &r_const_i64(1), stream)?;
                eval_mut_spec(
                    ctx,
                    n,
                    act_base,
                    fuel - 1,
                    env,
                    st,
                    if lt { &items[3] } else { &items[2] },
                    stream,
                )
            }
        },
        "with" if items.len() >= 2 => {
            let base = eval_mut_spec(ctx, n, act_base, fuel - 1, env, st, &items[1], stream)?;
            let ps = eval_arguments(ctx, &items[2..], env, st, Some(stream))?;
            apply_puts(&st.facts, n, base, &ps, stream)
        }
        "call" if items.len() >= 2 => {
            let f = items[1].as_atom().ok_or("malformed call name")?;
            if f == "len" || is_wown(f) {
                return Err("an `ensures` on a mutable run expects a byte list".to_string());
            }
            let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
            let vs = eval_mut_arg_list(ctx, n, act_base, &items[2..], env, st, stream)?;
            if def.params.len() != vs.len() {
                return Err(format!("{f} takes another number of things"));
            }
            if let SpecVal::MutCall(n2, f2, vs2) = act_base {
                if *n2 == n && f2 == f && vs2.len() == vs.len() {
                    if mut_args_plain_eq(&st.facts, vs2, &vs) {
                        return Ok(act_base.clone());
                    }
                    if !mut_args_plain_neq(&st.facts, vs2, &vs) {
                        match stream.pop()? {
                            ProofItem::Tag(ref tnm, 0) if tnm == "held" => {
                                mut_args_eq(&st.facts, vs2, &vs, stream)?;
                                return Ok(act_base.clone());
                            }
                            ProofItem::Tag(ref tnm, 0) if tnm == "open" => {}
                            _ => {
                                return Err(
                                    "expected `held` or `open` for a mutable byte-list call"
                                        .to_string(),
                                );
                            }
                        }
                    }
                }
            }
            let inner: HashMap<String, SpecVal> = def.params.iter().cloned().zip(vs).collect();
            eval_mut_spec(ctx, n, act_base, fuel - 1, &inner, st, &def.body, stream)
        }
        _ => Err("an `ensures` on a mutable run expects `old(...)`, `with`, `let`, `if`, or a definition call".to_string()),
    }
}

pub fn eval_place_mut(
    ctx: &FnCtx<'_>,
    n: usize,
    allow_call: bool,
    fuel: usize,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    e: &SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<SpecVal, String> {
    if fuel == 0 {
        return Err("mutable byte-list place invariant exceeded expansion depth".to_string());
    }
    let Some(items) = e.as_list() else {
        return Err("a place `mut` clause expects `old(...)`, `with`, `let`, `if`, or a definition call".to_string());
    };
    let Some(tag) = items.first().and_then(|x| x.as_atom()) else {
        return Err("a place `mut` clause expects `old(...)`, `with`, `let`, `if`, or a definition call".to_string());
    };
    match tag {
        "name" if items.len() == 2 => {
            let x = items[1].as_atom().ok_or("malformed name")?;
            let Some(v) = env.get(x) else {
                return Err(format!("the name {x} stands for nothing here"));
            };
            if ctx.mut_val_len(v) == Some(n) {
                Ok(v.clone())
            } else {
                Err("a place `mut` clause expects a byte list of the run's length".to_string())
            }
        }
        "let" if items.len() == 4 => {
            let x = items[1].as_atom().ok_or("malformed let name")?;
            let (raw_v, hi) = eval_sexpr_mode(ctx, &items[2], env, st, Some(stream), false)?;
            let bound_v = match raw_v {
                SpecVal::Call(_, _) => {
                    SpecVal::Row(as_num_with(ctx, raw_v, hi, env, st, Some(stream), 64, false)?)
                }
                other => other,
            };
            let mut inner = env.clone();
            inner.insert(x.to_string(), bound_v);
            eval_place_mut(ctx, n, allow_call, fuel - 1, &inner, st, &items[3], stream)
        }
        "ifx" if items.len() == 4 => match eval_cond_val_mode(ctx, &items[1], env, st, stream, false)? {
            CondVal::Bool(t) => eval_place_mut(
                ctx,
                n,
                allow_call,
                fuel - 1,
                env,
                st,
                if t { &items[2] } else { &items[3] },
                stream,
            ),
            CondVal::Bit(r) => {
                let lt = is_below(&st.facts, &r, &r_const_i64(1), stream)?;
                eval_place_mut(
                    ctx,
                    n,
                    allow_call,
                    fuel - 1,
                    env,
                    st,
                    if lt { &items[3] } else { &items[2] },
                    stream,
                )
            }
        },
        "with" if items.len() >= 2 => {
            let base = eval_place_mut(ctx, n, false, fuel - 1, env, st, &items[1], stream)?;
            let ps = eval_arguments(ctx, &items[2..], env, st, Some(stream))?;
            apply_puts(&st.facts, n, base, &ps, stream)
        }
        "call" if items.len() >= 2 => {
            if !allow_call {
                return Err("a place `mut` clause may not nest a definition call inside `with`".to_string());
            }
            let f = items[1].as_atom().ok_or("malformed call name")?;
            if f == "len" || is_wown(f) {
                return Err("a place `mut` clause expects a byte list".to_string());
            }
            let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
            let vs = eval_arguments(ctx, &items[2..], env, st, Some(stream))?;
            if def.params.len() != vs.len() {
                return Err(format!("{f} takes another number of things"));
            }
            Ok(SpecVal::MutCall(n, f.to_string(), vs))
        }
        _ => Err("a place `mut` clause expects `old(...)`, `with`, `let`, `if`, or a definition call".to_string()),
    }
}

fn no_dup_mut_runs(clauses: &[(String, SExpr, bool)]) -> bool {
    let mut seen = HashSet::new();
    clauses.iter().all(|(nm, _, _)| seen.insert(nm.as_str()))
}

pub fn mut_shown(
    ctx: &FnCtx<'_>,
    kind: &str,
    pl: &Place,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if !no_dup_mut_runs(&pl.muts) {
        return Err(format!("at the {kind} {} a mutable run appears twice in `mut` clauses", pl.pc));
    }
    for (run_nm, expr, quiet) in &pl.muts {
        let Some((w, n)) = ctx.mut_run_for(run_nm) else {
            return Err(format!("at the {kind} {} run {run_nm} is not a byte-mode mutable run", pl.pc));
        };
        let Some((mv_act, bc_act)) = st.muts.get(&MutKey::Out(w)).cloned() else {
            return Err(format!("at the {kind} {} mutable run {run_nm} is not available here", pl.pc));
        };
        if *quiet && !mut_all_clean(bc_act, &mv_act) {
            return Err(format!(
                "at the {kind} {} mutable run {run_nm} may depend on values kept out of the trace",
                pl.pc
            ));
        }
        let (act_base, _) = peel_puts(&mv_act);
        let mv_spec = eval_mut_spec(ctx, n, &act_base, 200, env, st, expr, stream)?;
        mut_eq(ctx, st, &mv_act, &mv_spec, stream)?;
    }
    Ok(())
}

pub fn suppose_mut(
    ctx: &FnCtx<'_>,
    pl: &Place,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if !no_dup_mut_runs(&pl.muts) {
        return Err(format!("at the place {} a mutable run appears twice in `mut` clauses", pl.pc));
    }
    for (run_nm, expr, quiet) in &pl.muts {
        let Some((w, n)) = ctx.mut_run_for(run_nm) else {
            return Err(format!("at the place {} run {run_nm} is not a byte-mode mutable run", pl.pc));
        };
        let mv = eval_place_mut(ctx, n, true, 200, env, st, expr, stream)?;
        st.muts.insert(MutKey::Out(w), (set_mut_put_clean(*quiet, &mv), *quiet));
    }
    Ok(())
}

fn mut_linear_match(facts: &FactList, ps1: &[(Row, Row)], ps2: &[(Row, Row)]) -> bool {
    if ps1.len() != ps2.len() {
        return false;
    }
    ps1.iter().zip(ps2.iter()).all(|((o1, _), (o2, _))| {
        facts.plain(&r_sub(o1, o2)) && facts.plain(&r_sub(o2, o1))
    })
}

fn mut_eq(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    mv1: &SpecVal,
    mv2: &SpecVal,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let (b1, ps1) = peel_puts(mv1);
    let (b2, ps2) = peel_puts(mv2);
    if b1 != b2 {
        return Err("mutable byte run postcondition does not share the same entry run base".to_string());
    }
    if mut_linear_match(&st.facts, &ps1, &ps2) {
        for ((_, v1), (_, v2)) in ps1.iter().zip(ps2.iter()) {
            entail(&st.facts, &r_sub(v1, v2), stream)?;
            entail(&st.facts, &r_sub(v2, v1), stream)?;
        }
        return Ok(());
    }
    let mut touched: Vec<Row> = Vec::with_capacity(ps1.len() + ps2.len());
    for (p, _) in &ps1 {
        touched.push(p.clone());
    }
    for (p, _) in &ps2 {
        touched.push(p.clone());
    }
    for p in touched {
        let v1 = read_mut_byte(ctx, st, mv1, &p, stream)?;
        let v2 = read_mut_byte(ctx, st, mv2, &p, stream)?;
        entail(&st.facts, &r_sub(&v1, &v2), stream)?;
        entail(&st.facts, &r_sub(&v2, &v1), stream)?;
    }
    Ok(())
}

pub fn check_ensure_mut(
    ctx: &FnCtx<'_>,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    w: usize,
    n: usize,
    lo_e: &SExpr,
    hi_e: &SExpr,
    val_e: &SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    if !sexpr_is_num(lo_e, 0) || !sexpr_is_num(hi_e, n) {
        return Err("partial-range `ensures` on a mutable byte run: not here yet".to_string());
    }
    let Some((mv_act, _)) = st.muts.get(&MutKey::Out(w)).cloned() else {
        return Err("mutable byte run state is not available at return".to_string());
    };
    let (act_base, _) = peel_puts(&mv_act);
    let mv_spec = eval_mut_spec(ctx, n, &act_base, 200, env, st, val_e, stream)?;
    mut_eq(ctx, st, &mv_act, &mv_spec, stream)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reader_requires_the_exact_little_endian_expression() {
        let formals = [String::from("p"), String::from("i")];
        let read = "(bin + (index (name p) (name i)) (bin * (num 256) (index (name p) (bin + (name i) (num 1)))))";
        let matches = |s: &str, n| le_reader(&formals, &crate::parser::parse_sexpr(s).unwrap(), n);
        assert!(matches(read, 2));
        assert!(!matches(read, 4));
        for (old, new) in [("256", "257"), ("num 1", "num 0"), ("name p", "name i"), ("bin +", "bin -")] {
            assert!(!matches(&read.replacen(old, new, 1), 2));
        }
        let shadow = crate::parser::parse_sexpr(&read.replace("name i", "name p")).unwrap();
        assert!(!le_reader(&["p".into(), "p".into()], &shadow, 2));
    }

    #[test]
    fn best_same_pair_is_symmetric_and_prefers_compatible_literals() {
        // Simulates `zhl_cnt_w(..., (i+4)/4, 0, 0)` vs held `zhl_cnt_w(..., w, 256, count)`
        // where `zhl_cnt_w(..., w, 0, 0)` is reachable from the held call.
        let v_a = SpecVal::Row(r_var(1));
        let v_b = SpecVal::Row(r_var(2));
        let v_cnt = SpecVal::Row(r_var(3));
        let c_target = SpecVal::Call(
            "cnt".to_string(),
            vec![v_a.clone(), SpecVal::Row(r_const_i64(0)), SpecVal::Row(r_const_i64(0))],
        );
        let c_held_bad = SpecVal::Call(
            "cnt".to_string(),
            vec![v_a.clone(), SpecVal::Row(r_const_i64(256)), v_cnt.clone()],
        );
        let c_held_good = SpecVal::Call(
            "cnt".to_string(),
            vec![v_b.clone(), SpecVal::Row(r_const_i64(0)), SpecVal::Row(r_const_i64(0))],
        );
        // Even though `c_held_bad` shares `v_a`, `0 != 256` makes it incompatible (`args_could_match = false`),
        // so `best_same_pair` must pick `(c_target, c_held_good)` in both argument directions.
        let r1 = vec![c_target.clone()];
        let r2 = vec![c_held_bad.clone(), c_held_good.clone()];
        let (a1, b1) = best_same_pair(&r1, &r2).expect("forward pair");
        assert_eq!(b1[0], v_b);
        assert_eq!(b1[1], SpecVal::Row(r_const_i64(0)));
        assert_eq!(a1[0], v_a);
        let (a2, b2) = best_same_pair(&r2, &r1).expect("reverse pair");
        assert_eq!(a2[0], v_b);
        assert_eq!(b2[0], v_a);

        // On an exact tie among compatible pairs, direct `(r1[0], r2[0])` wins.
        let c_step = SpecVal::Call(
            "cnt".to_string(),
            vec![v_cnt.clone(), SpecVal::Row(r_const_i64(0)), SpecVal::Row(r_const_i64(0))],
        );
        let r_tie = vec![c_held_good.clone(), c_step];
        let (_, chosen) = best_same_pair(&r1, &r_tie).expect("tie pair");
        assert_eq!(chosen[0], v_b);
    }
}
