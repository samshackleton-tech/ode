//! Linear entailment, specification S-expression evaluation, word-level evaluation (`weval`),
//! records, value arrays, and loop/place invariant assertions for `accord-verify-rust`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    div_exact_pos, div_floor_pos, mask_span, parse_int, pow2, r_add, r_const, r_const_i64,
    r_const_u64, r_has_high, r_high, r_neg, r_prim_neq, r_refutes_rows_in, r_scale, r_scale_i64,
    r_sub, r_tighten, r_var, r_var_idx, r_word, rem_floor_pos, rem_u64_pos, wrap_by, FactList, Int, Row, M64_U64,
    W32_U64,
};
use crate::lists::{comes_to, in_order, indexed, is_written, thing_by_thing, Each};
use crate::memory::{base_at, number, part_of, read_made, value_at_bytes, Area, Says};
use crate::accord_read::parts;
use crate::parser::{DefDecl, ProofItem, ProofStream, SExpr};
use crate::state::{
    sexpr_num, Choice, FlatKey, FnCtx, KnownBinOp, Made, RegionLen, SpecVal, SymState, WVal,
};
use crate::step::{
    and_bit_known, in_range_fast, is_bit, known_bin, known_bin_eq, or_bit_known, product_ceiling, sym_and_scalar, sym_mul64_known,
    sym_or_scalar, sym_xor_known, turned, val_of_term,
};
use crate::word::{WordBinOp, WordNode, WordShiftOp, WordSum, WordTab};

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

pub fn r_same_row(facts: &FactList, a: &Row, b: &Row) -> bool {
    if a == b {
        return true;
    }
    facts.plain(&r_sub(a, b)) && facts.plain(&r_sub(b, a))
}

/// Is it an unknown that is known to be a word? (`Core.isWord32`)
pub fn is_word32(st: &SymState, r: &Row) -> bool {
    r_var_idx(r).is_some_and(|v| st.word32_vars.contains(&v))
}

/// A number known at once to be no less than zero: a word, or one of which a fact says it. (`Core.knownNonneg`)
pub fn known_nonneg(st: &SymState, r: &Row) -> bool {
    is_word32(st, r) || st.facts.plain(r)
}

pub fn is_word32_row(st: &SymState, row: &Row) -> bool {
    if row.v.is_empty() {
        return !row.c.is_negative() && row.c < Int::from(W32_U64);
    }
    if is_word32(st, row) {
        return true;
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
    if nonneg {
        let (q0, r0) = split_terms(x, m);
        if let Some((q, r)) = cut_span(&r0, m, st) {
            return (r_add(&q0, &q), r);
        }
    }
    if let Some(hit) = st.divided(x, m) {
        return hit;
    }
    let key = (x.clone(), m.clone());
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
    if nonneg {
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
    if let Some(n) = (1..=32).find(|n| *m == Int::from(1u64 << n)) {
        st.made.insert(q_idx, Made::Shr(x.clone(), n));
        st.made.insert(r_idx, Made::Low(x.clone(), n));
    }
    if rem_u64_pos(m, W32_U64) == 0 {
        st.known_div_rem.insert(r_idx, x.clone());
    }
    (q, rem)
}

/// 64-bit right rotation of a value known in `[0, 2^64)` by `k <= 64`. (`Core.symRor64`)
pub fn sym_ror64(x: &Row, k: u32, st: &mut SymState) -> Row {
    if k == 0 || k == 64 {
        return x.clone();
    }
    let (q, rem) = quot_rem(x, &pow2(k), st, true);
    let out = r_add(&q, &r_scale(&pow2(64 - k), &rem));
    let hi = r_sub(&r_const_u64(M64_U64), &out);
    if !st.facts.plain(&out) {
        st.facts.push(out.clone());
    }
    if !st.facts.plain(&hi) {
        st.facts.push(hi);
    }
    out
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
    let (g, x, m) = wrap_by(x, m);
    r_scale(&g, &quot_rem(&x, &m, st, true).1)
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

fn valid_width(w: usize) -> bool {
    matches!(w, 1 | 2 | 4 | 8)
}

fn span_pow256(w: usize) -> Int {
    match w {
        1 => pow2(8),
        2 => pow2(16),
        4 => pow2(32),
        8 => pow2(64),
        _ => Int::one(),
    }
}

fn split_tag_width(tag: &str) -> Option<usize> {
    match tag {
        "split1" => Some(1),
        "split2" => Some(2),
        "split4" => Some(4),
        _ => None,
    }
}

fn lookup_span(facts: &FactList, src: &SpecVal, o: &Row, w: usize, spans: &[(usize, SpecVal, Row, usize)]) -> Option<usize> {
    let find = |at: &dyn Fn(&Row) -> bool| spans.iter().find(|(_, src2, o2, w2)| *w2 == w && at(o2) && src2 == src).map(|s| s.0);
    // (the very same place first: no fact is asked for that; and two places that are numbers are no one place else)
    let apart = |o2: &Row| number(o).is_some() && number(o2).is_some();
    find(&|o2| o2 == o).or_else(|| find(&|o2| !apart(o2) && row_plain_eq(facts, o, o2)))
}

fn lookup_span_var(v: usize, src: &SpecVal, w: usize, spans: &[(usize, SpecVal, Row, usize)]) -> Option<Row> {
    for (v2, src2, o2, w2) in spans {
        if *v2 == v && src2 == src && *w2 == w {
            return Some(o2.clone());
        }
    }
    None
}

fn find_span_var(v: usize, spans: &[(usize, SpecVal, Row, usize)]) -> Option<(SpecVal, Row, usize)> {
    for (v2, src2, o2, w2) in spans {
        if *v2 == v {
            return Some((src2.clone(), o2.clone(), *w2));
        }
    }
    None
}

/// The unknown for the `w` bytes of `src` at `o`: the one of a read before at the same place, as is plain, or a new one. (`Core.Sym.span`)
pub(crate) fn span(st: &mut SymState, src: &SpecVal, o: &Row, w: usize) -> usize {
    if let Some(v) = lookup_span(&st.facts, src, o, w, &st.spans) {
        return v;
    }
    let v = st.nvars;
    st.nvars += 1;
    st.spans.insert(0, (v, src.clone(), o.clone(), w));
    st.facts.push(r_sub(&r_const(span_pow256(w) - Int::one()), &r_var(v)));
    st.facts.push(r_var(v));
    v
}

/// What the state has for the `w` bytes of `src` at `o`: the unknown they were read as, or else the sum of what it has for the two halves.
/// (`Core.Sym.readBefore`)
pub(crate) fn read_before(st: &SymState, src: &SpecVal, o: &Row, w: usize) -> Option<Row> {
    if let Some(v) = lookup_span(&st.facts, src, o, w, &st.spans) {
        return Some(r_var(v));
    }
    let h = w / 2;
    if h == 0 {
        return None;
    }
    let lo = read_before(st, src, o, h)?;
    let hi = read_before(st, src, &r_add(o, &r_const_u64(h as u64)), h)?;
    Some(r_add(&lo, &r_scale(&span_pow256(h), &hi)))
}

/// The `n` spans of width `w` that follow one another from `o` on, as one number, the lowest first. (`Core.Sym.spanSum`)
fn span_sum(st: &mut SymState, src: &SpecVal, o: &Row, w: usize, n: usize) -> Row {
    let read = (0..n).map(|j| span(st, src, &r_add(o, &r_const_u64((j * w) as u64)), w)).collect::<Vec<_>>();
    read.iter().rev().fold(r_const_i64(0), |hi, v| r_add(&r_var(*v), &r_scale(&span_pow256(w), &hi)))
}

impl SymState {
    /// Is the number one unknown that was read? (`Core.Sym.loaded`)
    fn loaded(&self, x: &Row) -> bool {
        r_var_idx(x).is_some_and(|v| self.spans.iter().any(|(v2, ..)| *v2 == v))
    }

    /// The quotient and the remainder, where the state knows them: the oldest such pair. A word that was read and the sum of its parts are
    /// one number, where the facts say so. (`Core.divided`)
    pub fn divided(&self, x: &Row, m: &Int) -> Option<(Row, Row)> {
        if let Some(hit) = self.div_cache.get(&(x.clone(), m.clone())) {
            return Some(hit.clone());
        }
        let read = self.loaded(x);
        let same = self.div_cache.iter().filter(|((x2, m2), _)| m2 == m && (read || self.loaded(x2)) && row_plain_eq(&self.facts, x2, x));
        same.map(|(_, hit)| hit).min_by_key(|(q, _)| r_var_idx(q)).cloned()
    }
}

/// A sum of `n` numbers that the facts plainly say is a word that was read, by `n` parts as wide as one another, is that word:
/// `b[o] + 256 * b[o + 1]` is `b.u16(o)`. (`Core.Sym.whole`)
fn whole(st: &SymState, r: Row) -> Row {
    let n = r.v.len();
    if n < 2 || !r.c.is_zero() {
        return r;
    }
    let top = r.v.iter().map(|(_, k)| k).max().unwrap();
    let word = st.spans.iter().find(|(v, _, _, w)| w % n == 0 && *top == pow2(8 * (w - w / n) as u32) && row_plain_eq(&st.facts, &r_var(*v), &r));
    word.map_or(r, |(v, ..)| r_var(*v))
}

/// A field of a loaded word is a narrower read of the same bytes: of a word `x` that was read whole and is cut inside at `m = 256^k`, the
/// quotient and the remainder by `m`, as wide as the cut allows, or byte by byte where its first byte was read alone. (`Core.Sym.cut`)
pub fn cut_span(x: &Row, m: &Int, st: &mut SymState) -> Option<(Row, Row)> {
    let (src, o, w) = find_span_var(r_var_idx(x)?, &st.spans)?;
    let k = (1..w).find(|k| *m == pow2(8 * *k as u32))?;
    let bytes = k % 2 == 1 || lookup_span(&st.facts, &src, &o, 1, &st.spans).is_some();
    let part = if bytes { 1 } else if k % 4 == 2 { 2 } else { 4 };
    let lo = span_sum(st, &src, &o, part, k / part);
    let hi = span_sum(st, &src, &r_add(&o, &r_const_u64(k as u64)), part, (w - k) / part);
    let same = r_sub(x, &r_add(&lo, &r_scale(m, &hi)));
    if !(st.facts.plain(&same) && st.facts.plain(&r_scale_i64(-1, &same))) {
        st.facts.push(r_scale_i64(-1, &same));
        st.facts.push(same);
    }
    Some((hi, lo))
}

/// That unknown, where the proof may also say which read before was at the same place. (`Core.takeSpan`)
fn take_span(st: &mut SymState, src: &SpecVal, o: &Row, w: usize, stream: &mut ProofStream<'_>) -> Result<usize, String> {
    if let Some(v) = lookup_span(&st.facts, src, o, w, &st.spans) {
        return Ok(v);
    }
    match stream.peek() {
        Some(ProofItem::Tag(tag, _)) if tag == "newbyte" => {
            stream.pos += 1;
        }
        Some(ProofItem::Tag(tag, want_v)) if tag == "samebyte" => {
            let want_v = *want_v;
            stream.pos += 1;
            let Some(o2) = lookup_span_var(want_v, src, w, &st.spans) else {
                return Err(format!("a same-byte step names an unknown that is not a byte of this run (v{want_v})"));
            };
            entail(&st.facts, &r_sub(o, &o2), stream)?;
            entail(&st.facts, &r_sub(&o2, o), stream)?;
            return Ok(want_v);
        }
        _ => {}
    }
    Ok(span(st, src, o, w))
}

/// The `k` spans of width `w_sub` that follow one another from `o` on, as one number, the lowest first.
fn span_parts(
    st: &mut SymState,
    src: &SpecVal,
    o: &Row,
    w_sub: usize,
    k: usize,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    if k == 0 {
        return Ok(r_const_i64(0));
    }
    let v = take_span(st, src, o, w_sub, stream)?;
    let hi = span_parts(st, src, &r_add(o, &r_const_u64(w_sub as u64)), w_sub, k - 1, stream)?;
    Ok(r_add(&r_var(v), &r_scale(&span_pow256(w_sub), &hi)))
}

/// The word `v` is the sum of its parts of width `w_sub`, each read before or new: known from then on. (`Core.applySpanSplit`)
fn apply_span_split(st: &mut SymState, src: &SpecVal, v: usize, w_sub: usize, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let Some((o, w)) = find_span_var(v, &st.spans).and_then(|(s, o, w)| (s == *src && w_sub < w && w % w_sub == 0).then_some((o, w))) else {
        return Err("a span-split step names an unknown that cannot be partitioned here".to_string());
    };
    let sum = span_parts(st, src, &o, w_sub, w / w_sub, stream)?;
    let vr = r_var(v);
    st.facts.push(r_sub(&sum, &vr));
    st.facts.push(r_sub(&vr, &sum));
    Ok(())
}

/// May another read of `src` share some of the `w` bytes at `o`, and not be a read of all of the same? (`Core.hasSplitCandidate`)
fn has_split_candidate(facts: &FactList, src: &SpecVal, o: &Row, w: usize, spans: &[(usize, SpecVal, Row, usize)]) -> bool {
    let shifted = |o2: &Row| {
        let d = r_sub(o, o2);
        d.v.is_empty() && !d.c.is_zero()
    };
    spans.iter().any(|(_, src2, o2, w2)| {
        src2 == src
            && (*w2 != w || shifted(o2))
            && !facts.plain(&r_sub(o2, &r_add(o, &r_const_u64(w as u64))))
            && !facts.plain(&r_sub(o, &r_add(o2, &r_const_u64(*w2 as u64))))
    })
}

/// So many of those as the proof says here, up to one that names the read itself (`0`): how wide the parts are of which that is the sum (0: of
/// none that the proof names). The proof is asked only where another read of the source may share a byte with this one. (`Core.popSpanSplits`)
fn pop_span_splits(st: &mut SymState, src: &SpecVal, o: &Row, w: usize, stream: &mut ProofStream<'_>) -> Result<usize, String> {
    if !has_split_candidate(&st.facts, src, o, w, &st.spans) {
        return Ok(0);
    }
    for _ in 0..=st.spans.len() {
        let Some(ProofItem::Tag(tag, v)) = stream.peek() else { break };
        let (part, v, stop) = (split_tag_width(tag), *v, tag == "nosplit");
        if part.is_some() || stop {
            stream.pos += 1;
        }
        let Some(part) = part else { break };
        if v == 0 {
            return Ok(part);
        }
        apply_span_split(st, src, v, part, stream)?;
    }
    Ok(0)
}

/// The facts say of each word in this sum that it is one: from 0 to 2^32 - 1. (`Sym.wordBounds`)
fn word_bounds(st: &mut SymState, r: &Row) {
    let top = |v: usize| r_sub(&r_const_u64(W32_U64 - 1), &r_var(v));
    let unsaid = |v: &usize| st.word32_vars.contains(v) && !(st.facts.plain(&r_var(*v)) && st.facts.plain(&top(*v)));
    let words: Vec<usize> = r.v.iter().map(|(v, _)| *v).filter(unsaid).collect();
    for v in words.into_iter().rev() {
        st.facts.push(top(v));
        st.facts.push(r_var(v));
    }
}

fn add_plain(facts: &mut FactList, r: Row) {
    if !facts.plain(&r) {
        facts.push(r);
    }
}

/// The `w` bytes (1, 2, 4 or 8) from `o` on, as a number, the lowest first, of a source that does not change, `len_row` bytes long. What was read before is
/// known, and so is that it lies in the source; else that is shown (or taken as known where `assumed` holds), and they are a new unknown, and the sum of its
/// parts, where the proof says so. (`Core.readBaseSpan`)
pub fn read_base_span(
    st: &mut SymState,
    src: &SpecVal,
    len_row: &Row,
    o: &Row,
    w: usize,
    assumed: bool,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    if !valid_width(w) {
        return Err("a read of a run of bytes that is not one, two, four or eight bytes: not here yet".to_string());
    }
    // (what was read before lies in the source)
    if let Some(r) = read_before(st, src, o, w) {
        word_bounds(st, &r);
        return Ok(r);
    }
    let g = r_sub(len_row, &r_add(o, &r_const_u64(w as u64)));
    if assumed {
        add_plain(&mut st.facts, o.clone());
        add_plain(&mut st.facts, g);
    } else {
        entail(&st.facts, o, stream)?;
        entail(&st.facts, &g, stream)?;
    }
    let part = pop_span_splits(st, src, o, w, stream)?;
    if let Some(r) = read_before(st, src, o, w) {
        return Ok(r);
    }
    let v = take_span(st, src, o, w, stream)?;
    if valid_width(part) {
        apply_span_split(st, src, v, part, stream)?;
    }
    Ok(r_var(v))
}

pub fn read_buf_span(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    buf: &str,
    o: &Row,
    w: usize,
    assumed: bool,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    let len = ctx.buf_len.get(buf).ok_or("no such run of bytes")?;
    read_base_span(st, &SpecVal::Buf(buf.to_string()), len, o, w, assumed, stream)
}

pub fn read_in_run_span(
    ctx: &FnCtx<'_>,
    st: &mut SymState,
    k: usize,
    o: &Row,
    w: usize,
    assumed: bool,
    stream: &mut ProofStream<'_>,
) -> Result<Row, String> {
    let len = ctx.outs_list.get(k).ok_or("no such mutable run of bytes")?.len;
    read_base_span(st, &SpecVal::InRun(k), &len.row(), o, w, assumed, stream)
}

pub(crate) fn row_plain_eq(facts: &FactList, a: &Row, b: &Row) -> bool {
    a == b || (facts.plain(&r_sub(a, b)) && facts.plain(&r_sub(b, a)))
}

fn mut_arg_plain_eq(facts: &FactList, a: &SpecVal, b: &SpecVal) -> bool {
    match (a, b) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => row_plain_eq(facts, r1, r2),
        (SpecVal::Slice(b1, o1, l1), SpecVal::Slice(b2, o2, l2)) => {
            b1 == b2 && row_plain_eq(facts, o1, o2) && row_plain_eq(facts, l1, l2)
        }
        (SpecVal::InSlice(w1, o1, l1), SpecVal::InSlice(w2, o2, l2)) => {
            w1 == w2 && row_plain_eq(facts, o1, o2) && row_plain_eq(facts, l1, l2)
        }
        (SpecVal::MutCall(n1, f1, a1), SpecVal::MutCall(n2, f2, a2)) => {
            n1 == n2 && f1 == f2 && mut_args_plain_eq(facts, a1, a2)
        }
        (SpecVal::Put(b1, o1, v1), SpecVal::Put(b2, o2, v2)) => {
            mut_arg_plain_eq(facts, b1, b2)
                && row_plain_eq(facts, o1, o2)
                && row_plain_eq(facts, v1, v2)
        }
        (SpecVal::Items(l1), SpecVal::Items(l2)) => mut_args_plain_eq(facts, l1, l2),
        (SpecVal::Made(l1), SpecVal::Made(l2)) => l1.same_text(l2) && mut_args_plain_eq(facts, &l1.values(), &l2.values()),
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
        (SpecVal::Bool(b1), SpecVal::Bool(b2)) => b1 != b2,
        (SpecVal::InRun(w1), SpecVal::InRun(w2)) => w1 != w2,
        _ => false,
    }
}

fn mut_args_plain_neq(facts: &FactList, a: &[SpecVal], b: &[SpecVal]) -> bool {
    a.iter()
        .zip(b.iter())
        .any(|(x, y)| mut_arg_plain_neq(facts, x, y))
}

fn mut_arg_eq(facts: &FactList, a: &SpecVal, b: &SpecVal, stream: &mut ProofStream<'_>) -> Result<(), String> {
    match (a, b) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => entail_eq(facts, r1, r2, stream),
        (SpecVal::Slice(b1, o1, l1), SpecVal::Slice(b2, o2, l2)) if b1 == b2 => {
            entail_eq(facts, o1, o2, stream)?;
            entail_eq(facts, l1, l2, stream)
        }
        (SpecVal::InSlice(w1, o1, l1), SpecVal::InSlice(w2, o2, l2)) if w1 == w2 => {
            entail_eq(facts, o1, o2, stream)?;
            entail_eq(facts, l1, l2, stream)
        }
        (SpecVal::MutCall(n1, f1, a1), SpecVal::MutCall(n2, f2, a2)) if n1 == n2 && f1 == f2 => mut_args_eq(facts, a1, a2, stream),
        (SpecVal::Put(b1, o1, v1), SpecVal::Put(b2, o2, v2)) => {
            mut_arg_eq(facts, b1, b2, stream)?;
            entail_eq(facts, o1, o2, stream)?;
            entail_eq(facts, v1, v2, stream)
        }
        (SpecVal::Items(l1), SpecVal::Items(l2)) => mut_args_eq(facts, l1, l2, stream),
        (SpecVal::Made(l1), SpecVal::Made(l2)) if l1.same_text(l2) => mut_args_eq(facts, &l1.values(), &l2.values(), stream),
        _ if a == b => Ok(()),
        _ => Err("mutable byte-list call arguments differ".to_string()),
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CmpOrd {
    Lt,
    Eq,
    Gt,
}

pub(crate) fn compare_rows(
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

/// `size` bytes (1, 2, 4 or 8) from `o` on of an array that stands as it is, as a number, the lowest first. (`Core.readStanding`)
fn read_standing(ctx: &FnCtx<'_>, st: &mut SymState, v: &SpecVal, o: &Row, size: usize, assumed: bool, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    match v {
        SpecVal::Buf(a) => read_buf_span(ctx, st, a, o, size, assumed, stream),
        SpecVal::Slice(a, off, len) => {
            entail(&st.facts, off, stream)?;
            entail(&st.facts, o, stream)?;
            entail(&st.facts, &r_sub(len, &r_add(o, &r_const_u64(size as u64))), stream)?;
            read_buf_span(ctx, st, a, &r_add(off, o), size, false, stream)
        }
        SpecVal::InRun(w) => read_in_run_span(ctx, st, *w, o, size, assumed, stream),
        SpecVal::InSlice(w, off, len) => {
            entail(&st.facts, off, stream)?;
            entail(&st.facts, o, stream)?;
            entail(&st.facts, &r_sub(len, &r_add(o, &r_const_u64(size as u64))), stream)?;
            read_in_run_span(ctx, st, *w, &r_add(off, o), size, false, stream)
        }
        SpecVal::MutCall(n, _, _) => read_base_span(st, v, &r_const_u64(*n as u64), o, size, assumed, stream),
        _ => Err("a byte of what is no run of bytes".to_string()),
    }
}

/// `.u32(o)`, the place of four bytes from `o` on. (`Core.placeOf`)
fn place_of(f: &str, args: &[SpecVal]) -> Option<SpecVal> {
    match args {
        [o @ SpecVal::Row(_)] => view_width(f).map(|w| SpecVal::Items(vec![o.clone(), SpecVal::Row(r_const_u64(w as u64))])),
        _ => None,
    }
}

/// The number lies from 0 to `most`.
fn within(st: &SymState, r: &Row, most: Int, stream: &mut ProofStream<'_>) -> Result<(), String> {
    entail(&st.facts, r, stream)?;
    entail(&st.facts, &r_sub(&r_const(most), r), stream)
}

/// An array of `n` bytes with the `w` bytes from the place `o` on replaced, each by what is left when what the bytes before it leave is divided by 256. The last
/// one is all that is left: the number has no more bytes. (`Core.putBytes`)
fn put_wide(st: &mut SymState, n: u128, mut cur: SpecVal, o: &Row, w: usize, v: &Row, stream: &mut ProofStream<'_>) -> Result<SpecVal, String> {
    let (m, mut v) = (Int::from(256), v.clone());
    for k in 0..w {
        let last = k + 1 == w;
        let b = if last {
            within(st, &v, Int::from(255), stream)?;
            v.clone()
        } else {
            quotient_or_rest(st, "%", &v, &m)
        };
        let at = r_add(o, &r_const_u64(k as u64));
        within(st, &at, Int::from(n) - 1, stream)?;
        cur = SpecVal::Put(Rc::new(cur), at, b);
        if !last {
            v = quotient_or_rest(st, "/", &v, &m);
        }
    }
    Ok(cur)
}

/// An array of `n` bytes with places replaced: `[place, value, ...]`, a place being that of one byte, or of so many (`place_of`). (`Core.applyPuts`)
fn apply_puts(st: &mut SymState, n: u128, mut cur: SpecVal, ps: &[SpecVal], stream: &mut ProofStream<'_>) -> Result<SpecVal, String> {
    let mut rest = ps;
    while !rest.is_empty() {
        let [place, SpecVal::Row(v), more @ ..] = rest else { return Err("a list with places replaced expects index-value pairs".to_string()) };
        cur = match place {
            SpecVal::Row(o) => {
                within(st, o, Int::from(n) - 1, stream)?;
                within(st, v, Int::from(255), stream)?;
                SpecVal::Put(Rc::new(cur), o.clone(), v.clone())
            }
            SpecVal::Items(of) => {
                let [SpecVal::Row(o), SpecVal::Row(w)] = of.as_slice() else { return Err("a list with places replaced expects index-value pairs".to_string()) };
                let w = number(w).and_then(ToPrimitive::to_usize).ok_or("a place of a number of bytes that is not known")?;
                if !valid_width(w) {
                    return Err("a place of so many bytes that are not one, two, four or eight".to_string());
                }
                put_wide(st, n, cur, o, w, v, stream)?
            }
            _ => return Err("a list with places replaced expects index-value pairs".to_string()),
        };
        rest = more;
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
        (SpecVal::InSlice(w1, o1, l1), SpecVal::InSlice(w2, o2, l2)) if w1 == w2 => {
            entail_eq(&st.facts, o1, o2, stream)?;
            entail_eq(&st.facts, l1, l2, stream)
        }
        (SpecVal::InSlice(w1, o1, l1), SpecVal::InRun(w2)) if w1 == w2 && ctx.outs_list.get(*w1).is_some() => {
            entail_eq(&st.facts, o1, &r_const_i64(0), stream)?;
            entail_eq(&st.facts, l1, &ctx.outs_list[*w1].len.row(), stream)
        }
        (SpecVal::InRun(w1), SpecVal::InSlice(w2, o2, l2)) if w1 == w2 && ctx.outs_list.get(*w1).is_some() => {
            entail_eq(&st.facts, &r_const_i64(0), o2, stream)?;
            entail_eq(&st.facts, &ctx.outs_list[*w1].len.row(), l2, stream)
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
        (SpecVal::Bool(b1), SpecVal::Bool(b2)) => b1 == b2,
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
                    best = Some((&aa[..], &bb[..], sc));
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
        SpecVal::Row(r) => known_nonneg(st, r),
        SpecVal::Items(_) => false,
        _ => true,
    })
}

/// A use of a definition opened once: what its body gives is held then, that it is the same as another use, or its value. (`Core.openCallWith`)
fn open_call(ctx: &FnCtx<'_>, call: &SpecVal, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(SpecVal, Option<Int>), String> {
    let SpecVal::Call(f, args) = call else { return Err("no use of a definition".to_string()) };
    let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
    if def.params.len() != args.len() {
        return Err(format!("{f} takes another number of things"));
    }
    let env: HashMap<String, SpecVal> = def.params.iter().cloned().zip(args.iter().cloned()).collect();
    let hold_ok = open_hold_ok(st, call, args);
    let (val, hi) = eval_sexpr_mode(ctx, &def.body, &env, st, Some(stream), hold_ok)?;
    match &val {
        SpecVal::Row(r) => {
            let held = held_values(st);
            for c in reach_calls(&st.eqs, call) {
                if let Some((_, r0)) = held.iter().find(|(k, _)| *k == c) {
                    st.facts.push(r_sub(r0, r));
                    st.facts.push(r_sub(r, r0));
                }
            }
        }
        SpecVal::Call(..) => {
            let below = match known_defined_nat(st, call) {
                Some(hi0) => Some(merge_hi(hi0, hi.clone())),
                None => hi.clone().map(Some),
            };
            if let Some(below) = below {
                st.defined_nat.insert(0, (val.clone(), below));
            }
        }
        _ => return Err("a definition whose value is no number: not here yet".to_string()),
    }
    st.eqs.insert(0, (call.clone(), val.clone()));
    Ok((val, hi))
}

/// The same where an expression is worked out: the uses met inside it may be opened in turn, to so many deep. (`Core.opener`)
fn open_deeper(ctx: &FnCtx<'_>, call: &SpecVal, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(SpecVal, Option<Int>), String> {
    if st.opened == DEEP {
        return Err("definitions opened one inside another, too many deep".to_string());
    }
    st.opened += 1;
    let given = open_call(ctx, call, st, stream);
    st.opened -= 1;
    given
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

pub(crate) fn as_num_with(
    ctx: &FnCtx<'_>,
    v: SpecVal,
    hi: Option<Int>,
    st: &mut SymState,
    stream: Option<&mut ProofStream<'_>>,
    fuel: usize,
    hold_ok: bool,
) -> Result<Row, String> {
    as_num_with_auto(ctx, v, hi, st, stream, fuel, hold_ok, true, None)
}

/// As `as_num_with`, where the value has a row already (a call's result): held, it is that row.
pub(crate) fn as_num_with_row(
    ctx: &FnCtx<'_>,
    v: SpecVal,
    hi: Option<Int>,
    st: &mut SymState,
    stream: Option<&mut ProofStream<'_>>,
    fuel: usize,
    hold_ok: bool,
    held_as: &Row,
) -> Result<Row, String> {
    as_num_with_auto(ctx, v, hi, st, stream, fuel, hold_ok, true, Some(held_as))
}

fn as_num_with_auto(
    ctx: &FnCtx<'_>,
    v: SpecVal,
    hi: Option<Int>,
    st: &mut SymState,
    mut stream: Option<&mut ProofStream<'_>>,
    fuel: usize,
    hold_ok: bool,
    auto_known: bool,
    held_as: Option<&Row>,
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
                return Err(NO_NUMBER.to_string());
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
                if let Some(r) = held_as {
                    return Ok(r.clone());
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
                let (val, hi2) = open_deeper(ctx, &target_call, st, strm)?;
                return match val {
                    SpecVal::Row(r) => Ok(r),
                    SpecVal::Call(..) => as_num_with(ctx, val, merge_hi(hi, hi2), st, Some(strm), fuel - 1, hold_ok),
                    _ => Err("a use of a definition opened where a number is needed, and its value is still no number".to_string()),
                };
            }
            if tag == "open_held" {
                let hv = held_values(st);
                let (target_call, _) = hv.get(idx).cloned().ok_or_else(|| {
                    format!("`t open_held {idx}` out of range for {} held value(s)", hv.len())
                })?;
                open_deeper(ctx, &target_call, st, strm)?;
                return as_num_with_auto(ctx, v, hi, st, Some(strm), fuel - 1, hold_ok, false, None);
            }
            Err(format!("expected `held`, `hold`, `open`, `open_eq`, or `open_held` for `{v:?}`, got `{tag}`"))
        }
        _ => Err(NO_NUMBER.to_string()),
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
    as_num_with(ctx, v, is_byte, st, stream, 64, false)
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
                for v in vs2.iter() {
                    if let Some(found) = find_any_mut_call_in(facts, f, args, v) {
                        return Some(found);
                    }
                }
                None
            }
        }
        SpecVal::Made(list) => list.env.iter().find_map(|(_, v)| find_any_mut_call_in(facts, f, args, v)),
        SpecVal::Put(base, _, _) => find_any_mut_call_in(facts, f, args, base),
        _ => None,
    }
}

/// An expression of the text of a definition, worked out one level down. (`Core.Deeper.text`)
fn eval_text(
    ctx: &FnCtx<'_>, e: &SExpr, env: &HashMap<String, SpecVal>, st: &mut SymState, stream: &mut ProofStream<'_>,
) -> Result<(SpecVal, Option<Int>), String> {
    if st.opened == DEEP {
        return Err("definitions opened one inside another, too many deep".to_string());
    }
    st.opened += 1;
    let given = eval_sexpr_mode(ctx, e, env, st, Some(stream), false);
    st.opened -= 1;
    given
}

/// Thing `q` of a list made thing by thing, worked out from its text. It is a number of so many bytes, since the list has it. (`Core.thing`)
pub fn thing(ctx: &FnCtx<'_>, st: &mut SymState, list: &Each, q: &Row, stream: &mut ProofStream<'_>) -> Result<(SpecVal, Option<Int>), String> {
    let last = r_sub(&r_const(Int::from(list.count) - 1), q);
    entail(&st.facts, q, stream)?;
    entail(&st.facts, &last, stream)?;
    if number(q).is_none() {
        st.facts.push(last);
        st.facts.push(q.clone());
    }
    match eval_text(ctx, &list.body, &list.env_at(q), st, stream)? {
        (v @ SpecVal::Call(..), _) => Ok((v, Some(pow2(8 * list.elem as u32)))),
        (SpecVal::Bit(_), _) => Err(NO_NUMBER.to_string()),
        (v, _) => Ok((v, None)),
    }
}

/// The number is one of `n` bytes: of a word that is known, else it is shown. (`Core.fits`)
fn fits(st: &SymState, r: &Row, n: usize, stream: &mut ProofStream<'_>) -> Result<(), String> {
    if 4 <= n && is_word32_row(st, r) { Ok(()) } else { within(st, r, pow2(8 * n as u32) - 1, stream) }
}

/// Every thing of a list made thing by thing is a number of its many bytes: so is thing `x`, where `x` is a new unknown that stands for each. (That is worked
/// out in a state of its own.) (`Core.everyThing`)
fn every_thing(ctx: &FnCtx<'_>, st: &SymState, list: &Each, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let mut own = st.clone();
    let x = r_var(own.nvars);
    own.nvars += 1;
    own.facts.push(r_sub(&r_const(Int::from(list.count) - 1), &x));
    own.facts.push(x.clone());
    let (v, hi) = eval_text(ctx, &list.body, &list.env_at(&x), &mut own, stream)?;
    let v = as_num_with(ctx, v, hi, &mut own, Some(stream), 64, false)?;
    fits(&own, &v, list.elem, stream)
}

/// The bytes from `lo` to before `hi` of an array that is known as one value: a list made thing by thing, whose thing `x` is thing `lo + x` of it.
fn cut_out(ctx: &FnCtx<'_>, v: &SpecVal, lo: &Row, hi: &Row) -> Result<SpecVal, String> {
    let (Some(n), Some(a), Some(b)) = (ctx.mut_val_len(v), number(lo), number(hi)) else {
        return Err("a part of a list that is no array of bytes, or between places that are no known numbers: not here yet".to_string());
    };
    if a.is_negative() || a > b || *b > Int::from(n) {
        return Err("a part that is not within its list".to_string());
    }
    let count = (b - a).to_u128().ok_or("a part that is not within its list")?;
    let node = |parts: &[&str]| SExpr::List(parts.iter().map(|p| SExpr::Atom(p.to_string())).collect());
    let at = SExpr::List(vec![SExpr::Atom("bin".to_string()), SExpr::Atom("+".to_string()), node(&["num", &a.to_string()]), node(&["name", "x"])]);
    let body = SExpr::List(vec![SExpr::Atom("index".to_string()), node(&["name", "a"]), at]);
    Ok(SpecVal::Made(Rc::new(Each { env: vec![("a".to_string(), v.clone())], x: "x".to_string(), body, count, elem: 1 })))
}

/// What a use of a definition gives, where that is a list: one that stands in memory, or that a definition was used with; one made thing by thing, every thing
/// of which has a value; or one written out. (`Core.listV`)
fn list_v(ctx: &FnCtx<'_>, st: &mut SymState, f: &str, args: &[SpecVal], stream: Option<&mut ProofStream<'_>>) -> Result<Option<SpecVal>, String> {
    if let Some(found) = find_witnessed_mut_call(st, f, args) {
        return Ok(Some(found));
    }
    let no_proof = "a list that a definition gives needs a proof stream";
    let Some(def) = (!is_native(f)).then(|| ctx.defs.get(f)).flatten().filter(|d| d.params.len() == args.len()) else {
        return Ok(None);
    };
    if let Some((x, body, count, elem)) = thing_by_thing(&def.body) {
        let list = Each { env: def.params.iter().cloned().zip(args.iter().cloned()).collect(), x: x.to_string(), body, count, elem };
        every_thing(ctx, st, &list, stream.ok_or(no_proof)?)?;
        return Ok(Some(SpecVal::MutCall(list.bytes(), f.to_string(), args.into())));
    }
    if !is_written(&def.body) {
        return Ok(None);
    }
    let env = def.params.iter().cloned().zip(args.iter().cloned()).collect();
    match eval_text(ctx, &def.body, &env, st, stream.ok_or(no_proof)?)? {
        (SpecVal::Call(..) | SpecVal::Bit(_), _) => Err("a list of things where a value is expected".to_string()),
        (v, _) => Ok(Some(v)),
    }
}

/// Thing `at` of a value: of a list written out, or a byte of an array. (`Core.indexV`)
fn index_v(ctx: &FnCtx<'_>, st: &mut SymState, v: &SpecVal, at: &Row, assumed: bool, stream: &mut ProofStream<'_>) -> Result<(SpecVal, Option<Int>), String> {
    match v {
        SpecVal::Items(l) => {
            let thing = st.facts.const_of(at).and_then(|k| l.get(k.to_usize()?)).cloned();
            thing.map(|v| (v, None)).ok_or_else(|| "a thing of a list written out, by a number that is not known or is past its end".to_string())
        }
        v => match v.list(ctx).filter(|l| l.elem == 1) {
            Some(list) => thing(ctx, st, &list, at, stream),
            None => Ok((SpecVal::Row(read_array_mode(ctx, st, v, at, 1, assumed, stream)?), None)),
        },
    }
}

fn find_witnessed_mut_call(st: &SymState, f: &str, args: &[SpecVal]) -> Option<SpecVal> {
    for p in &st.mem {
        for x in &p.says {
            let found = match x {
                Says::Value(v, _) => find_any_mut_call_in(&st.facts, f, args, v),
                Says::Made(list, Some((g, vs)), start) => {
                    find_any_mut_call_in(&st.facts, f, args, &SpecVal::MutCall(list.bytes(), g.clone(), vs.clone()))
                        .filter(|_| p.has_all(&st.facts, start, list.bytes()))
                }
                _ => None,
            };
            if found.is_some() {
                return found;
            }
        }
    }
    for (a, b) in &st.eqs {
        for sv in [a, b] {
            if let SpecVal::Call(_, cargs) = sv {
                for arg in cargs.iter() {
                    if let Some(found) = find_any_mut_call_in(&st.facts, f, args, arg) {
                        return Some(found);
                    }
                }
            }
        }
    }
    for (sv, _) in &st.defined_nat {
        if let SpecVal::Call(_, cargs) = sv {
            for arg in cargs.iter() {
                if let Some(found) = find_any_mut_call_in(&st.facts, f, args, arg) {
                    return Some(found);
                }
            }
        }
    }
    for (_, mv, _, _) in &st.spans {
        if let Some(found) = find_any_mut_call_in(&st.facts, f, args, mv) {
            return Some(found);
        }
    }
    None
}

/// What a `let` binds its name to.
pub fn bound_value(
    ctx: &FnCtx<'_>, e: &SExpr, env: &HashMap<String, SpecVal>, st: &mut SymState, mut stream: Option<&mut ProofStream<'_>>,
) -> Result<SpecVal, String> {
    match eval_sexpr_mode(ctx, e, env, st, stream.as_deref_mut(), false)? {
        (SpecVal::Bool(_), _) => Err("a boolean value cannot be bound by `let`".to_string()),
        (v, hi) => argument_v(ctx, st, v, hi, stream),
    }
}

/// A result as one of the things a definition is used with: a value, a list that a definition gives, or a number, which is held or found.
fn argument_v(ctx: &FnCtx<'_>, st: &mut SymState, v: SpecVal, hi: Option<Int>, mut stream: Option<&mut ProofStream<'_>>) -> Result<SpecVal, String> {
    match &v {
        SpecVal::Call(f, args) => match list_v(ctx, st, f, args, stream.as_deref_mut())? {
            Some(list) => Ok(list),
            None => Ok(SpecVal::Row(as_num_with(ctx, v, hi, st, stream, 64, false)?)),
        },
        SpecVal::Bit(_) => Err("a bit condition where a value is expected".to_string()),
        _ => Ok(v),
    }
}

/// argumentV on the way back. Opening a call can consume proof records and
/// establish a value for an earlier item. Keep the result in source order.
pub fn eval_arguments(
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
        args.push(argument_v(ctx, st, v, hi, stream.as_deref_mut())?);
    }
    args.reverse();
    Ok(args)
}

// ---- Words: 32 bits. On symbols a word is the row that is its number (`SpecVal::Word`), which is below 2^32.

/// Does an expression use this definition?
pub fn uses(e: &SExpr, f: &str) -> bool {
    let is_use = |v: &[SExpr]| matches!(v, [call, g, ..] if call.as_atom() == Some("call") && g.as_atom() == Some(f));
    e.as_list().is_some_and(|v| is_use(v) || v.iter().any(|x| uses(x, f)))
}

/// Where the function was given this array and holds it as words, and these `size` bytes from the place `o` on are of one of them: the register that held the
/// array's address, the number of the word, and from which of its bytes on. (`Core.givenWord`)
pub fn given_word(ctx: &FnCtx<'_>, st: &SymState, v: &SpecVal, o: &Row, size: usize) -> Option<(usize, usize, usize)> {
    let base = match v {
        SpecVal::Buf(a) => *ctx.arg_reg_idx_by_name.get(a)?,
        SpecVal::InRun(w) => ctx.outs_list.get(*w)?.base,
        _ => return None,
    };
    let c = number(o)?.to_usize()?;
    let (k, r) = (c / 4, c % 4);
    (r + size <= 4 && (k as u128) < ctx.mut_val_len(v)? / 4 && st.tab.find(&WordNode::Input(base, k)).is_some()).then_some((base, k, r))
}

/// `size` bytes from `o` on of an array that is not a changed one, as a number, the lowest first, where they can be read at once. Those of a word that the
/// function was given are a part of the unknown that stands for a word of the table: so the code reads it too. Those of a list made thing by thing are worked
/// out from its text. (`Core.readAtOnce`)
fn read_at_once(ctx: &FnCtx<'_>, st: &mut SymState, v: &SpecVal, o: &Row, size: usize, assumed: bool, stream: &mut ProofStream<'_>) -> Option<Result<Row, String>> {
    if let Some(list) = v.list(ctx) {
        return Some(read_made(ctx, st, &list, o, size, stream));
    }
    if let Some((base, k, r)) = given_word(ctx, st, v, o, size) {
        let id = st.tab.intern(WordNode::Input(base, k));
        let word = val_of_term(st, id);
        return Some(Ok(part_of(st, &word, r, &Int::from(4), size)));
    }
    valid_width(size).then(|| read_standing(ctx, st, v, o, size, assumed, stream))
}

/// Is it plain that a changed place is not among these bytes?
fn plainly_apart(st: &SymState, p: &Row, o: &Row, size: usize) -> bool {
    st.facts.plain(&r_sub(p, &r_add(o, &r_const_u64(size as u64)))) || st.facts.plain(&r_sub(o, &r_add(p, &r_const_i64(1))))
}

/// The byte at the place `o` of an array: of one that a `with` has changed, the newest change first. Where it is not plain whether that change was made at
/// this place, the proof says how the two compare, and that is known from then on. (`Core.readByte`)
fn read_byte(ctx: &FnCtx<'_>, st: &mut SymState, v: &SpecVal, o: &Row, assumed: bool, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    let SpecVal::Put(base, p, new) = v else {
        return read_at_once(ctx, st, v, o, 1, assumed, stream).unwrap_or_else(|| Err("a byte of what is no run of bytes".to_string()));
    };
    if st.facts.plain(&r_sub(p, o)) && st.facts.plain(&r_sub(o, p)) {
        return Ok(new.clone());
    }
    if !plainly_apart(st, p, o, 1) {
        match compare_rows(&st.facts, o, p, stream)? {
            CmpOrd::Eq => {
                st.facts.push(r_sub(o, p));
                st.facts.push(r_sub(p, o));
                return Ok(new.clone());
            }
            CmpOrd::Lt => st.facts.push(r_sub(p, &r_add(o, &r_const_i64(1)))),
            CmpOrd::Gt => st.facts.push(r_sub(o, &r_add(p, &r_const_i64(1)))),
        }
    }
    read_byte(ctx, st, base, o, assumed, stream)
}

/// `size` bytes from `o` on of an array, as a number, the lowest first: at once where no changed place is among them, else one by one. (`Core.readArray`)
fn read_array_mode(ctx: &FnCtx<'_>, st: &mut SymState, v: &SpecVal, o: &Row, size: usize, assumed: bool, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    match v {
        SpecVal::Put(base, p, _) if plainly_apart(st, p, o, size) => return read_array_mode(ctx, st, base, o, size, assumed, stream),
        SpecVal::Put(..) => {}
        _ => {
            if let Some(read) = read_at_once(ctx, st, v, o, size, assumed, stream) {
                return read;
            }
        }
    }
    let (mut whole, mut unit) = (r_const_i64(0), Int::one());
    for k in 0..size {
        let b = read_byte(ctx, st, v, &r_add(o, &r_const_u64(k as u64)), assumed, stream)?;
        whole = r_add(&whole, &r_scale(&unit, &b));
        unit *= 256u32;
    }
    Ok(whole)
}

pub fn read_array(ctx: &FnCtx<'_>, st: &mut SymState, v: &SpecVal, o: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    read_array_mode(ctx, st, v, o, size, false, stream)
}

fn known_below(st: &SymState, r: &Row, lim: &Int) -> bool {
    crate::memory::at_once(&st.facts, r) && st.facts.row_bounded_by(r, &(lim - Int::one()))
}

/// The number is no less than zero: of a word or bounded sum that is known, else it is shown. (`Core.nonneg`)
pub fn nonneg(st: &SymState, r: &Row, stream: &mut ProofStream<'_>) -> Result<(), String> {
    if is_word32(st, r) || crate::memory::at_once(&st.facts, r) { Ok(()) } else { entail(&st.facts, r, stream) }
}

/// Check that `a < 2^32`. (`Core.checkWord32`)
fn check_word32(st: &SymState, a: &Row, stream: &mut ProofStream<'_>) -> Result<(), String> {
    if is_word32_row(st, a) || known_below(st, a, &Int::from(W32_U64)) {
        Ok(())
    } else {
        entail(&st.facts, &r_sub(&r_const_u64(W32_U64 - 1), a), stream)
    }
}

/// The difference of two numbers as the machine makes it: its remainder by 2^64. (`Core.wrapSub`)
fn wrap_sub(st: &mut SymState, a: &Row, b: &Row) -> Row {
    let exact = r_sub(a, b);
    if in_range_fast(st, &exact) {
        return exact;
    }
    let m64 = pow2(64);
    let a1 = sym_low(a, &m64, st);
    let b1 = sym_low(b, &m64, st);
    sym_low(&r_sub(&r_add(&a1, &r_const(m64.clone())), &b1), &m64, st)
}

/// Explicit modular 32-bit or 64-bit operation on nonnegative numbers. A difference or a product of words is the low half of the one that the machine makes
/// of 64 bits, so what a contract says and what an instruction does are one number. (`Core.modOp`)
fn mod_op(st: &mut SymState, op: &str, a: &Row, b: &Row, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    nonneg(st, a, stream)?;
    nonneg(st, b, stream)?;
    let w32 = Int::from(W32_U64);
    let m64 = pow2(64);
    match op {
        "+32" => Ok(sym_low(&r_add(a, b), &w32, st)),
        "-32" => {
            let whole = wrap_sub(st, a, b);
            Ok(sym_low(&whole, &w32, st))
        }
        "*32" if number(a).is_some() => Ok(sym_low(&r_scale(&a.c, b), &w32, st)),
        "*32" if number(b).is_some() => Ok(sym_low(&r_scale(&b.c, a), &w32, st)),
        "*32" => {
            for r in [a, b] {
                if !is_word32(st, r) && !known_below(st, r, &m64) {
                    entail(&st.facts, r, stream)?;
                    entail(&st.facts, &r_sub(&r_const_u64(M64_U64), r), stream)?;
                }
            }
            let product = sym_mul64_known(st, a, b);
            Ok(sym_low(&product, &w32, st))
        }
        "+64" => Ok(sym_low(&r_add(a, b), &m64, st)),
        "-64" => Ok(wrap_sub(st, a, b)),
        _ => Err(format!("no modular operation: {op}")),
    }
}

/// A 32-bit word moved (`>>32`) or turned (`>>>32`) to the right, by a number of bits that the text gives. (`Core.wordTurn`)
fn word_turn(st: &mut SymState, op: &str, a: &Row, n: &Row, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    nonneg(st, a, stream)?;
    let n = number(n).ok_or("a word moved or turned by what is no number")?;
    let most = if op == ">>32" { 31 } else { 32 };
    let n = n.to_u32().filter(|n| *n <= most).ok_or("a word moved or turned by more bits than it has")?;
    if op == ">>32" {
        return Ok(sym_quot(a, &pow2(n), st));
    }
    check_word32(st, a, stream)?;
    if n == 0 || n == 32 {
        return Ok(a.clone());
    }
    let known = st.made.iter().filter(|(_, m)| matches!(m, Made::Rotr(x, k) if *k == n && row_plain_eq(&st.facts, x, a))).map(|(v, _)| *v).max();
    Ok(known.map_or_else(|| turned(st, a.clone(), n), r_var))
}

pub fn is_byte_array(v: &SpecVal) -> bool {
    matches!(v, SpecVal::Buf(_) | SpecVal::Slice(..) | SpecVal::InRun(_) | SpecVal::InSlice(..) | SpecVal::Put(..) | SpecVal::MutCall(..) | SpecVal::Made(_))
}

/// `.u16`, `.u32`, `.u64`: how many bytes each reads as one number. (`Contract.viewWidth`)
pub fn view_width(f: &str) -> Option<usize> {
    Some(match f { ".u16" => 2, ".u32" => 4, ".u64" => 8, _ => return None })
}

/// How many bytes a use of `f` reads: `f` is a read, or its definition is one and nothing else, `def f b o = (call .u32 (name b) (name o))`. (`Core.readOf`)
fn read_width(ctx: &FnCtx<'_>, f: &str) -> Option<usize> {
    view_width(f).or_else(|| {
        let def = ctx.defs.get(f).filter(|_| !is_native(f))?;
        let ([b, o], [g, x, y]) = (def.params.as_slice(), parts(&def.body, "call")?) else { return None };
        let is = |e: &SExpr, v: &String| parts(e, "name").is_some_and(|n| n[0].as_atom() == Some(v.as_str()));
        view_width(g.as_atom()?).filter(|_| b != o && is(x, b) && is(y, o))
    })
}

/// One read of so many bytes of an array. Of a list made thing by thing, a whole thing is that thing. (`Core.viewV`)
fn view(ctx: &FnCtx<'_>, w: usize, args: &[SpecVal], st: &mut SymState, assumed: bool, stream: &mut ProofStream<'_>) -> Result<(SpecVal, Option<Int>), String> {
    let [v, SpecVal::Row(o)] = args else { return Err("a number read from what is no array of bytes: not here yet".to_string()) };
    if !is_byte_array(v) {
        return Err("a number read from what is no array of bytes: not here yet".to_string());
    }
    let (q, rest) = split_terms(o, &Int::from(w));
    match v.list(ctx).filter(|l| l.elem == w && number(&rest).is_some_and(Zero::is_zero)) {
        Some(list) => thing(ctx, st, &list, &q, stream),
        None => Ok((SpecVal::Row(read_array_mode(ctx, st, v, o, w, assumed, stream)?), None)),
    }
}

/// The language's own names, on symbols. (`Core.ownCall`)
fn own_call(f: &str, args: &[SpecVal], st: &mut SymState, stream: Option<&mut ProofStream<'_>>) -> Result<SpecVal, String> {
    let not_here = || format!("{f}, of the language's own: not here yet");
    let ("le_bytes", [SpecVal::Row(size), SpecVal::Items(vs)]) = (f, args) else { return Err(not_here()) };
    let elem = number(size).and_then(ToPrimitive::to_usize).filter(|n| valid_width(*n)).ok_or_else(not_here)?;
    let stream = stream.ok_or("le_bytes needs a proof stream")?;
    for v in vs {
        let SpecVal::Row(r) = v else { return Err(not_here()) };
        fits(st, r, elem, stream)?;
    }
    Ok(SpecVal::Made(indexed(SpecVal::Items(vs.clone()), vs.len() as u128, elem)))
}

/// The array that a definition gives back as it was given (`words(b)` is `b`). (`Core.sameArray`)
fn same_array(def: &DefDecl, args: &[SpecVal]) -> Option<SpecVal> {
    let [x] = parts(&def.body, "name")? else { return None };
    let k = def.params.iter().position(|p| Some(p.as_str()) == x.as_atom())?;
    args.get(k).filter(|v| def.params.len() == args.len() && is_byte_array(v)).cloned()
}

/// `x` divided by the number `m`, above zero: the quotient, or what is left. (`Core.sdivMod`)
fn quotient_or_rest(st: &mut SymState, op: &str, x: &Row, m: &Int) -> Row {
    let rest = op == "%";
    if x.v.is_empty() && !x.c.is_negative() {
        return r_const(if rest { rem_floor_pos(&x.c, m) } else { div_floor_pos(&x.c, m) });
    }
    if !x.v.is_empty() {
        if let Some((q, left)) = sym_split(&st.facts, x, m, &st.word32_vars) {
            return if rest { left } else { q };
        }
    }
    let (g, x, m) = if rest { wrap_by(x, m) } else { (Int::one(), x.clone(), m.clone()) };
    let nonneg = known_nonneg(st, &x);
    let (q, left) = quot_rem(&x, &m, st, nonneg);
    if rest { r_scale(&g, &left) } else { q }
}

pub(crate) fn eval_sexpr_mode(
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
            let lv = as_num_with(ctx, raw_l, l_byte, st, stream.as_deref_mut(), 64, hold_ok)?;
            let rv = as_num_with(ctx, raw_r, r_byte, st, stream.as_deref_mut(), 64, hold_ok)?;
            let out = match bop {
                "+32" | "-32" | "*32" | "+64" | "-64" => {
                    let strm = stream.ok_or("modular op requires proof stream")?;
                    SpecVal::Row(mod_op(st, bop, &lv, &rv, strm)?)
                }
                ">>>32" | ">>32" => {
                    let strm = stream.ok_or("32-bit shift/rotate requires proof stream")?;
                    SpecVal::Row(word_turn(st, bop, &lv, &rv, strm)?)
                }
                "+" => SpecVal::Row(whole(st, r_add(&lv, &rv))),
                "-" => {
                    let res = r_sub(&lv, &rv);
                    if hold_ok {
                        add_plain(&mut st.facts, res.clone());
                    } else if let Some(ref mut strm) = stream {
                        entail(&st.facts, &res, strm)?;
                    }
                    SpecVal::Row(res)
                }
                "*" if !exact_as_word(st, &lv, &rv) => {
                    if lv.v.is_empty() {
                        SpecVal::Row(r_scale(&lv.c, &rv))
                    } else if rv.v.is_empty() {
                        SpecVal::Row(r_scale(&rv.c, &lv))
                    } else {
                        return Err(format!("a product of two unknowns that is not known to be below 2^64: {e:?}"));
                    }
                }
                "%" | "/" => {
                    if !rv.v.is_empty() || !rv.c.is_positive() {
                        return Err(format!("unsupported divisor in `{bop}`: {rv:?}"));
                    }
                    SpecVal::Row(quotient_or_rest(st, bop, &lv, &rv.c))
                }
                "^" | "&" | "|" | "*%" | "*" => {
                    // each lies in [0, 2^64): of a word or bounded byte sum that is known (`Core.isU64`)
                    let m64 = pow2(64);
                    for r in [&lv, &rv].into_iter().filter(|r| !is_word32(st, r) && !known_below(st, r, &m64)) {
                        let below = r_sub(&r_const_u64(M64_U64), r);
                        if let Some(ref mut strm) = stream {
                            entail(&st.facts, r, strm)?;
                            entail(&st.facts, &below, strm)?;
                        } else if !st.facts.plain(r) || !st.facts.plain(&below) {
                            return Err(format!("operands of `{bop}` must lie in [0, 2^64)"));
                        }
                    }
                    let res = match bop {
                        "^" => sym_xor_known(st, &lv, &rv),
                        "*%" | "*" => sym_mul64_known(st, &lv, &rv),
                        "&" => sym_and_scalar(None, st, &lv, &rv)?,
                        "|" => sym_or_scalar(st, &lv, &rv),
                        _ => unreachable!(),
                    };
                    SpecVal::Row(res)
                }
                ">>>" => {
                    if !is_word32(st, &lv) && !known_below(st, &lv, &pow2(64)) {
                        let below = r_sub(&r_const_u64(M64_U64), &lv);
                        if let Some(ref mut strm) = stream {
                            entail(&st.facts, &lv, strm)?;
                            entail(&st.facts, &below, strm)?;
                        } else if !st.facts.plain(&lv) || !st.facts.plain(&below) {
                            return Err("operand of 64-bit `>>>` must lie in [0, 2^64)".to_string());
                        }
                    }
                    let Some(k @ 0..=64) = st.facts.const_of(&rv).and_then(|n| n.to_u32()) else {
                        return Err("a 64-bit rotation count must be a known number at most 64".to_string());
                    };
                    SpecVal::Row(sym_ror64(&lv, k, st))
                }
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    let strm = stream.ok_or("comparison evaluation requires proof stream")?;
                    match eval_cmp_val(bop, &lv, &rv, st, strm)? {
                        CondVal::Bool(b) => SpecVal::Bool(b),
                        CondVal::Bit(r) => SpecVal::Bit(r),
                    }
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
            if let Some(place) = place_of(fn_nm, &args) {
                return Ok((place, None));
            }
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
                        SpecVal::Items(l) => return Ok((SpecVal::Row(r_const_u64(l.len() as u64)), None)),
                        SpecVal::InRun(w) => {
                            let run = ctx.outs_list.get(*w).ok_or("no such mutable run of bytes")?;
                            return Ok((SpecVal::Row(run.len.row()), None));
                        }
                        SpecVal::InSlice(w, _, slen) if ctx.outs_list.get(*w).is_some() => {
                            if let Some(ref mut strm) = stream {
                                entail(&st.facts, slen, strm)?;
                            }
                            return Ok((SpecVal::Row(slen.clone()), None));
                        }
                        SpecVal::Put(..) | SpecVal::MutCall(..) | SpecVal::Made(_) => {
                            if let Some(n) = ctx.mut_val_len(&args[0]) {
                                return Ok((SpecVal::Row(r_const_u64(n as u64)), None));
                            }
                        }
                        _ => {}
                    }
                }
                return Err(format!("cannot take `len` of {:?}", items.get(2)));
            }
            if let Some(w) = read_width(ctx, fn_nm) {
                return view(ctx, w, &args, st, hold_ok, stream.ok_or("a read of an array needs a proof stream")?);
            }
            if is_wown(fn_nm) {
                return Ok((own_call(fn_nm, &args, st, stream)?, None));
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
            Ok((same_array(def, &args).unwrap_or_else(|| SpecVal::Call(fn_nm.to_string(), args.into())), None))
        }
        "index" => {
            if items.len() != 3 {
                return Err(format!("malformed index expr {e:?}"));
            }
            let (bv, bv_hi) = eval_sexpr_mode(ctx, &items[1], env, st, stream.as_deref_mut(), false)?;
            let (idx_raw, idx_byte) =
                eval_sexpr_mode(ctx, &items[2], env, st, stream.as_deref_mut(), hold_ok)?;
            let idx = as_num_with(ctx, idx_raw, idx_byte, st, stream.as_deref_mut(), 64, hold_ok)?;
            let list = argument_v(ctx, st, bv, bv_hi, stream.as_deref_mut())?;
            index_v(ctx, st, &list, &idx, hold_ok, stream.ok_or("reading an array needs a proof stream")?)
        }
        "slice" => {
            if items.len() != 4 {
                return Err(format!("malformed slice expr {e:?}"));
            }
            let (bv, bv_hi) = eval_sexpr_mode(ctx, &items[1], env, st, stream.as_deref_mut(), false)?;
            let (lo_raw, lo_byte) =
                eval_sexpr_mode(ctx, &items[2], env, st, stream.as_deref_mut(), false)?;
            let (hi_raw, hi_byte) =
                eval_sexpr_mode(ctx, &items[3], env, st, stream.as_deref_mut(), false)?;
            let lo = as_num_with(ctx, lo_raw, lo_byte, st, stream.as_deref_mut(), 64, false)?;
            let hi = as_num_with(ctx, hi_raw, hi_byte, st, stream.as_deref_mut(), 64, false)?;
            match argument_v(ctx, st, bv, bv_hi, stream.as_deref_mut())? {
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
                SpecVal::InRun(w) if ctx.outs_list.get(w).is_some() => {
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &lo, strm)?;
                        entail(&st.facts, &r_sub(&hi, &lo), strm)?;
                        entail(&st.facts, &r_sub(&ctx.outs_list[w].len.row(), &hi), strm)?;
                    }
                    let slen = r_sub(&hi, &lo);
                    Ok((SpecVal::InSlice(w, lo, slen), None))
                }
                SpecVal::InSlice(w, off, slen) if ctx.outs_list.get(w).is_some() => {
                    if let Some(ref mut strm) = stream {
                        entail(&st.facts, &off, strm)?;
                        entail(&st.facts, &lo, strm)?;
                        entail(&st.facts, &r_sub(&hi, &lo), strm)?;
                        entail(&st.facts, &r_sub(&slen, &hi), strm)?;
                    }
                    Ok((SpecVal::InSlice(w, r_add(&off, &lo), r_sub(&hi, &lo)), None))
                }
                v => Ok((cut_out(ctx, &v, &lo, &hi)?, None)),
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
                    let one = r_const_i64(1);
                    match (&raw_a, &raw_b) {
                        (SpecVal::Bit(xa), SpecVal::Bool(false)) => {
                            return Ok((SpecVal::Bit(and_bit_known(st, &r, xa)), None));
                        }
                        (SpecVal::Bool(true), SpecVal::Bit(xb)) => {
                            return Ok((SpecVal::Bit(or_bit_known(st, &r, xb)), None));
                        }
                        (SpecVal::Bool(false), SpecVal::Bit(xb)) => {
                            return Ok((SpecVal::Bit(and_bit_known(st, &r_sub(&one, &r), xb)), None));
                        }
                        (SpecVal::Bit(xa), SpecVal::Bool(true)) => {
                            return Ok((SpecVal::Bit(or_bit_known(st, &r_sub(&one, &r), xa)), None));
                        }
                        (SpecVal::Bool(true), SpecVal::Bool(false)) => {
                            return Ok((SpecVal::Bit(r), None));
                        }
                        (SpecVal::Bool(false), SpecVal::Bool(true)) => {
                            return Ok((SpecVal::Bit(r_sub(&one, &r)), None));
                        }
                        (SpecVal::Bool(true), SpecVal::Bool(true)) => {
                            return Ok((SpecVal::Bool(true), None));
                        }
                        (SpecVal::Bool(false), SpecVal::Bool(false)) => {
                            return Ok((SpecVal::Bool(false), None));
                        }
                        (SpecVal::Bit(xa), SpecVal::Bit(xb)) => {
                            let lt = is_below(&st.facts, &r, &one, strm)?;
                            return Ok((SpecVal::Bit(if lt { xb.clone() } else { xa.clone() }), None));
                        }
                        _ => {}
                    }
                    let xa = as_num_with(ctx, raw_a, a_byte, st, Some(strm), 64, false)?;
                    let xb = as_num_with(ctx, raw_b, b_byte, st, Some(strm), 64, false)?;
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
        "list" => Ok((SpecVal::Items(eval_arguments(ctx, &items[1..], env, st, stream)?), None)),
        "let" => {
            if items.len() != 4 {
                return Err(format!("malformed let expr {e:?}"));
            }
            let nm = items[1].as_atom().ok_or("malformed let name")?;
            let bound_v = bound_value(ctx, &items[2], env, st, stream.as_deref_mut())?;
            let mut inner = env.clone();
            inner.insert(nm.to_string(), bound_v);
            eval_sexpr_mode(ctx, &items[3], &inner, st, stream, hold_ok)
        }
        "with" => {
            if items.len() < 2 {
                return Err(format!("malformed with expr {e:?}"));
            }
            let (base, hi) = eval_sexpr_mode(ctx, &items[1], env, st, stream.as_deref_mut(), false)?;
            let ps = eval_arguments(ctx, &items[2..], env, st, stream.as_deref_mut())?;
            let base = argument_v(ctx, st, base, hi, stream.as_deref_mut())?;
            let Some(n) = ctx.mut_val_len(&base) else {
                return Err("a list with places replaced: expected a mutable byte run".to_string());
            };
            let strm = stream.ok_or("`with` requires a proof stream")?;
            Ok((apply_puts(st, n, base, &ps, strm)?, None))
        }
        "each" => Err("a list made thing by thing: not here yet".to_string()),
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

pub fn eval_cond_val_mode(
    ctx: &FnCtx<'_>,
    cond: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    hold_ok: bool,
) -> Result<CondVal, String> {
    match eval_sexpr_mode(ctx, cond, env, st, Some(stream), hold_ok)?.0 {
        SpecVal::Bool(b) => Ok(CondVal::Bool(b)),
        SpecVal::Bit(r) => Ok(CondVal::Bit(r)),
        _ => Err("a condition that is not true or false".to_string()),
    }
}

/// Two unknowns whose product as numbers is below 2^64, and so is their product as words.
fn exact_as_word(st: &SymState, x: &Row, y: &Row) -> bool {
    !x.v.is_empty() && !y.v.is_empty() && product_ceiling(st, x, y).is_some_and(|most| most < pow2(64))
}

fn eval_cmp_val(
    cop: &str,
    lv: &Row,
    rv: &Row,
    st: &SymState,
    stream: &mut ProofStream<'_>,
) -> Result<CondVal, String> {
    let diff = r_sub(lv, rv);
    let rdiff = r_sub(rv, lv);
    if (cop == "==" || cop == "!=") && (st.neq.contains(&r_prim_neq(&diff)) || st.neq.contains(&r_prim_neq(&rdiff))) {
        return Ok(CondVal::Bool(cop == "!="));
    }
    if let Some(br) = bit_cmp(st, cop, lv, rv) {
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
                entail_eq(&st.facts, lv, rv, stream)?;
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

/// Is one of the uses that are held to be the same as `call` held to have a value, a number? (`Core.holdsSpec` of `number`)
fn has_number(st: &SymState, call: &SpecVal) -> bool {
    let held = held_values(st);
    reach_calls(&st.eqs, call).iter().any(|c| known_defined_nat(st, c).is_some() || held.iter().any(|(c0, _)| c0 == c))
}

pub fn holds_spec(eqs: &[(SpecVal, SpecVal)], lhs: &SpecVal, rhs: &SpecVal) -> bool {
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
    show_spec(ctx, lhs, Some(rhs), st, stream)
}

/// Show that `lhs` is `rhs`; or, where there is none, that `lhs` has a value, a number. (`Core.specGoal`)
fn show_spec(
    ctx: &FnCtx<'_>,
    lhs: &SpecVal,
    rhs: Option<&SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    for _ in 0..64 {
        if rhs.map_or_else(|| has_number(st, lhs), |rhs| holds_spec(&st.eqs, lhs, rhs)) {
            return Ok(());
        }
        if let (SpecVal::Row(lr), Some(SpecVal::Row(rr))) = (lhs, rhs) {
            entail_eq(&st.facts, lr, rr, stream)?;
            return Ok(());
        }
        let mut calls = Vec::new();
        for (a, b) in st.eqs.iter().rev() {
            push_call_if_absent(a, &mut calls);
            push_call_if_absent(b, &mut calls);
        }
        push_call_if_absent(lhs, &mut calls);
        if let Some(rhs) = rhs {
            push_call_if_absent(rhs, &mut calls);
        }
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
                (SpecVal::Row(gv), Some(call @ SpecVal::Call(_, _))) => (call, gv),
                (SpecVal::Call(_, _), Some(SpecVal::Row(gv))) => (lhs, gv),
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
        open_call(ctx, &calls[idx], st, stream)?;
    }
    Err("spec equality exceeded open limit".to_string())
}

enum Assertion {
    Rows(Vec<Row>),
    Equation(SpecVal, SpecVal),
}

fn env_nonneg_b(st: &SymState, env: &HashMap<String, SpecVal>) -> bool {
    env.values().all(|v| match v {
        SpecVal::Row(r) => known_nonneg(st, r),
        SpecVal::Items(_) => false,
        _ => true,
    })
}

fn is_flat_bytes(v: &SpecVal) -> bool {
    match v {
        SpecVal::Buf(_) | SpecVal::Slice(..) | SpecVal::InRun(_) | SpecVal::InSlice(..) | SpecVal::MutCall(..) => true,
        SpecVal::Put(base, _, _) => is_flat_bytes(base),
        _ => false,
    }
}

fn always_int(env: &HashMap<String, SpecVal>, e: &SExpr) -> bool {
    let Some(items) = e.as_list() else { return false };
    match items {
        [tag, n] if tag.as_atom() == Some("num") => {
            n.as_atom().and_then(|s| parse_int(s).ok()).is_some_and(|k| !k.is_negative())
        }
        [tag, x] if tag.as_atom() == Some("name") => {
            x.as_atom().and_then(|nm| env.get(nm)).is_some_and(|v| matches!(v, SpecVal::Row(_)))
        }
        _ => false,
    }
}

fn scalar_val(env: &HashMap<String, SpecVal>, e: &SExpr) -> bool {
    let Some(items) = e.as_list() else { return false };
    match items.first().and_then(SExpr::as_atom) {
        Some("num") => items.len() == 2,
        Some("bin") => items.len() == 4,
        Some("name") if items.len() == 2 => {
            items[1].as_atom().and_then(|nm| env.get(nm)).is_some_and(|v| matches!(v, SpecVal::Row(_) | SpecVal::Bool(_)))
        }
        Some("index") if items.len() == 3 => {
            matches!(items[1].as_list(), Some([tag, x]) if tag.as_atom() == Some("name")
                && x.as_atom().and_then(|nm| env.get(nm)).is_some_and(is_flat_bytes))
        }
        Some("call") if items.len() >= 2 => match items[1].as_atom() {
            Some("len") => true,
            Some(f) => items.len() == 4 && view_width(f).is_some(),
            None => false,
        },
        _ => false,
    }
}

/// A comparison that bounds a product of two non-negative numbers below 2^64 says the same of their 64-bit product. (`Core.smallProd`)
fn small_prod(e: &SExpr) -> SExpr {
    fn as_mul<'a>(s: &'a SExpr) -> Option<(&'a SExpr, &'a SExpr)> {
        match s.as_list() {
            Some([bt, mt, x, y]) if bt.as_atom() == Some("bin") && mt.as_atom() == Some("*") => Some((x, y)),
            _ => None,
        }
    }
    fn as_num(s: &SExpr) -> Option<Int> {
        match s.as_list() {
            Some([nt, v]) if nt.as_atom() == Some("num") => v.as_atom().and_then(|t| parse_int(t).ok()),
            _ => None,
        }
    }
    let Some([bin_t, op_t, a, b]) = e.as_list() else { return e.clone() };
    if bin_t.as_atom() != Some("bin") {
        return e.clone();
    }
    let Some(op) = op_t.as_atom() else { return e.clone() };
    let m64 = pow2(64);
    let wrap_mul = |x: &SExpr, y: &SExpr| {
        SExpr::List(vec![
            SExpr::Atom("bin".to_string()),
            SExpr::Atom("*%".to_string()),
            x.clone(),
            y.clone(),
        ])
    };
    if let (Some((x, y)), Some(n)) = (as_mul(a), as_num(b)) {
        if (op == "<" && n <= m64) || (op == "<=" && n < m64) {
            return SExpr::List(vec![bin_t.clone(), op_t.clone(), wrap_mul(x, y), b.clone()]);
        }
    }
    if let (Some(n), Some((x, y))) = (as_num(a), as_mul(b)) {
        if (op == ">" && n <= m64) || (op == ">=" && n < m64) {
            return SExpr::List(vec![bin_t.clone(), op_t.clone(), a.clone(), wrap_mul(x, y)]);
        }
    }
    e.clone()
}

// A place must mean the same thing on arrival and in its general state.
// Classify the values, not the syntax: e.g. len(s) produces a row.
fn assertion(
    assumed: bool,
    promised: bool,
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
    let hold = assumed
        && env_nonneg_b(st, env)
        && (op != "==" || if promised { scalar_val(env, a) || scalar_val(env, b) } else { always_int(env, a) || always_int(env, b) });
    let (x, x_hi) = eval_sexpr_mode(ctx, a, env, st, Some(stream), hold)?;
    let (y, y_hi) = eval_sexpr_mode(ctx, b, env, st, Some(stream), hold)?;
    if op == "==" {
        return match (&x, &y) {
            (SpecVal::Row(l), SpecVal::Row(r)) => Ok(Assertion::Rows(vec![r_sub(l, r), r_sub(r, l)])),
            (SpecVal::Call(..), SpecVal::Call(..) | SpecVal::Row(_)) | (SpecVal::Row(_), SpecVal::Call(..)) => Ok(Assertion::Equation(x, y)),
            _ => Err(format!("expected a numerical comparison or a call equality: {fact:?}")),
        };
    }
    // an order is one of two numbers: of the use of a definition the proof says how its value is known
    let l = as_num_with(ctx, x, x_hi, st, Some(stream), 64, hold)?;
    let r = as_num_with(ctx, y, y_hi, st, Some(stream), 64, hold)?;
    Ok(Assertion::Rows(vec![match op {
        "<=" => r_sub(&r, &l),
        "<" => r_sub(&r_sub(&r, &l), &r_const_i64(1)),
        ">=" => r_sub(&l, &r),
        ">" => r_sub(&r_sub(&l, &r), &r_const_i64(1)),
        _ => return Err(format!("unsupported fact op `{op}`")),
    }]))
}

fn entail_row(st: &SymState, g: &Row, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let r = r_sub(&r_const(g.c.clone()), g);
    let w32 = Int::from(W32_U64);
    if g.c >= &w32 - Int::one() && (is_word32_row(st, &r) || known_below(st, &r, &w32)) {
        return Ok(());
    }
    entail(&st.facts, g, stream)
}

fn check_fact_atom(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    promised: bool,
) -> Result<(), String> {
    match assertion(false, false, ctx, fact, env, st, stream)? {
        Assertion::Rows(rows) => rows.iter().try_for_each(|r| entail_row(st, r, stream)),
        Assertion::Equation(x, y) => {
            expand_eq(ctx, &x, &y, st, stream)?;
            match (&x, &y) {
                (SpecVal::Call(..), SpecVal::Call(..)) if promised => show_spec(ctx, &x, None, st, stream),
                _ => Ok(()),
            }
        }
    }
}

/// The two parts of an assertion that `&&` or `||` joins.
fn joined(e: &SExpr) -> Option<(&str, &SExpr, &SExpr)> {
    match e.as_list()? {
        [bin, op, a, b] if bin.as_atom() == Some("bin") => op.as_atom().filter(|op| matches!(*op, "&&" | "||")).map(|op| (op, a, b)),
        _ => None,
    }
}

/// The comparisons of an assertion, from left to right.
fn comparisons<'a>(e: &'a SExpr, out: &mut Vec<&'a SExpr>) {
    match joined(e) {
        Some((_, a, b)) => {
            comparisons(a, out);
            comparisons(b, out);
        }
        None => out.push(e),
    }
}

/// Row `k` of an assertion: of comparison `k / 2` the first or the second. (`Core.rowOf`)
fn row_of(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    k: usize,
) -> Result<Row, String> {
    let mut all = Vec::new();
    comparisons(fact, &mut all);
    match assertion(false, false, ctx, all.get(k / 2).ok_or("the assertion has no such comparison")?, env, st, stream)? {
        Assertion::Rows(rows) if k % 2 < rows.len() => Ok(rows[k % 2].clone()),
        _ => Err("the comparison has no such row".to_string()),
    }
}

/// How many cases may lie within one another, for one thing to be shown.
const CASES_DEPTH: usize = 8;

/// Which two cases the proof makes: the two sides of a choice that is known; or that a row is no less than zero, or is less: row `k` of what is to be shown, or
/// one that is written out.
enum Cases {
    Either(usize),
    Row(usize),
    Split(Row),
}

/// The cases that the proof makes next, if it makes any. (`Core.popCases`)
fn pop_cases(cases: bool, stream: &mut ProofStream<'_>) -> Result<Option<Cases>, String> {
    let Some(ProofItem::Tag(name, k)) = stream.peek() else { return Ok(None) };
    let cases = match name.as_str() {
        "done" => {
            stream.pos += 1;
            return Ok(None);
        }
        "either" => Cases::Either(*k),
        "cases" if cases => Cases::Row(*k),
        "split" => {
            stream.pos += 1;
            let Some(ProofItem::Know(r)) = stream.peek() else { return Err("split expects a row (`k ...`)".to_string()) };
            Cases::Split(r.clone())
        }
        _ => return Ok(None),
    };
    stream.pos += 1;
    Ok(Some(cases))
}

/// Two reads of one array, of as many bytes, at places that are shown to be one place: they read one number. `r` is the one less the other. (Each was given an
/// unknown of its own, where it was not known at the time that the places are one.) (`Core.Sym.alike`)
fn alike(st: &mut SymState, r: &Row, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let of = |k: i64| r.v.iter().find(|(_, c)| *c == Int::from(k)).map(|(v, _)| *v);
    let reads = of(1).zip(of(-1)).filter(|&(a, b)| *r == r_sub(&r_var(a), &r_var(b)));
    let places = reads.and_then(|(a, b)| find_span_var(a, &st.spans).zip(find_span_var(b, &st.spans)));
    let Some(((src, o, w), (src2, o2, w2))) = places else { return Err(NOT_ALIKE.to_string()) };
    if src2 != src || w2 != w {
        return Err(NOT_ALIKE.to_string());
    }
    entail(&st.facts, &r_tighten(&r_sub(&o, &o2)), stream)?;
    entail(&st.facts, &r_tighten(&r_sub(&o2, &o)), stream)?;
    st.facts.push(r_scale(&Int::from(-1), r));
    st.facts.push(r.clone());
    Ok(())
}

const NOT_ALIKE: &str = "alike: these are not two reads of one array, of as many bytes";

/// As many `t alike` steps as the proof gives here, at most `KNOWN` of them. (`Core.symAlike`)
fn sym_alike(st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    for _ in 0..KNOWN {
        let Some(ProofItem::Tag(name, _)) = stream.peek() else { break };
        if name != "alike" {
            break;
        }
        stream.pos += 1;
        let Some(ProofItem::Know(r)) = stream.peek().cloned() else { return Err("alike expects a row (`k ...`)".to_string()) };
        stream.pos += 1;
        alike(st, &r, stream)?;
    }
    Ok(())
}

/// What is to be shown of a state.
type Goal<'g> = dyn Fn(&mut SymState, &mut ProofStream<'_>) -> Result<(), String> + 'g;
/// The rows of what is to be shown, by their numbers.
type RowOf<'g> = dyn Fn(&mut SymState, &mut ProofStream<'_>, usize) -> Result<Row, String> + 'g;

/// Show something of the state `st` (`goal`), or show it in two cases, one after the other. Both begin with what is known in `st`; and only the thing shown is
/// taken on from them. (`Core.byCases`)
fn in_cases(ctx: &FnCtx<'_>, row: Option<&RowOf<'_>>, goal: &Goal<'_>, fuel: usize, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    sym_alike(st, stream)?;
    let cases = if fuel == 0 { None } else { pop_cases(row.is_some(), stream)? };
    let about = match cases {
        None => return goal(st, stream),
        Some(Cases::Either(k)) => {
            let choice = st.choices.get(k).cloned().ok_or("no such choice is known")?;
            for side in &choice.sides {
                let mut st = st.clone();
                suppose(choice.promised, ctx, side, &choice.env, &mut st, stream)?;
                in_cases(ctx, row, goal, fuel - 1, &mut st, stream)?;
            }
            return Ok(());
        }
        Some(Cases::Row(k)) => row.unwrap()(st, stream, k)?,
        Some(Cases::Split(r)) if r.max_var() <= st.nvars => r,
        Some(Cases::Split(_)) => return Err("split row references an unknown variable".to_string()),
    };
    for case in [about.clone(), r_sub(&r_const_i64(-1), &about)] {
        let mut st = st.clone();
        st.facts.push(case);
        in_cases(ctx, row, goal, fuel - 1, &mut st, stream)?;
    }
    Ok(())
}

/// Show something that has no rows of its own, in as many cases as the proof makes.
pub fn by_cases(ctx: &FnCtx<'_>, goal: &Goal<'_>, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    in_cases(ctx, None, goal, CASES_DEPTH, st, stream)
}

/// Show what an assertion says of `st`, of a part of it that is no `&&` in as many cases as the proof makes. Of `a || b` the proof says which is shown.
/// `promised`: a contract promises it; or else it is one of a place. (`Core.establish`)
pub fn check_fact(
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    promised: bool,
) -> Result<(), String> {
    let either = match joined(fact) {
        Some(("&&", a, b)) => {
            check_fact(ctx, a, env, st, stream, promised)?;
            return check_fact(ctx, b, env, st, stream, promised);
        }
        Some((_, a, b)) => Some((a, b)),
        None => None,
    };
    let Some((a, b)) = either else { return check_fact_atom(ctx, fact, env, st, stream, promised) };
    let goal = |st: &mut SymState, stream: &mut ProofStream<'_>| {
        let side = match stream.peek() {
            Some(ProofItem::Tag(name, _)) if name == "left" => a,
            Some(ProofItem::Tag(name, _)) if name == "right" => b,
            Some(_) => return Err("left or right is expected".to_string()),
            None => return Err("need disj\n".to_string()),
        };
        stream.pos += 1;
        check_fact(ctx, side, env, st, stream, promised)
    };
    in_cases(ctx, Some(&|st, stream, k| row_of(ctx, fact, env, st, stream, k)), &goal, CASES_DEPTH, st, stream)
}

/// Show a list of assertions of `st`, in cases of what is known if need be. (`Core.establishAll`)
pub fn check_facts(
    ctx: &FnCtx<'_>,
    facts: &[SExpr],
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
    promised: bool,
) -> Result<(), String> {
    by_cases(ctx, &|st, stream| facts.iter().try_for_each(|f| check_fact(ctx, f, env, st, stream, promised)), st, stream)
}

/// Take an assertion as known. A choice, `a || b`, is kept as it is said. The proof takes it apart where it uses it (`in_cases`). (`Core.suppose`)
pub fn suppose(
    promised: bool,
    ctx: &FnCtx<'_>,
    fact: &SExpr,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    match joined(fact) {
        Some(("&&", a, b)) => {
            suppose(promised, ctx, a, env, st, stream)?;
            suppose(promised, ctx, b, env, st, stream)
        }
        Some((_, a, b)) => {
            st.choices.push(Rc::new(Choice { promised, env: env.clone(), sides: [a.clone(), b.clone()] }));
            Ok(())
        }
        None => {
            let e = if env_nonneg_b(st, env) { small_prod(fact) } else { fact.clone() };
            match assertion(true, promised, ctx, &e, env, st, stream)? {
                Assertion::Rows(rows) => st.facts.extend_rows(rows),
                Assertion::Equation(x, y) => st.eqs.insert(0, (x, y)),
            }
            Ok(())
        }
    }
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
// Word-level specification evaluator (`weval`)
// ---------------------------------------------------------------------------

pub const WOWN: &[&str] = &["le_bytes", ".u16", ".u32", ".u64"];

pub fn is_wown(name: &str) -> bool {
    WOWN.contains(&name)
}

/// The word that a row is, as terms and a row.
fn row_word(tab: &WordTab, st: &SymState, r: &Row) -> WordSum {
    tab.row_terms(&st.known_div_rem, &st.var_to_term, r)
}

pub fn w_atom_id(tab: &WordTab, st: &SymState, r: &Row) -> Option<usize> {
    tab.find_sum(&row_word(tab, st, r))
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
    st.divided(r, m).map(|(q, _)| q)
}

pub fn w_low_of(st: &SymState, r: &Row, m: &Int) -> Option<Row> {
    if r.v.iter().all(|(_, c)| rem_floor_pos(c, m).is_zero()) {
        return Some(r_const(rem_floor_pos(&r.c, m)));
    }
    if known_nonneg(st, r) && st.facts.plain(&r_sub(&r_const(m - Int::one()), r)) {
        return Some(r.clone());
    }
    if *m == Int::from(W32_U64) && is_word32_row(st, r) {
        return Some(r.clone());
    }
    if let Some((_, rem)) = sym_split(&st.facts, r, m, &st.word32_vars) {
        return Some(rem);
    }
    let (g, left, n) = wrap_by(r, m);
    if let Some((_, rem)) = st.divided(&left, &n) {
        return Some(r_scale(&g, &rem));
    }
    if known_below(st, r, m) {
        return Some(r.clone());
    }
    None
}

pub fn w_high_of(st: &SymState, r: &Row) -> Option<Row> {
    let w32 = Int::from(W32_U64);
    let rh = r_high(r);
    if rh.c.is_zero() && rh.v.is_empty() && !r.v.is_empty() {
        if let Some((q, _)) = st.divided(r, &w32) {
            return Some(q);
        }
        return w_quot_of(st, r, &w32);
    }
    if r_word(r).v.is_empty() || (r_has_high(r) && is_word32_row(st, &r_word(r))) {
        return Some(rh);
    }
    if let Some((q, _)) = st.divided(r, &w32) {
        return Some(q);
    }
    w_quot_of(st, r, &w32)
}

fn w_hi_plus(tab: &WordTab, st: &SymState, r: &Row) -> Option<usize> {
    if r.c.is_positive() && r.c < Int::from(W32_U64) {
        let base = Row { c: Int::zero(), v: r.v.clone() };
        if known_nonneg(st, &base) {
            let a = w_atom_id(tab, st, r)?;
            let l = w_atom_id(tab, st, &base)?;
            let hq = w_high_of(st, &base)?;
            let h = w_atom_id(tab, st, &hq)?;
            let one = tab.find(&WordNode::Atom(r_word(&r_const_i64(1))))?;
            let m = tab.find(&WordNode::Bin(WordBinOp::Ult, a, l))?;
            let h1 = tab.find_sum(&WordSum::one(h).add(tab, &WordSum::one(one)))?;
            return tab.find(&WordNode::Sel(m, h1, h));
        }
    }
    None
}

/// The quotient of a number by `m`, where it is known; or, by 2^32 of a number below 2^64, its high word. (`Core.wquot`)
fn w_quot(tab: &WordTab, st: &SymState, r: &Row, m: &Int) -> Option<WVal> {
    let word = |r| w_hi_plus(tab, st, r).map(|i| WVal::Word(WordSum::one(i)));
    w_quot_of(st, r, m).map(WVal::Num).or_else(|| {
        (*m == Int::from(W32_U64) && w_nonneg(st, r) && st.facts.plain(&r_sub(&r_const_u64(M64_U64), r))).then(|| word(r)).flatten()
    })
}

/// The unknown the state has for the `w`-byte span at `r + off`, where it has one. (`Core.spanVar`)
fn span_var(ctx: &FnCtx<'_>, st: &SymState, r: usize, off: usize, w: usize) -> Option<Row> {
    let at = r_const_u64(off as u64);
    let given = |src: &SpecVal| match src {
        SpecVal::Buf(name) => ctx.arg_reg_idx_by_name.get(name) == Some(&r),
        SpecVal::InRun(k) => ctx.outs_list.get(*k).is_some_and(|o| o.base == r),
        _ => false,
    };
    st.spans.iter().find(|(_, src, o, w2)| *w2 == w && *o == at && given(src)).map(|(v, ..)| r_var(*v))
}

/// The unknown the state has for the byte at `r + off`, where it has one. (`Core.byteVar`)
fn byte_var(ctx: &FnCtx<'_>, st: &SymState, r: usize, off: usize) -> Option<Row> {
    span_var(ctx, st, r, off, 1)
}

/// Word `k` of the array whose address was in register `r`: a term of its own, a half of
/// eight bytes read as a number, a 4-byte span at `4 * k`, or four bytes read from a byte region. (`Core.inputWordId`)
fn w_input_word_id(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, r: usize, k: usize) -> Option<usize> {
    let eight = |c: usize| span_var(ctx, st, r, c, 8);
    tab.find(&WordNode::Input(r, k))
        .or_else(|| w_atom_id(tab, st, &eight(4 * k)?))
        .or_else(|| w_atom_id(tab, st, &w_high_of(st, &eight(4 * k.checked_sub(1)?)?)?))
        .or_else(|| w_atom_id(tab, st, &span_var(ctx, st, r, 4 * k, 4)?))
        .or_else(|| {
            let b0 = byte_var(ctx, st, r, 4 * k)?;
            let b1 = byte_var(ctx, st, r, 4 * k + 1)?;
            let b2 = byte_var(ctx, st, r, 4 * k + 2)?;
            let b3 = byte_var(ctx, st, r, 4 * k + 3)?;
            let k = Int::from(256);
            let row = r_add(
                &b0,
                &r_scale(
                    &k,
                    &r_add(&b1, &r_scale(&k, &r_add(&b2, &r_scale(&k, &b3)))),
                ),
            );
            w_atom_id(tab, st, &row)
        })
}

/// The word of a term; or, where no instruction made it, a word that is not followed: it keeps its place in a list, and justifies no operation, no argument and
/// no output. (`Core.wordValue`)
fn word_value(term: Option<usize>) -> WVal {
    term.map_or(WVal::AWord, |i| WVal::Word(WordSum::one(i)))
}

/// Word `k` of the array whose address was in register `r`, as a value: the term; or the number it was read as, where that is no term yet.
/// (`Core.entryWordValue`)
fn entry_word_value(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, r: usize, k: usize) -> WVal {
    if let Some(i) = w_input_word_id(ctx, tab, st, r, k) {
        return WVal::Word(WordSum::one(i));
    }
    span_var(ctx, st, r, 4 * k, 4).map_or(WVal::PWord(r, k), WVal::Num)
}

/// The words that an array of whole words is. (`WVal.toWords`)
fn to_words(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, v: WVal) -> Option<Vec<WVal>> {
    let (r, off, n) = match v {
        WVal::Run(r, n) => (r, 0, n),
        WVal::Part(r, off, n) => (r, off, n),
        WVal::WBytes(l) => return Some(l),
        _ => return None,
    };
    if off % 4 != 0 || n % 4 != 0 {
        return None;
    }
    let mut words = Vec::new();
    words.try_reserve_exact(n / 4).ok()?;
    words.extend((0..n / 4).map(|k| entry_word_value(ctx, tab, st, r, off / 4 + k)));
    Some(words)
}

/// The four bytes from the place `k` on of an array, as a word. (`Core.wordOf`)
fn word_of(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, k: usize, v: &WVal) -> Option<WVal> {
    let ends_in = |len: &Row| st.facts.plain(&r_sub(len, &r_const(Int::from(k) + 4)));
    let word = |r: usize, at: usize| (at % 4 == 0).then(|| entry_word_value(ctx, tab, st, r, at / 4));
    match v {
        WVal::Run(r, n) if k.checked_add(4)? <= *n => word(*r, k),
        WVal::Part(r, off, n) if k.checked_add(4)? <= *n => word(*r, off + k),
        WVal::Region(r, l) if ends_in(&l.row()) => word(*r, k),
        WVal::Span(r, off, len) if ends_in(len) => word(*r, number(off)?.to_usize()?.checked_add(k)?),
        WVal::WBytes(l) if k % 4 == 0 => l.get(k / 4).cloned(),
        _ => None,
    }
}

/// Is this a word, or a word that is not followed? (`WVal.isWord`)
fn is_word(tab: &WordTab, st: &SymState, v: &WVal) -> bool {
    matches!(v, WVal::AWord | WVal::PWord(..)) || w_to_word_exact(tab, st, v).is_some()
}

/// The places that are replaced are of more than one byte. (`SExpr.wide`)
fn is_wide(puts: &[SExpr]) -> bool {
    puts.first().and_then(|p| parts(p, "call")).is_some_and(|c| c.len() == 2 && c[0].as_atom().and_then(view_width).is_some())
}

/// The words with some of them replaced, each at its place `.u32(k)`. (`Core.wputWords`)
fn w_put_words(tab: &WordTab, st: &SymState, mut words: Vec<WVal>, puts: &[SExpr], ev: impl Fn(&SExpr) -> Option<WVal>) -> Option<Vec<WVal>> {
    if puts.len() % 2 != 0 {
        return None;
    }
    for put in puts.chunks_exact(2) {
        let [f, k] = parts(&put[0], "call")? else { return None };
        let (WVal::Int(k), v) = (ev(k)?, ev(&put[1])?) else { return None };
        let k = k.to_usize().filter(|k| k % 4 == 0 && f.as_atom() == Some(".u32") && is_word(tab, st, &v))?;
        *words.get_mut(k / 4)? = v;
    }
    Some(words)
}

/// What a name stands for, where words are spoken of: a number, or an array as it was at entry. (`SVal.onWords`)
fn on_words(ctx: &FnCtx<'_>, v: &SpecVal) -> WVal {
    match v {
        SpecVal::Row(r) => WVal::Num(r.clone()),
        SpecVal::InRun(w) => ctx.out_size(*w).map_or(WVal::Other, |n| WVal::Run(ctx.outs_list[*w].base, n)),
        SpecVal::Buf(name) => {
            let given = ctx.arg_reg_idx_by_name.get(name).and_then(|r| ctx.regions_list.iter().find(|(base, _)| base == r));
            given.map_or(WVal::Other, |&(r, len)| match len {
                RegionLen::Const(n) => WVal::Run(r, n),
                RegionLen::Reg(_, 1) => WVal::Region(r, len),
                RegionLen::Reg(..) => WVal::Other,
            })
        }
        _ => WVal::Other,
    }
}

/// The same names, where words are spoken of.
pub fn names_on_words(ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>) -> HashMap<String, WVal> {
    env.iter().map(|(x, v)| (x.clone(), on_words(ctx, v))).collect()
}

/// The names of the contract, where it speaks of words.
pub fn w_env(ctx: &FnCtx<'_>) -> HashMap<String, WVal> {
    names_on_words(ctx, &ctx.env)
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
        "-64" => if !a.is_negative() && !b.is_negative() {
            let m = pow2(64);
            Some(WVal::Int((a + (&m - Int::one()) * b) % m))
        } else { None },
        ">>>" => if !a.is_negative() && *a < pow2(64) && !b.is_negative() && *b <= Int::from(64) {
            Some(WVal::Int(Int::from(a.to_u64()?.rotate_right(b.to_u32()? % 64))))
        } else { None },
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
            if m.is_zero() && known_nonneg(st, r) {
                return Some(WVal::Num(r.clone()));
            }
            if let Some(kv) = known_bin(st, KnownBinOp::Or, r, &r_const(m.clone())) {
                return Some(WVal::Num(kv));
            }
            if !m.is_negative() && known_nonneg(st, r) {
                let cm = r_const(m.clone());
                if crate::step::disjoint_or(st, r, &cm) || crate::step::disjoint_or(st, &cm, r) {
                    return Some(WVal::Num(r_add(r, &cm)));
                }
            }
            None
        }
        "&" => {
            if m.is_zero() && known_nonneg(st, r) {
                return Some(WVal::Num(r_const_i64(0)));
            }
            if let Some(kv) = known_bin(st, KnownBinOp::And, r, &r_const(m.clone())) {
                return Some(WVal::Num(kv));
            }
            if let Some((0, w)) = mask_span(m) {
                if known_nonneg(st, r) {
                    return w_low_of(st, r, &pow2(w)).map(WVal::Num);
                }
            }
            None
        }
        "^" => {
            if m.is_zero() && known_nonneg(st, r) {
                Some(WVal::Num(r.clone()))
            } else {
                known_bin_eq(st, KnownBinOp::Xor, r, &r_const(m.clone())).map(WVal::Num)
            }
        }
        _ => None,
    }
}

/// A byte of a run as a number: the unknown the state has for it, where it has one.
pub fn byte_num(ctx: &FnCtx<'_>, st: &SymState, w: WVal) -> WVal {
    match w {
        WVal::PByte(r, off) => byte_var(ctx, st, r, off).map_or(w, WVal::Num),
        WVal::PWord(..) => WVal::AWord,
        w => w,
    }
}

/// The unknown the state has for the byte at `r + off`, where it has one.
pub fn byte_num_at(ctx: &FnCtx<'_>, st: &SymState, r: usize, off: &Row) -> Option<WVal> {
    for (v, src, o, w) in &st.spans {
        if *w == 1 && r_same_row(&st.facts, o, off) {
            if let SpecVal::Buf(name) = src {
                if ctx.arg_reg_idx_by_name.get(name) == Some(&r) {
                    return Some(WVal::Num(r_var(*v)));
                }
            }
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
            let xv = byte_num(ctx, st, weval(ctx, tab, st, wenv, &items[2], fuel - 1)?);
            let yv = byte_num(ctx, st, weval(ctx, tab, st, wenv, &items[3], fuel - 1)?);
            if op == "+32" {
                let x = w_to_word_mod(tab, st, &xv)?;
                let y = w_to_word_mod(tab, st, &yv)?;
                return Some(WVal::Word(x.add(tab, &y)));
            }
            if op == "-32" {
                let x = w_to_word_mod(tab, st, &xv)?;
                if let WVal::Int(k) = &yv {
                    if k.is_negative() { return None; }
                    let c = rem_u64_pos(&(-k), W32_U64);
                    return Some(WVal::Word(x.add(tab, &WordSum::of_row(r_const_u64(c)))));
                }
                let y = w_to_word_mod(tab, st, &yv)?;
                return Some(WVal::Word(x.add(tab, &y.scale(tab, u32::MAX))));
            }
            if op == "*32" {
                if let WVal::Int(n) = &xv {
                    if n.is_negative() { return None; }
                    let y = w_to_word_mod(tab, st, &yv)?;
                    return Some(WVal::Word(y.scale(tab, rem_u64_pos(n, W32_U64) as u32)));
                }
                if let WVal::Int(n) = &yv {
                    if n.is_negative() { return None; }
                    let x = w_to_word_mod(tab, st, &xv)?;
                    return Some(WVal::Word(x.scale(tab, rem_u64_pos(n, W32_U64) as u32)));
                }
                let x = w_to_word_mod(tab, st, &xv)?;
                let y = w_to_word_mod(tab, st, &yv)?;
                let pair = tab.find_sum(&x).zip(tab.find_sum(&y)).map(|(a, b)| (a.min(b), a.max(b)));
                return Some(word_value(pair.and_then(|(a, b)| tab.find(&WordNode::Bin(WordBinOp::Mul, a, b)))));
            }
            if op == ">>>32" {
                let xs = w_to_word_exact(tab, st, &xv)?;
                let WVal::Int(n_bi) = &yv else { return None };
                let n = n_bi.to_u32().filter(|&n| n <= 32)?;
                if n == 0 || n == 32 {
                    return Some(WVal::Word(xs));
                }
                return Some(word_value(tab.find_sum(&xs).and_then(|a| tab.find(&WordNode::Shift(WordShiftOp::Rotr, a, n)))));
            }
            if op == ">>32" {
                let xs = w_to_word_exact(tab, st, &xv)?;
                let WVal::Int(n_bi) = &yv else { return None };
                let n = n_bi.to_u32().filter(|&n| n < 32)?;
                return Some(word_value(tab.find_sum(&xs).and_then(|a| tab.find(&WordNode::Shift(WordShiftOp::Shr, a, n)))));
            }
            if op == "+64" {
                return match (&xv, &yv) {
                    (WVal::Int(a), WVal::Int(b)) if !a.is_negative() && !b.is_negative() => {
                        Some(WVal::Int((a + b) % pow2(64)))
                    }
                    (WVal::Counter(cr), WVal::Int(m)) if !m.is_negative() => Some(WVal::Counter(
                        if m.is_zero() { cr.clone() } else { r_add(cr, &r_const(m.clone())) },
                    )),
                    (WVal::Num(r), WVal::Int(m)) if !m.is_negative() && w_nonneg(st, r) => Some(WVal::Counter(
                        if m.is_zero() { r.clone() } else { r_add(r, &r_const(m.clone())) },
                    )),
                    _ => None,
                };
            }
            if let WVal::Int(m) = &yv {
                if op == "%" && *m == Int::from(W32_U64) {
                    return w_to_word_mod(tab, st, &xv).map(WVal::Word);
                }
                if op == "%" && *m == pow2(64) {
                    return w_to_counter(tab, st, &xv).map(WVal::Counter);
                }
                if let ("/", WVal::Counter(r), true) = (op, &xv, *m == Int::from(W32_U64)) {
                    let high = w_high_of(st, r).and_then(|q| w_atom_id(tab, st, &q));
                    return high.or_else(|| w_hi_plus(tab, st, r)).map(|i| WVal::Word(WordSum::one(i)));
                }
            }
            if matches!(op, "^" | "&" | "|") && (matches!(xv, WVal::Word(_)) || matches!(yv, WVal::Word(_))) {
                let x = w_to_word_exact(tab, st, &xv)?;
                let y = w_to_word_exact(tab, st, &yv)?;
                let pair = || tab.find_sum(&x).zip(tab.find_sum(&y)).map(|(a, b)| (a.min(b), a.max(b)));
                return match op {
                    "^" => Some(word_value(pair().and_then(|(a, b)| tab.find(&WordNode::Bin(WordBinOp::Xor, a, b))))),
                    "&" => Some(word_value(pair().and_then(|(a, b)| tab.find(&WordNode::Bin(WordBinOp::Band, a, b))))),
                    "|" => Some(match pair().and_then(|(a, b)| tab.find(&WordNode::Bin(WordBinOp::Band, a, b))) {
                        Some(c) => WVal::Word(x.add(tab, &y).add(tab, &WordSum::one(c).scale(tab, u32::MAX))),
                        None => WVal::AWord,
                    }),
                    _ => None,
                };
            }
            let ax = w_word_as_num(tab, st, &xv)?;
            let by = w_word_as_num(tab, st, &yv)?;
            match (&ax, &by) {
                (WVal::Int(a), WVal::Int(b)) => w_int_bin(op, a, b),
                (WVal::Num(r), WVal::Int(m)) => match op {
                    "*" if !m.is_negative() => Some(WVal::Num(r_scale(m, r))),
                    "%" if m.is_positive() => w_low_of(st, r, m).map(WVal::Num),
                    "/" if m.is_positive() => w_quot(tab, st, r, m),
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
                        if xr == yr && known_nonneg(st, xr) {
                            Some(WVal::Num(xr.clone()))
                        } else {
                            known_bin(st, KnownBinOp::Or, xr, yr).map(WVal::Num)
                        }
                    }
                    "&" => {
                        if xr == yr && known_nonneg(st, xr) {
                            Some(WVal::Num(xr.clone()))
                        } else {
                            known_bin(st, KnownBinOp::And, xr, yr).map(WVal::Num)
                        }
                    }
                    "^" => {
                        if xr == yr && known_nonneg(st, xr) {
                            Some(WVal::Num(r_const_i64(0)))
                        } else {
                            known_bin_eq(st, KnownBinOp::Xor, xr, yr).map(WVal::Num)
                        }
                    }
                    _ => w_num_op(st, op, xr, yr),
                },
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
                (WVal::Run(r, n), WVal::Num(k)) => {
                    if st.facts.plain(k)
                        && st.facts.plain(&r_sub(&r_const_i64((*n as i64) - 1), k))
                    {
                        byte_num_at(ctx, st, *r, k)
                    } else {
                        None
                    }
                }
                (WVal::Part(r, off, n), WVal::Int(k)) => {
                    let ku = k.to_usize()?;
                    if ku < *n { Some(WVal::PByte(*r, off + ku)) } else { None }
                }
                (WVal::Part(r, off, n), WVal::Num(k)) => {
                    if st.facts.plain(k)
                        && st.facts.plain(&r_sub(&r_const_i64((*n as i64) - 1), k))
                    {
                        byte_num_at(ctx, st, *r, &r_add(&r_const_u64(*off as u64), k))
                    } else {
                        None
                    }
                }
                (WVal::Region(r, l), WVal::Int(k)) => {
                    let ku = k.to_usize()?;
                    if st.facts.plain(&r_sub(&l.row(), &r_const_u64((ku + 1) as u64))) {
                        Some(WVal::PByte(*r, ku))
                    } else {
                        None
                    }
                }
                (WVal::Region(r, l), WVal::Num(k)) => {
                    if st.facts.plain(k)
                        && st.facts.plain(&r_sub(&l.row(), &r_add(k, &r_const_u64(1))))
                    {
                        byte_num_at(ctx, st, *r, k)
                    } else {
                        None
                    }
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
                (WVal::Span(r, off_r, slen_r), WVal::Num(k)) => {
                    if st.facts.plain(k)
                        && st.facts.plain(&r_sub(slen_r, &r_add(k, &r_const_u64(1))))
                    {
                        byte_num_at(ctx, st, *r, &r_add(off_r, k))
                    } else {
                        None
                    }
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
                    WVal::WBytes(l) => Some(WVal::Int(Int::from(4 * l.len()))),
                    _ => None,
                };
            }
            if is_wown(fn_nm) {
                let vs: Vec<WVal> = vs.into_iter().map(|v| byte_num(ctx, st, v)).collect();
                return match (fn_nm, vs.as_slice()) {
                    ("le_bytes", [WVal::Int(n), WVal::List(l)]) if *n == Int::from(4) && l.iter().all(|v| is_word(tab, st, v)) => Some(WVal::WBytes(l.clone())),
                    (".u32", [v, WVal::Int(k)]) => word_of(ctx, tab, st, k.to_usize()?, v),
                    _ => None,
                };
            }
            if st.known_calls.has_fn(fn_nm) {
                let bvs: Vec<WVal> = vs.iter().map(|v| byte_num(ctx, st, v.clone())).collect();
                if let Some(ks) = flat_keys(tab, st, &bvs) {
                    if let Some(ids) = st.known_calls.find(&st.facts, fn_nm, &ks, |_, a, b| same_keys(ctx, tab, st, a, b)) {
                        return Some(WVal::of_ids(ids));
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
            if is_wide(&items[2..]) {
                let words = to_words(ctx, tab, st, weval(ctx, tab, st, wenv, &items[1], fuel - 1)?)?;
                return w_put_words(tab, st, words, &items[2..], |e| weval(ctx, tab, st, wenv, e, fuel - 1)).map(WVal::WBytes);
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
                        WVal::WBytes(l) if i % 4 == 0 && j % 4 == 0 && j / 4 <= l.len() => Some(WVal::WBytes(l[i / 4..j / 4].to_vec())),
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
        _ => None,
    }
}

fn w_nonneg(st: &SymState, r: &Row) -> bool {
    let parts = || {
        let known = |i: usize| st.word32_vars.contains(&i) || st.facts.plain(&r_var(i));
        !r.c.is_negative() && r.v.iter().all(|(i, c)| !c.is_negative() && known(*i))
    };
    st.facts.plain(r) || (st.facts.plain(&r_word(r)) && st.facts.plain(&r_high(r))) || parts()
}

fn w_to_word_mod(tab: &WordTab, st: &SymState, v: &WVal) -> Option<WordSum> {
    match v {
        WVal::Word(w) => Some(w.clone()),
        WVal::Int(n) if !n.is_negative() => Some(WordSum::of_row(r_word(&r_const(n.clone())))),
        WVal::Num(r) if w_nonneg(st, r) => Some(row_word(tab, st, r)),
        WVal::Counter(r) => Some(row_word(tab, st, r)),
        _ => None,
    }
}

fn w_to_word_exact(tab: &WordTab, st: &SymState, v: &WVal) -> Option<WordSum> {
    match v {
        WVal::Word(w) => Some(w.clone()),
        WVal::Int(n) if !n.is_negative() && *n < Int::from(W32_U64) => {
            Some(WordSum::of_row(r_word(&r_const(n.clone()))))
        }
        WVal::Num(r) if w_nonneg(st, r) && (is_word32_row(st, r) || st.facts.plain(&r_sub(&r_const_u64(W32_U64 - 1), r))) => {
            Some(row_word(tab, st, r))
        }
        _ => None,
    }
}

fn w_word_as_num(tab: &WordTab, st: &SymState, v: &WVal) -> Option<WVal> {
    match v {
        WVal::Word(ws) => match tab.arr.get(tab.find_sum(ws)?) {
            Some(WordNode::Atom(r)) if is_word32_row(st, r) => Some(WVal::Num(r.clone())),
            _ => None,
        },
        WVal::Counter(r) => st.facts.plain(&r_sub(&r_const_u64(M64_U64), r)).then(|| WVal::Num(r.clone())),
        _ => Some(v.clone()),
    }
}

/// A number that is not below zero, as the counter that it is modulo 2^64. (`Core.toCounter`)
fn w_to_counter(tab: &WordTab, st: &SymState, v: &WVal) -> Option<Row> {
    match v {
        WVal::Counter(r) => Some(r.clone()),
        WVal::Int(n) if !n.is_negative() => Some(r_const(n.clone())),
        WVal::Num(r) if w_nonneg(st, r) => Some(r.clone()),
        WVal::Word(_) => match w_word_as_num(tab, st, v)? {
            WVal::Num(r) => Some(r),
            _ => None,
        },
        _ => None,
    }
}

fn word_ids(tab: &WordTab, st: &SymState, xs: &[WVal]) -> Option<Vec<usize>> {
    xs.iter().map(|it| w_to_word_exact(tab, st, it).and_then(|ws| tab.find_sum(&ws))).collect()
}

fn flat_word_key(tab: &WordTab, st: &SymState, w: &WordSum) -> FlatKey {
    let wf = w.flat(tab);
    if wf.ts.is_empty() {
        if wf.row.v.is_empty() {
            FlatKey::Num(r_const(rem_floor_pos(&wf.row.c, &Int::from(W32_U64))))
        } else if is_word32_row(st, &wf.row) {
            FlatKey::Num(wf.row)
        } else {
            FlatKey::Word(wf)
        }
    } else if wf.ts.len() == 1 && wf.ts[0].1 == 1 && wf.row == r_const_i64(0) {
        match st.tab.arr.get(wf.ts[0].0) {
            Some(WordNode::Atom(r)) if is_word32_row(st, r) => FlatKey::Num(r.clone()),
            _ => FlatKey::Word(wf),
        }
    } else {
        FlatKey::Word(wf)
    }
}

pub fn flat_key(tab: &WordTab, st: &SymState, v: &WVal) -> Option<FlatKey> {
    match v {
        WVal::Int(n) => Some(FlatKey::Num(r_const(n.clone()))),
        WVal::Num(r) => Some(FlatKey::Num(r.clone())),
        WVal::Counter(r) => match w_low_of(st, r, &pow2(64)) {
            Some(r2) => Some(FlatKey::Num(r2)),
            None => Some(FlatKey::Counter(r.clone())),
        },
        WVal::Word(w) => Some(flat_word_key(tab, st, w)),
        WVal::List(xs) => word_ids(tab, st, xs).map(FlatKey::Words),
        WVal::Span(r, o, l) => Some(FlatKey::Span(*r, o.clone(), l.clone())),
        WVal::Region(r, lr) => Some(FlatKey::Span(*r, r_const_i64(0), lr.row())),
        WVal::Run(r, n) => Some(FlatKey::Span(*r, r_const_i64(0), r_const_u64(*n as u64))),
        WVal::Part(r, off, n) => {
            Some(FlatKey::Span(*r, r_const_u64(*off as u64), r_const_u64(*n as u64)))
        }
        WVal::WBytes(l) => word_ids(tab, st, l).map(FlatKey::WBytes),
        _ => None,
    }
}

pub fn flat_keys(tab: &WordTab, st: &SymState, vs: &[WVal]) -> Option<Vec<FlatKey>> {
    vs.iter().map(|v| flat_key(tab, st, v)).collect()
}

pub fn key_ok(k: &FlatKey, nvars: usize, ntab: usize) -> bool {
    match k {
        FlatKey::Num(r) | FlatKey::Counter(r) => r.max_var() <= nvars,
        FlatKey::Word(w) => w.ts.iter().all(|&(i, _)| i < ntab) && w.row.max_var() <= nvars,
        FlatKey::Words(ids) | FlatKey::WBytes(ids) => ids.iter().all(|&i| i < ntab),
        FlatKey::Span(_, o, l) => o.max_var() <= nvars && l.max_var() <= nvars,
    }
}

/// Two keys are one thing. (`Core.sameKey`)
pub fn same_key(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, a: &FlatKey, b: &FlatKey) -> bool {
    let facts = &st.facts;
    match (a, b) {
        (FlatKey::WBytes(ids), FlatKey::Span(r, at, len)) | (FlatKey::Span(r, at, len), FlatKey::WBytes(ids)) => {
            // (words, and a part of an array as it was at entry: that is these words)
            let (Some(at), Some(len)) = (number(at).and_then(ToPrimitive::to_usize), number(len)) else { return false };
            at % 4 == 0 && *len == Int::from(4 * ids.len()) && ids.iter().enumerate().all(|(k, id)| w_input_word_id(ctx, tab, st, *r, at / 4 + k) == Some(*id))
        }
        (FlatKey::Num(x), FlatKey::Num(y)) | (FlatKey::Counter(x), FlatKey::Counter(y)) => {
            r_same_row(facts, x, y)
        }
        (FlatKey::Word(x), FlatKey::Word(y)) => x.ts == y.ts && r_same_row(facts, &x.row, &y.row),
        (FlatKey::Num(r), FlatKey::Word(w)) | (FlatKey::Word(w), FlatKey::Num(r)) => {
            if !is_word32_row(st, r) {
                return false;
            }
            let rw = st.tab.row_terms(&st.known_div_rem, &st.var_to_term, r).flat(tab);
            rw.ts == w.ts && r_same_row(facts, &rw.row, &w.row)
        }
        (FlatKey::Span(r1, o1, l1), FlatKey::Span(r2, o2, l2)) => {
            r1 == r2 && r_same_row(facts, o1, o2) && r_same_row(facts, l1, l2)
        }
        _ => a == b,
    }
}

pub fn same_keys(ctx: &FnCtx<'_>, tab: &WordTab, st: &SymState, ks1: &[FlatKey], ks2: &[FlatKey]) -> bool {
    ks1.len() == ks2.len() && ks1.iter().zip(ks2.iter()).all(|(a, b)| same_key(ctx, tab, st, a, b))
}

/// What a definition was used with, as a key: a number, or a part of an array as it was at entry. (`SVal.key?`)
pub fn key_of(ctx: &FnCtx<'_>, v: &SpecVal) -> Option<FlatKey> {
    let base = |a: &String| ctx.arg_reg_idx_by_name.get(a).copied();
    Some(match v {
        SpecVal::Row(r) => FlatKey::Num(r.clone()),
        SpecVal::Buf(a) => FlatKey::Span(base(a)?, r_const_i64(0), ctx.buf_len.get(a)?.clone()),
        SpecVal::Slice(a, off, len) => FlatKey::Span(base(a)?, off.clone(), len.clone()),
        SpecVal::InRun(w) => ctx.outs_list.get(*w).map(|o| FlatKey::Span(o.base, r_const_i64(0), o.len.row()))?,
        SpecVal::InSlice(w, off, len) => ctx.outs_list.get(*w).map(|o| FlatKey::Span(o.base, off.clone(), len.clone()))?,
        _ => return None,
    })
}

/// How many things the proof may do at one point, at most.
pub const KNOWN: usize = 200;

/// A row that the proof gives is shown to follow from the facts, in cases if need be, and joins them. It speaks only of unknowns that are in use.
pub fn with_row(ctx: &FnCtx<'_>, g: &Row, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    if g.max_var() > st.nvars {
        return Err("a row the proof gives speaks of an unknown that is not in use".to_string());
    }
    by_cases(ctx, &|st, stream| entail(&st.facts, g, stream), st, stream)?;
    st.facts.push(g.clone());
    Ok(())
}

/// The rows that the proof gives here; `next` ends them.
pub fn sym_know(ctx: &FnCtx<'_>, st: &mut SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    for _ in 0..KNOWN {
        let Some(ProofItem::Know(g)) = stream.peek() else {
            pop_next(stream);
            break;
        };
        stream.pos += 1;
        with_row(ctx, g, st, stream)?;
    }
    Ok(())
}

/// `next`: what the proof does next is meant for a later point.
pub fn pop_next(stream: &mut ProofStream<'_>) {
    if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "next") {
        stream.pos += 1;
    }
}

/// The run given to write of that name: which it is, and its length. (`Core.findOutNamed`)
pub(crate) fn find_out_run(ctx: &FnCtx<'_>, name: &str) -> Option<(usize, RegionLen)> {
    let w = ctx.outs_list.iter().position(|o| o.name == name)?;
    Some((w, ctx.outs_list[w].len))
}

/// The terms of the words that a value is; of a copy of an input, only where it is no longer than what the function writes.
/// (`Core.promisedWords`)
fn promised_words(ctx: &FnCtx<'_>, st: &SymState, v: WVal) -> Option<Vec<usize>> {
    if let WVal::Run(_, n) | WVal::Part(_, _, n) = &v {
        (0..ctx.outs_list.len()).filter_map(|w| ctx.out_size(w)).find(|size| n <= size)?;
    }
    word_ids(&st.tab, st, &to_words(ctx, &st.tab, st, v)?)
}

/// The `n` bytes from the place `at` on are the words that `value` gives: worked out on the terms, these are as many, and each is the term that is known to
/// stand there. (`Core.wordsStandAt`)
pub(crate) fn words_stand_at(ctx: &FnCtx<'_>, names: &HashMap<String, WVal>, st: &SymState, (area, at, n): (Area, &Int, usize), value: &SExpr) -> bool {
    let words = weval(ctx, &st.tab, st, names, value, 1000).and_then(|v| promised_words(ctx, st, v));
    words.is_some_and(|ids| ids.len() * 4 == n && ids.iter().enumerate().all(|(k, id)| st.word_at(area, &(at + 4 * k)) == Some(*id)))
}

/// All the promised bytes occupy the specified words of the output. (`Core.symEnsureBytesW`)
pub fn check_ensure_bytes_w(ctx: &FnCtx<'_>, st: &SymState, (run, lo, hi, value): &(String, SExpr, SExpr, SExpr)) -> bool {
    let (None, Some((w, RegionLen::Const(n))), Some(a), Some(b)) = (&ctx.fn_decl.result, find_out_run(ctx, run), sexpr_num(lo), sexpr_num(hi)) else { return false };
    a % 4 == 0 && a <= b && (b - a) % 4 == 0 && b <= n && words_stand_at(ctx, &w_env(ctx), st, (Area::Out(w), &Int::from(a), b - a), value)
}

/// Is an array to be known by its words from here on, or is this to be shown by them? The proof says `t words` or `t value` at each such point. It is a
/// choice of a way and no assumption: a word of an array is a read of it. (`Core.popWords`)
pub fn pop_words(stream: &mut ProofStream<'_>) -> Result<bool, String> {
    let by_words = match stream.peek() {
        Some(ProofItem::Tag(tag, _)) if tag == "words" => true,
        Some(ProofItem::Tag(tag, _)) if tag == "value" => false,
        _ => return Err("the proof has to say here whether an array is known by its words".to_string()),
    };
    stream.pos += 1;
    Ok(by_words)
}

// ---------------------------------------------------------------------------
// Place / loop invariant helpers (`wrote` range)
// ---------------------------------------------------------------------------

/// So many uses of definitions may be opened one inside another. (`Core.DEEP`)
pub const DEEP: usize = 64;

pub const NO_NUMBER: &str = "a number is expected (or a use of a definition whose value is held)";

/// So many things deep a list is followed: a `let`, an `if` or the use of a definition each. (`Core.LIST`)
pub const LIST: usize = 100;

/// A name of the language itself, which no definition has. (`Contract.native`)
pub fn is_native(name: &str) -> bool {
    name == "len" || is_wown(name)
}

/// Does `st` hold any specification call value (scalar or sequence) that `filled_bytes` can match via `expand_eq`?
pub fn has_seq_held(st: &SymState) -> bool {
    !held_values(st).is_empty()
}

pub(crate) fn peel_puts(mv: &SpecVal) -> (SpecVal, Vec<(Row, Row)>) {
    let mut cur = mv;
    let mut puts = Vec::new();
    while let SpecVal::Put(base, o, v) = cur {
        puts.push((o.clone(), v.clone()));
        cur = base;
    }
    (cur.clone(), puts)
}

/// Is the value made of what a definition gives of which `which` is so? (Of `SVal.uses`)
fn made_of(v: &SpecVal, which: &impl Fn(&str) -> bool) -> bool {
    match v {
        SpecVal::MutCall(_, f, args) => which(f) || args.iter().any(|v| made_of(v, which)),
        SpecVal::Put(base, _, _) => made_of(base, which),
        _ => false,
    }
}

/// A value inside the text of a promise on an array that holds `act_base`: a use of a definition is the part of `act_base` that it is, where it is one. Where
/// it is none, but its text comes to a definition that `act_base` is made of, the text is followed, through its `let`s to its last value.
/// (`Core.evalMutArg`, `Core.throughLets`)
fn eval_mut_arg(
    ctx: &FnCtx<'_>, act_base: &SpecVal, fuel: usize, st: &mut SymState, raw: SpecVal, hi: Option<Int>, stream: &mut ProofStream<'_>,
) -> Result<SpecVal, String> {
    let (true, SpecVal::Call(f, args)) = (fuel > 0, &raw) else { return argument_v(ctx, st, raw, hi, Some(stream)) };
    if let Some(found) = find_any_mut_call_in(&st.facts, f, args, act_base) {
        return Ok(found);
    }
    let follow = |d: &&DefDecl| d.params.len() == args.len() && !uses(&d.body, f) && made_of(act_base, &|g| comes_to(ctx, g, &d.body));
    let Some(def) = ctx.defs.get(f).filter(follow) else { return argument_v(ctx, st, raw, hi, Some(stream)) };
    let mut env: HashMap<String, SpecVal> = def.params.iter().cloned().zip(args.iter().cloned()).collect();
    let mut text = &def.body;
    while let Some([x, e, rest]) = parts(text, "let") {
        let (v, hi) = eval_sexpr_mode(ctx, e, &env, st, Some(stream), false)?;
        let v = eval_mut_arg(ctx, act_base, fuel - 1, st, v, hi, stream)?;
        env.insert(x.as_atom().ok_or("malformed let name")?.to_string(), v);
        text = rest;
    }
    let (v, hi) = eval_sexpr_mode(ctx, text, &env, st, Some(stream), false)?;
    eval_mut_arg(ctx, act_base, fuel - 1, st, v, hi, stream)
}

fn eval_mut_arg_list(
    ctx: &FnCtx<'_>, act_base: &SpecVal, arg_exprs: &[SExpr], env: &HashMap<String, SpecVal>, st: &mut SymState, stream: &mut ProofStream<'_>,
) -> Result<Vec<SpecVal>, String> {
    let mut out = Vec::with_capacity(arg_exprs.len());
    for a in arg_exprs {
        let (raw, hi) = eval_sexpr_mode(ctx, a, env, st, Some(stream), false)?;
        out.push(eval_mut_arg(ctx, act_base, DEEP, st, raw, hi, stream)?);
    }
    Ok(out)
}

#[derive(Copy, Clone)]
pub enum MutMode<'a> {
    Spec(&'a SpecVal),
    Place(bool),
}

/// A list by its text, and what the names in it stand for.
pub type NamedList<'e> = (Vec<(String, SpecVal)>, &'e SExpr);

/// What an expression is that is followed as one value: a value, or from here on a list by its text.
pub enum Followed<'e> {
    Value(SpecVal),
    List(NamedList<'e>),
}

/// An expression that gives `n` bytes, followed as one value: through `let`, `if` and the definitions it uses, until it is a value or a list.
pub fn eval_mut<'e>(
    ctx: &'e FnCtx<'_>,
    n: usize,
    mode: MutMode<'_>,
    fuel: usize,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    e: &'e SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<Followed<'e>, String> {
    if fuel == 0 {
        return Err("mutable byte-list expression exceeded expansion depth".to_string());
    }
    let items = e.as_list().unwrap_or(&[]);
    match items.first().and_then(|x| x.as_atom()).unwrap_or("") {
        "name" | "slice" => match eval_sexpr(ctx, e, env, st, Some(stream))? {
            SpecVal::Call(..) => Err("a mutable byte-list expression expects a byte list".to_string()),
            v if ctx.has_len(&v, n) => Ok(Followed::Value(v)),
            _ => Err("a mutable byte-list expression expects a byte list of the run's length".to_string()),
        },
        "let" if items.len() == 4 => {
            let x = items[1].as_atom().ok_or("malformed let name")?;
            let (raw_v, hi) = eval_sexpr_mode(ctx, &items[2], env, st, Some(stream), false)?;
            let bound_v = match mode {
                MutMode::Spec(act_base) => eval_mut_arg(ctx, act_base, DEEP, st, raw_v, hi, stream)?,
                MutMode::Place(_) => argument_v(ctx, st, raw_v, hi, Some(stream))?,
            };
            let mut inner = env.clone();
            inner.insert(x.to_string(), bound_v);
            eval_mut(ctx, n, mode, fuel - 1, &inner, st, &items[3], stream)
        }
        "ifx" if items.len() == 4 => match eval_cond_val_mode(ctx, &items[1], env, st, stream, false)? {
            CondVal::Bool(t) => eval_mut(
                ctx,
                n,
                mode,
                fuel - 1,
                env,
                st,
                if t { &items[2] } else { &items[3] },
                stream,
            ),
            CondVal::Bit(r) => {
                let lt = is_below(&st.facts, &r, &r_const_i64(1), stream)?;
                eval_mut(
                    ctx,
                    n,
                    mode,
                    fuel - 1,
                    env,
                    st,
                    if lt { &items[3] } else { &items[2] },
                    stream,
                )
            }
        },
        "with" if items.len() >= 2 => {
            let base_mode = match mode {
                MutMode::Spec(ab) => MutMode::Spec(ab),
                MutMode::Place(_) => MutMode::Place(false),
            };
            let base = eval_mut(ctx, n, base_mode, fuel - 1, env, st, &items[1], stream)?;
            let ps = eval_arguments(ctx, &items[2..], env, st, Some(stream))?;
            let Followed::Value(base) = base else {
                return Err("places are replaced in what is a list in the end: say the list with the new things in it".to_string());
            };
            apply_puts(st, n as u128, base, &ps, stream).map(Followed::Value)
        }
        "call" if items.len() >= 2 => {
            let f = items[1].as_atom().ok_or("malformed call name")?;
            if is_native(f) {
                return Ok(Followed::List((in_order(env), e)));
            }
            match mode {
                MutMode::Place(false) => {
                    Err("a place says that an array holds what a definition gives, with places replaced: a definition has to give all of it".to_string())
                }
                MutMode::Place(true) => {
                    let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
                    let vs = eval_arguments(ctx, &items[2..], env, st, Some(stream))?;
                    if def.params.len() != vs.len() {
                        return Err(format!("{f} takes another number of things"));
                    }
                    let itself = same_array(def, &vs).filter(|v| ctx.has_len(v, n));
                    Ok(Followed::Value(itself.unwrap_or_else(|| SpecVal::MutCall(n as u128, f.to_string(), vs.into()))))
                }
                MutMode::Spec(act_base) => {
                    let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
                    let vs = eval_mut_arg_list(ctx, act_base, &items[2..], env, st, stream)?;
                    if def.params.len() != vs.len() {
                        return Err(format!("{f} takes another number of things"));
                    }
                    if let SpecVal::MutCall(n2, f2, vs2) = act_base {
                        if *n2 == n as u128 && f2 == f && vs2.len() == vs.len() {
                            if mut_args_plain_eq(&st.facts, vs2, &vs) {
                                return Ok(Followed::Value(act_base.clone()));
                            }
                            if !mut_args_plain_neq(&st.facts, vs2, &vs) {
                                match stream.pop()? {
                                    ProofItem::Tag(ref tnm, 0) if tnm == "held" => {
                                        mut_args_eq(&st.facts, vs2, &vs, stream)?;
                                        return Ok(Followed::Value(act_base.clone()));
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
                    eval_mut(ctx, n, MutMode::Spec(act_base), fuel - 1, &inner, st, &def.body, stream)
                }
            }
        }
        _ => Ok(Followed::List((in_order(env), e))),
    }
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
        let v1 = read_byte(ctx, st, mv1, &p, false, stream)?;
        let v2 = read_byte(ctx, st, mv2, &p, false, stream)?;
        entail(&st.facts, &r_sub(&v1, &v2), stream)?;
        entail(&st.facts, &r_sub(&v2, &v1), stream)?;
    }
    Ok(())
}

/// Is it, by its text, an array with some places replaced? (`Core.SExpr.isReplaced`)
fn is_replaced(e: &SExpr) -> bool {
    match crate::lists::parts(e) {
        ("with", _) => true,
        ("let", [_, _, rest]) => is_replaced(rest),
        _ => false,
    }
}

/// An array that is known as what a definition gives, to be compared with `e`: where the definition replaces some places of an array and `e` does not come to
/// it, it is that array with these places replaced. (`Core.opened`)
fn opened(ctx: &FnCtx<'_>, n: usize, st: &mut SymState, whole: &SpecVal, e: &SExpr, stream: &mut ProofStream<'_>) -> Result<SpecVal, String> {
    let SpecVal::MutCall(_, f, vs) = whole else { return Ok(whole.clone()) };
    let Some(d) = ctx.defs.get(f).filter(|d| is_replaced(&d.body) && !comes_to(ctx, f, e)) else { return Ok(whole.clone()) };
    let env: HashMap<String, SpecVal> = d.params.iter().cloned().zip(vs.iter().cloned()).collect();
    match eval_mut(ctx, n, MutMode::Place(true), 200, &env, st, &d.body, stream)? {
        Followed::Value(v) => Ok(v),
        Followed::List(_) => Ok(whole.clone()),
    }
}

/// Is what an output holds known as what a definition gives that the text comes to? (`Core.standsAs`)
pub fn stands_as(ctx: &FnCtx<'_>, st: &SymState, w: usize, n: usize, e: &SExpr) -> bool {
    let held = base_at(ctx, &st.facts, Area::Out(w), &r_const_i64(0), n, false, &st.mem);
    matches!(held, Some(SpecVal::MutCall(_, f, _)) if comes_to(ctx, &f, e))
}

/// What an array holds at `area` from `start` for `n` bytes is the value that `e` is; or `e` is a list in the end: this is left to be shown, thing by thing,
/// without splitting stored numbers into bytes. (`Core.sameAt`)
pub fn same_at<'e>(
    ctx: &'e FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, area: Area, start: &Int, n: usize, e: &'e SExpr, stream: &mut ProofStream<'_>,
) -> Result<Option<(bool, Option<NamedList<'e>>)>, String> {
    let lo = r_const(start.clone());
    let Some(whole) = base_at(ctx, &st.facts, area, &lo, n, false, &st.mem) else {
        return Ok(None);
    };
    let base = opened(ctx, n, st, &whole, e, stream)?;
    match eval_mut(ctx, n, MutMode::Spec(&peel_puts(&base).0), 200, env, st, e, stream)? {
        Followed::List(list) => Ok(Some((true, Some(list)))),
        Followed::Value(said) => match value_at_bytes(ctx, st, area, &lo, n, false, 0) {
            Some((held, quiet)) => mut_eq(ctx, st, if held == whole { &base } else { &held }, &said, stream).map(|()| Some((quiet, None))),
            None => Ok(None),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn best_same_pair_is_symmetric_and_prefers_compatible_literals() {
        // Simulates `zhl_cnt_w(..., (i+4)/4, 0, 0)` vs held `zhl_cnt_w(..., w, 256, count)`
        // where `zhl_cnt_w(..., w, 0, 0)` is reachable from the held call.
        let v_a = SpecVal::Row(r_var(1));
        let v_b = SpecVal::Row(r_var(2));
        let v_cnt = SpecVal::Row(r_var(3));
        let c_target = SpecVal::Call(
            "cnt".to_string(),
            vec![v_a.clone(), SpecVal::Row(r_const_i64(0)), SpecVal::Row(r_const_i64(0))].into(),
        );
        let c_held_bad = SpecVal::Call(
            "cnt".to_string(),
            vec![v_a.clone(), SpecVal::Row(r_const_i64(256)), v_cnt.clone()].into(),
        );
        let c_held_good = SpecVal::Call(
            "cnt".to_string(),
            vec![v_b.clone(), SpecVal::Row(r_const_i64(0)), SpecVal::Row(r_const_i64(0))].into(),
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
            vec![v_cnt.clone(), SpecVal::Row(r_const_i64(0)), SpecVal::Row(r_const_i64(0))].into(),
        );
        let r_tie = vec![c_held_good.clone(), c_step];
        let (_, chosen) = best_same_pair(&r1, &r_tie).expect("tie pair");
        assert_eq!(chosen[0], v_b);
    }
}
