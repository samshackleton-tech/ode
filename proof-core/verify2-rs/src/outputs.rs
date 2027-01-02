//! What a contract, or an invariant, says of a run given to write is shown of what is known of memory (`memory.rs`).

use std::collections::HashMap;
use std::rc::Rc;

use num_traits::{Signed, ToPrimitive, Zero};

use crate::arith::{r_add, r_const, r_const_i64, r_const_u64, r_scale, r_sub, r_tighten, r_var, pow2, FactList, Int, Row};
use crate::expr::{
    as_num_with, by_cases, check_ensure_bytes_w, entail, entail_eq, eval_sexpr, eval_sexpr_assume, eval_sexpr_mode,
    eval_sexpr_num, expand_eq, find_out_run, holds_spec, has_seq_held, nonneg, pop_words, read_array, row_plain_eq, same_at, split_terms, stands_as, sym_know, DEEP, LIST,
    NO_NUMBER,
};
use crate::lists::{each_of, each_parts, in_order, is_each, Each, ANY, BYTES};
use crate::memory::{at_once, load_at, not_known, number, read_piece, stretches, Area, Stretch};
use crate::parser::{ProofItem, ProofStream, SExpr};
use crate::state::{sexpr_is_num, FnCtx, RegionLen, SpecVal, SymState};

pub const NO_LIST: &str = "an `ensures`: no list made thing by thing";

/// Two symbolic values that denote the same semantic value under `facts`. (`Core.SVal.sameAs`)
fn sval_same_as(facts: &FactList, a: &SpecVal, b: &SpecVal) -> bool {
    match (a, b) {
        (SpecVal::Row(r1), SpecVal::Row(r2)) => row_plain_eq(facts, r1, r2),
        _ => a == b,
    }
}

/// Two specification expressions that evaluate identically in `(env1, env2)` under `facts`, up to alpha-renaming. (`Core.SExpr.sameAs`)
fn sexpr_same_as(
    facts: &FactList,
    env1: &[(String, SpecVal)],
    env2: &[(String, SpecVal)],
    pairs: &[(&str, &str)],
    e1: &SExpr,
    e2: &SExpr,
) -> bool {
    let (Some(i1), Some(i2)) = (e1.as_list(), e2.as_list()) else { return false };
    let (Some(t1), Some(t2)) = (i1.first().and_then(|v| v.as_atom()), i2.first().and_then(|v| v.as_atom())) else { return false };
    if t1 != t2 {
        return false;
    }
    let rec = |a: &SExpr, b: &SExpr, ps: &[(&str, &str)]| sexpr_same_as(facts, env1, env2, ps, a, b);
    let rec_bind = |x1: &SExpr, x2: &SExpr, b1: &SExpr, b2: &SExpr| -> bool {
        let (Some(a), Some(b)) = (x1.as_atom(), x2.as_atom()) else { return false };
        let mut np = Vec::with_capacity(pairs.len() + 1);
        np.push((a, b));
        np.extend_from_slice(pairs);
        rec(b1, b2, &np)
    };
    match t1 {
        "num" => i1.len() == 2 && i2.len() == 2 && i1[1] == i2[1],
        "nil" => i1.len() == 1 && i2.len() == 1,
        "name" => {
            if i1.len() != 2 || i2.len() != 2 {
                return false;
            }
            let (Some(x), Some(y)) = (i1[1].as_atom(), i2[1].as_atom()) else { return false };
            if let Some(&(a, b)) = pairs.iter().find(|&&(a, b)| a == x || b == y) {
                a == x && b == y
            } else {
                let lv = env1.iter().find(|(k, _)| k == x).map(|(_, val)| val);
                let mv = env2.iter().find(|(k, _)| k == y).map(|(_, val)| val);
                match (lv, mv) {
                    (Some(v1), Some(v2)) => sval_same_as(facts, v1, v2),
                    (None, None) => true,
                    _ => false,
                }
            }
        }
        "bin" => i1.len() == 4 && i2.len() == 4 && i1[1] == i2[1] && rec(&i1[2], &i2[2], pairs) && rec(&i1[3], &i2[3], pairs),
        "ifx" | "slice" => {
            i1.len() == 4 && i2.len() == 4 && rec(&i1[1], &i2[1], pairs) && rec(&i1[2], &i2[2], pairs) && rec(&i1[3], &i2[3], pairs)
        }
        "index" | "cons" => i1.len() == 3 && i2.len() == 3 && rec(&i1[1], &i2[1], pairs) && rec(&i1[2], &i2[2], pairs),
        "call" => {
            i1.len() >= 2 && i1.len() == i2.len() && i1[1] == i2[1] && i1[2..].iter().zip(&i2[2..]).all(|(a, b)| rec(a, b, pairs))
        }
        "list" | "with" => i1.len() == i2.len() && i1[1..].iter().zip(&i2[1..]).all(|(a, b)| rec(a, b, pairs)),
        "let" => i1.len() == 4 && i2.len() == 4 && rec(&i1[2], &i2[2], pairs) && rec_bind(&i1[1], &i2[1], &i1[3], &i2[3]),
        "each" => {
            i1.len() == 5
                && i2.len() == 5
                && rec(&i1[3], &i2[3], pairs)
                && rec(&i1[4], &i2[4], pairs)
                && rec_bind(&i1[2], &i2[2], &i1[1], &i2[1])
        }
        _ => false,
    }
}

/// `l` evaluates to the same elements as `m` on `0 ..< m.count`. (`Core.Each.sameAs`)
fn each_same_as(facts: &FactList, l: &Each, m: &Each) -> bool {
    l.elem == m.elem
        && m.count <= l.count
        && sexpr_same_as(facts, &l.env, &m.env, &[(l.x.as_str(), m.x.as_str())], &l.body, &m.body)
}

/// Does `e` end in a byte-packed (`le_bytes`) or written-out (`list`) list? (`Core.SExpr.isListBody`)
fn is_list_body(e: &SExpr) -> bool {
    let Some(i) = e.as_list() else { return false };
    let Some(t) = i.first().and_then(SExpr::as_atom) else { return false };
    match t {
        "let" => i.len() == 4 && is_list_body(&i[3]),
        "ifx" => i.len() == 4 && (is_list_body(&i[2]) || is_list_body(&i[3])),
        "call" => i.len() >= 2 && i[1].as_atom() == Some("le_bytes"),
        "list" => true,
        _ => false,
    }
}

/// Does `e` call a user definition whose body returns a list? (`Core.SExpr.callsListDef`)
fn calls_list_def(ctx: &FnCtx<'_>, e: &SExpr) -> bool {
    let Some(i) = e.as_list() else { return false };
    let Some(t) = i.first().and_then(SExpr::as_atom) else { return false };
    match t {
        "call" => {
            i.len() >= 2
                && (i[1].as_atom().and_then(|f| ctx.defs.get(f)).is_some_and(|d| is_list_body(&d.body))
                    || i[2..].iter().any(|a| calls_list_def(ctx, a)))
        }
        "bin" => i.len() == 4 && (calls_list_def(ctx, &i[2]) || calls_list_def(ctx, &i[3])),
        "index" | "cons" => i.len() == 3 && (calls_list_def(ctx, &i[1]) || calls_list_def(ctx, &i[2])),
        "ifx" | "slice" => {
            i.len() == 4 && (calls_list_def(ctx, &i[1]) || calls_list_def(ctx, &i[2]) || calls_list_def(ctx, &i[3]))
        }
        "let" => i.len() == 4 && (calls_list_def(ctx, &i[2]) || calls_list_def(ctx, &i[3])),
        "each" => {
            i.len() == 5 && (calls_list_def(ctx, &i[1]) || calls_list_def(ctx, &i[3]) || calls_list_def(ctx, &i[4]))
        }
        "list" | "with" => i[1..].iter().any(|a| calls_list_def(ctx, a)),
        _ => false,
    }
}

/// An array is said to hold a list made thing by thing.
pub struct Listed {
    /// Where it stands, and the place of its first byte there.
    pub area: Area,
    pub start: Int,
    pub each: Rc<Each>,
    /// An element that is a use of a definition is shown as such.
    pub use_spec: bool,
}

/// What is still to be shown of that.
pub enum Owed {
    /// The bytes from the first place to before the second are the list's.
    Part(Row, Row),
    /// This element stands at its place.
    Element(Row),
    /// So do so many from this one on, the list being the bytes of this array: they are one number.
    Run(SpecVal, Row, usize),
    /// This element of another list is the list's.
    Alike(Rc<Each>, Row),
    /// This use of a definition is this number, in a state of its own, of which nothing is kept.
    Fact(Box<SymState>, SpecVal, Row),
}

/// Element `j` of the list is compared with what stands at its place, in a state of its own. (`Core.sameElement`)
fn same_element(ctx: &FnCtx<'_>, list: &Each, j: &Row, stands: SpecVal, mut st: SymState, stream: &mut ProofStream<'_>) -> Result<Vec<Owed>, String> {
    let b = eval_sexpr(ctx, &list.body, &list.env_at(j), &mut st, Some(stream))?;
    match (stands, b) {
        (SpecVal::Row(a), SpecVal::Row(b)) => {
            entail_eq(&st.facts, &a, &b, stream)?;
            Ok(Vec::new())
        }
        (call @ SpecVal::Call(..), SpecVal::Row(a)) | (SpecVal::Row(a), call @ SpecVal::Call(..)) => Ok(vec![Owed::Fact(Box::new(st), call, a)]),
        (a @ SpecVal::Call(..), b @ SpecVal::Call(..)) => {
            let bound = pow2(8 * list.elem as u32);
            let v = r_var(st.nvars);
            st.nvars += 1;
            st.facts.push(r_sub(&r_const(&bound - 1), &v));
            st.facts.push(v.clone());
            st.eqs.insert(0, (a.clone(), SpecVal::Row(v.clone())));
            st.defined_nat.insert(0, (a, Some(bound)));
            Ok(vec![Owed::Fact(Box::new(st), b, v)])
        }
        _ => Err("an `ensures`: an element of a list is no number".to_string()),
    }
}

impl Listed {
    /// How many elements of the list come before a place, and how many bytes of the next. Where the place's own form does not say that, the end
    /// of a piece that is seen to be the same place may, or what a fact says that it is. (`Core.Listed.before`)
    pub fn before(&self, st: &SymState, place: &Row) -> Option<(Row, usize)> {
        let start = r_const(self.start.clone());
        let of = |at: &Row| {
            let (q, rest) = split_terms(&r_sub(at, &start), &Int::from(self.each.elem));
            st.facts.const_of(&rest)?.to_usize().filter(|k| *k < self.each.elem).map(|k| (q, k))
        };
        let ends = st.mem.iter().filter(|p| p.area == self.area).flat_map(|p| [p.lo.clone(), p.hi()]);
        let said = st.facts.items.iter().rev().map(|f| r_sub(place, f)); // (the newest first)
        let same = |e: &Row| st.facts.const_of(&r_sub(place, e)).is_some_and(|k| k.is_zero());
        of(place).or_else(|| ends.chain(said).filter(same).find_map(|e| of(&e)))
    }

    /// What is to be shown so that the elements that begin in this stretch stand at their places. The stretch says the same list; or
    /// it was written as numbers or words, and its elements are shown one by one, but those of an array that were written as one number
    /// together, as one read of the array; or one element stands for all of those that lie in the stretch as a whole, and is compared with that of the
    /// list which the stretch says (or, where the proof says `each`, every one is), or with the number that is read there. An element that reaches
    /// beyond is shown by itself.
    fn stretch(&self, ctx: &FnCtx<'_>, st: &SymState, t: &Stretch<'_>, stream: &mut ProofStream<'_>) -> Result<Vec<Owed>, String> {
        let unknown = || not_known(self.area);
        let one = r_const_i64(1);
        let Some(p) = t.piece else {
            // nothing is known of these bytes: there have to be none
            let gone = r_tighten(&r_sub(&t.lo, &t.hi));
            if number(&gone).is_some_and(Signed::is_negative) {
                return Err(unknown());
            }
            entail(&st.facts, &gone, stream)?;
            return Ok(Vec::new());
        };
        let (Some((q, r)), Some((z, over))) = (self.before(st, &t.lo), self.before(st, &t.hi)) else { return Err(unknown()) };
        let first = if r == 0 { q } else { r_add(&q, &one) }; // the first element that begins in the stretch
        let inside = st.facts.const_of(&r_sub(&z, &first)); // how many of these end in it too
        let ends_there = over == 0 || inside.as_ref().is_some_and(Signed::is_negative);
        let last = (!ends_there).then(|| Owed::Element(z.clone()));
        let start = r_const(self.start.clone());
        let lists = p.says.iter().filter_map(|x| x.list(ctx)).collect::<Vec<_>>();
        if lists.iter().any(|(l, at)| {
            (**l == *self.each || (calls_list_def(ctx, &self.each.body) && each_same_as(&st.facts, l, &self.each)))
                && **at == start
        }) {
            return Ok(last.into_iter().collect());
        }
        let alike = lists.into_iter().find(|(l, at)| {
            l.elem == self.each.elem && self.each.count <= l.count && **at == start && !l.written_out() && !self.each.written_out()
        });
        let places = |n: i64| (0..n).map(|k| r_add(&first, &r_const_i64(k)));
        if let (None, Some(n)) = (&alike, &inside) {
            let n = n.to_i64().ok_or_else(unknown)?;
            if let (Some(v), Some(_), 2 | 4 | 8) = (self.each.array(), p.num(), n) {
                return Ok(std::iter::once(Owed::Run(v.clone(), first, n as usize)).chain(last).collect());
            }
            return Ok(places(n).map(Owed::Element).chain(last).collect());
        }
        let mut own = st.clone();
        let j = r_var(own.nvars);
        own.nvars += 1;
        own.facts.push(r_sub(&r_sub(&z, &j), &one));
        own.facts.push(r_sub(&j, &first));
        own.facts.push(r_sub(&r_const(Int::from(self.each.count) - 1), &j));
        own.facts.push(j.clone());
        let stands = match alike {
            Some((theirs, _)) => {
                theirs.env.iter().try_for_each(|(_, v)| match v {
                    SpecVal::Row(r) => nonneg(st, r, stream), // (`Core.valuesNonneg`)
                    _ => Ok(()),
                })?;
                if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "each") {
                    stream.pos += 1;
                    let few = inside.filter(|n| *n <= Int::from(32)).ok_or("each is only for ranges of at most 32 elements")?;
                    return Ok(places(few.to_i64().unwrap_or(0)).map(|k| Owed::Alike(theirs.clone(), k)).chain(last).collect());
                }
                eval_sexpr_assume(ctx, &theirs.body, &theirs.env_at(&j), &mut own, Some(stream))?
            }
            None => SpecVal::Row(read_piece(ctx, &mut own, p, &r_add(&start, &r_scale(&Int::from(self.each.elem), &j)), self.each.elem, stream)?),
        };
        let mut owed = same_element(ctx, &self.each, &j, stands, own, stream)?;
        owed.extend(last);
        Ok(owed)
    }

    /// One of these is shown; what it leaves to be shown is given back. Of a part each stretch is looked at: an element is shown where
    /// its first byte lies.
    fn show_one(&self, ctx: &FnCtx<'_>, st: &mut SymState, owed: Owed, stream: &mut ProofStream<'_>) -> Result<Vec<Owed>, String> {
        match owed {
            Owed::Element(j) => {
                let n = load_at(ctx, st, self.area, &r_add(&r_const(self.start.clone()), &r_scale(&Int::from(self.each.elem), &j)), self.each.elem, stream)?;
                match eval_sexpr_mode(ctx, &self.each.body, &self.each.env_at(&j), st, Some(stream), false)? {
                    (SpecVal::Row(v), _) => entail_eq(&st.facts, &v, &n, stream)?,
                    (call @ SpecVal::Call(..), _) if self.use_spec => expand_eq(ctx, &call, &SpecVal::Row(n), st, stream)?,
                    (call @ SpecVal::Call(..), below) => {
                        let v = as_num_with(ctx, call, below, st, Some(stream), DEEP, false)?;
                        entail_eq(&st.facts, &v, &n, stream)?;
                    }
                    _ => return Err(NO_NUMBER.to_string()),
                }
                Ok(Vec::new())
            }
            Owed::Run(v, j, size) => {
                let n = load_at(ctx, st, self.area, &r_add(&r_const(self.start.clone()), &j), size, stream)?;
                let x = read_array(ctx, st, &v, &j, size, stream)?;
                entail_eq(&st.facts, &x, &n, stream)?;
                Ok(Vec::new())
            }
            Owed::Alike(theirs, j) => {
                let mut own = st.clone();
                let stands = eval_sexpr_assume(ctx, &theirs.body, &theirs.env_at(&j), &mut own, Some(stream))?;
                same_element(ctx, &self.each, &j, stands, own, stream)
            }
            Owed::Fact(mut own, call, n) => {
                // in cases if need be: the element may stand for many, and an `if` in the text choose between them (`Core.showOwn`)
                let n = SpecVal::Row(n);
                if !holds_spec(&own.eqs, &call, &n) {
                    by_cases(ctx, &|st, stream| expand_eq(ctx, &call, &n, st, stream), &mut own, stream)?;
                }
                Ok(Vec::new())
            }
            Owed::Part(lo, hi) => {
                let parts = stretches(&st.facts, self.area, &st.mem, &lo, &hi);
                let over = |t: &Stretch<'_>| st.mem.iter().find(|p| p.area == self.area && !p.apart(&st.facts, &t.lo, &t.hi)).cloned();
                if let Some((t, p)) = parts.iter().filter(|t| t.piece.is_none()).find_map(|t| over(t).map(|p| (t, p))) {
                    // it is not seen which of these bytes the piece has: it is shown to have all of them
                    let (from, to, span) = (r_sub(&t.lo, &p.lo), r_sub(&p.hi(), &t.hi), r_sub(&t.hi, &t.lo));
                    entail(&st.facts, &from, stream)?;
                    entail(&st.facts, &to, stream)?;
                    let need_span = !at_once(&st.facts, &span);
                    if need_span {
                        entail(&st.facts, &span, stream)?;
                    }
                    if need_span {
                        st.facts.push(span);
                    }
                    st.facts.push(to);
                    st.facts.push(from);
                    return Ok(vec![Owed::Part(lo, hi)]);
                }
                let mut owed = Vec::new();
                for t in &parts {
                    owed.extend(self.stretch(ctx, st, t, stream)?);
                }
                Ok(owed)
            }
        }
    }

    /// All of these are shown. A part leaves itself once for each piece of which it was not seen which bytes it has; then elements; and an
    /// element a fact.
    pub fn show(&self, ctx: &FnCtx<'_>, st: &mut SymState, owed: Vec<Owed>, stream: &mut ProofStream<'_>) -> Result<(), String> {
        self.show_in(ctx, st.mem.len() + 3, st, owed, stream)
    }

    /// What each leaves to be shown is shown before the next.
    fn show_in(&self, ctx: &FnCtx<'_>, deep: usize, st: &mut SymState, owed: Vec<Owed>, stream: &mut ProofStream<'_>) -> Result<(), String> {
        for next in owed {
            let deep = deep.checked_sub(1).ok_or("an array comes to no end")?;
            let more = self.show_one(ctx, st, next, stream)?;
            self.show_in(ctx, deep, st, more, stream)?;
        }
        Ok(())
    }
}

/// Where the range of an `ensures` begins: at a number, and its end is shown to lie `len` bytes on. (`Core.evalEnsureBounds`)
fn range_start(ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, lo: &SExpr, hi: &SExpr, len: u128, stream: &mut ProofStream<'_>) -> Result<usize, String> {
    let lo = eval_sexpr_num(ctx, lo, env, st, Some(stream))?;
    let hi = eval_sexpr_num(ctx, hi, env, st, Some(stream))?;
    let start = number(&lo).and_then(|o| o.to_usize()).ok_or("an `ensures`: its range does not begin at a number")?;
    entail_eq(&st.facts, &hi, &r_const(Int::from(start) + len), stream)?;
    Ok(start)
}

/// `ensures a[lo..hi] == [e for x in lo..hi]`, where the length of the array is given with it: element `x` stands at place `x`. All is counted in bytes.
/// (`Core.ensureGiven`)
fn ensure_given(
    ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, (w, len): (usize, Row), (_, lo, hi, value): &(String, SExpr, SExpr, SExpr), stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let Some((of, [body, x, first, last])) = each_parts(value) else {
        return Err("an `ensures`: of an array whose length is given with it, each element has to be said by its number, `[E for i in lo..hi]`".to_string());
    };
    let mut end = |e: &SExpr| eval_sexpr_num(ctx, e, env, st, Some(stream));
    let (lo, hi, first, last) = (end(lo)?, end(hi)?, end(first)?, end(last)?);
    let (first, last) = (r_scale(&Int::from(of), &first), r_scale(&Int::from(of), &last));
    let same = [r_sub(&first, &lo), r_sub(&lo, &first), r_sub(&last, &hi), r_sub(&hi, &last)];
    let inside = [lo.clone(), r_sub(&hi, &lo), r_sub(&len, &hi)];
    let same = same.iter().filter(|r| number(r).is_none_or(|n| !n.is_zero()));
    for row in same.chain(inside.iter().filter(|r| number(r).is_none_or(|n| n.is_negative()))) {
        entail(&st.facts, row, stream)?;
    }
    let each = Rc::new(Each { env: in_order(env), x: x.as_atom().ok_or(NO_LIST)?.to_string(), body: body.clone(), count: ANY / of as u128, elem: of });
    let list = Listed { area: Area::Out(w), start: Int::zero(), each, use_spec: has_seq_held(st) };
    list.show(ctx, st, vec![Owed::Part(lo, hi)], stream)
}

/// One `ensures` of what a run given to write holds: by the words of the table, where the proof says so, and it may first give rows that decide what a condition
/// in the text compares; or by its value. A list is then shown thing by thing. Any other is one value, and is compared where what all of the array holds is known
/// as one too. (`Core.ensureOne`, `Core.ensureStart`)
pub fn check_ensures(
    ctx: &FnCtx<'_>,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    ensures: &(String, SExpr, SExpr, SExpr),
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let (run, lo, hi, value) = ensures;
    if pop_words(stream)? {
        st.touch_named(ctx, run);
        sym_know(ctx, st, stream)?;
        let shown = check_ensure_bytes_w(ctx, st, ensures);
        return shown.then_some(()).ok_or_else(|| "an `ensures`: the words that the array holds are not seen to be the ones that it says".to_string());
    }
    let (w, len) = find_out_run(ctx, run).ok_or("an `ensures` of what is no run given to write")?;
    let RegionLen::Const(n) = len else { return ensure_given(ctx, env, st, (w, len.row()), ensures, stream) };
    let mut list = (in_order(env), value);
    if (stands_as(ctx, st, w, n, value) || !is_each(ctx, value)) && sexpr_is_num(lo, 0) && sexpr_is_num(hi, n) {
        match same_at(ctx, env, st, Area::Out(w), &Int::zero(), n, value, stream)? {
            Some((_, None)) => return Ok(()),
            Some((_, Some(followed))) => list = followed,
            None => {}
        }
    }
    let (each, _) = each_of(ctx, NO_LIST, LIST, BYTES, &list.0, st, list.1, stream)?;
    let bytes = each.bytes();
    let start = range_start(ctx, env, st, lo, hi, bytes, stream)?;
    if Int::from(n) < Int::from(start) + bytes {
        return Err("an `ensures`: list longer than the run".to_string());
    }
    let list = Listed { area: Area::Out(w), start: Int::from(start), each, use_spec: has_seq_held(st) };
    list.show(ctx, st, vec![Owed::Part(r_const_u64(start as u64), r_const(Int::from(start) + bytes))], stream)
}

/// The numbers that stand at the places of which a contract's promises speak, by their names: they are loaded, as an instruction would. `lies`: where in
/// memory a run lies. (`Core.leftAt`)
pub fn at_places(
    ctx: &FnCtx<'_>, lies: &dyn Fn(&str) -> Option<(Area, i64)>, places: &[(String, String, usize, usize)], st: &mut SymState, stream: &mut ProofStream<'_>,
) -> Result<Vec<(String, SpecVal)>, String> {
    places.iter().map(|(x, run, off, size)| {
        let (area, at) = lies(run).ok_or_else(|| format!("a promise about `{run}`, of which it is not known where it lies"))?;
        Ok((x.clone(), SpecVal::Row(load_at(ctx, st, area, &r_const(Int::from(at) + *off), *size, stream)?)))
    }).collect()
}
