//! What a contract, or an invariant, says of a run given to write is shown of what is known of memory (`memory.rs`).

use std::collections::HashMap;
use std::rc::Rc;

use num_traits::{Signed, ToPrimitive, Zero};

use crate::arith::{r_add, r_const, r_const_i64, r_const_u64, r_scale, r_sub, r_tighten, r_var, pow2, Int, Row};
use crate::expr::{
    as_num_with, check_ensure_bytes_w, entail, entail_eq, eval_sexpr, eval_sexpr_assume, eval_sexpr_mode,
    eval_sexpr_num, expand_eq, find_out_run, has_seq_held, nonneg, pop_words, read_array, same_at, split_terms, stands_as, sym_know, DEEP, LIST,
    NO_NUMBER,
};
use crate::lists::{each_of, in_order, is_each, Each, BYTES};
use crate::memory::{load_at, not_known, number, stretches, whole_at, Area, Piece, Stretch};
use crate::parser::{ProofItem, ProofStream, SExpr};
use crate::state::{sexpr_is_num, FnCtx, SpecVal, SymState};

pub const NO_LIST: &str = "an `ensures`: no list made thing by thing";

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

/// Element `j` of one list is compared with element `j` of the other, in a state of its own. (`Core.sameElement`)
fn same_element(ctx: &FnCtx<'_>, theirs: &Each, ours: &Each, j: &Row, mut st: SymState, stream: &mut ProofStream<'_>) -> Result<Vec<Owed>, String> {
    let a = eval_sexpr_assume(ctx, &theirs.body, &theirs.env_at(j), &mut st, Some(stream))?;
    let b = eval_sexpr(ctx, &ours.body, &ours.env_at(j), &mut st, Some(stream))?;
    match (a, b) {
        (SpecVal::Row(a), SpecVal::Row(b)) => {
            entail_eq(&st.facts, &a, &b, stream)?;
            Ok(Vec::new())
        }
        (call @ SpecVal::Call(..), SpecVal::Row(a)) | (SpecVal::Row(a), call @ SpecVal::Call(..)) => Ok(vec![Owed::Fact(Box::new(st), call, a)]),
        (a @ SpecVal::Call(..), b @ SpecVal::Call(..)) => {
            let bound = pow2(8 * ours.elem as u32);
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
    /// together, as one read of the array; or it says another list, which is compared at one
    /// element that stands for all of those that lie in the stretch as a whole (or, where the proof says `each`, at every one). An
    /// element that reaches beyond is shown by itself.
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
        if lists.iter().any(|(l, at)| *l == self.each && **at == start) {
            return Ok(last.into_iter().collect());
        }
        let alike = |(l, at): &(Rc<Each>, &Row)| {
            l.elem == self.each.elem && self.each.count <= l.count && **at == start && !l.written_out() && !self.each.written_out()
        };
        let Some((theirs, _)) = lists.into_iter().find(alike) else {
            // they are not such that element `j` is compared with element `j`, for any `j`
            let n = inside.ok_or_else(unknown)?.to_i64().ok_or_else(unknown)?;
            if let (Some(v), Some(_), 2 | 4 | 8) = (self.each.array(), p.num(), n) {
                return Ok(std::iter::once(Owed::Run(v.clone(), first, n as usize)).chain(last).collect());
            }
            return Ok((0..n).map(|k| Owed::Element(r_add(&first, &r_const_i64(k)))).chain(last).collect());
        };
        theirs.env.iter().try_for_each(|(_, v)| match v {
            SpecVal::Row(r) => nonneg(st, r, stream), // (`Core.valuesNonneg`)
            _ => Ok(()),
        })?;
        if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "each") {
            stream.pos += 1;
            let (Some(i), Some(j)) = (number(&first), number(&z)) else {
                return Err("each is only for elements at places that are numbers".to_string());
            };
            if j - i > Int::from(32) {
                return Err("each is only for ranges of at most 32 elements".to_string());
            }
            let n = (j - i).to_i64().unwrap_or(0);
            return Ok((0..n).map(|k| Owed::Alike(theirs.clone(), r_const(i + k))).chain(last).collect());
        }
        let mut own = st.clone();
        let j = r_var(own.nvars);
        own.nvars += 1;
        own.facts.push(r_sub(&r_sub(&z, &j), &one));
        own.facts.push(r_sub(&j, &first));
        own.facts.push(r_sub(&r_const(Int::from(self.each.count) - 1), &j));
        own.facts.push(j.clone());
        let mut owed = same_element(ctx, &theirs, &self.each, &j, own, stream)?;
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
            Owed::Alike(theirs, j) => same_element(ctx, &theirs, &self.each, &j, st.clone(), stream),
            Owed::Fact(mut own, call, n) => {
                expand_eq(ctx, &call, &SpecVal::Row(n), &mut own, stream)?;
                Ok(Vec::new())
            }
            Owed::Part(lo, hi) => {
                let parts = stretches(&st.facts, self.area, &st.mem, &lo, &hi);
                let over = |t: &Stretch<'_>| st.mem.iter().find(|p| p.area == self.area && !p.apart(&st.facts, &t.lo, &t.hi)).cloned();
                if let Some((t, p)) = parts.iter().filter(|t| t.piece.is_none()).find_map(|t| over(t).map(|p| (t, p))) {
                    // it is not seen which of these bytes the piece has: it is shown to have all of them
                    let (from, to) = (r_sub(&t.lo, &p.lo), r_sub(&p.hi(), &t.hi));
                    entail(&st.facts, &from, stream)?;
                    entail(&st.facts, &to, stream)?;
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
fn range_start(ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, lo: &SExpr, hi: &SExpr, len: usize, stream: &mut ProofStream<'_>) -> Result<usize, String> {
    let lo = eval_sexpr_num(ctx, lo, env, st, Some(stream))?;
    let hi = eval_sexpr_num(ctx, hi, env, st, Some(stream))?;
    let start = number(&lo).and_then(|o| o.to_usize()).ok_or("an `ensures`: its range does not begin at a number")?;
    entail_eq(&st.facts, &hi, &r_const(Int::from(start) + len), stream)?;
    Ok(start)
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
        sym_know(st, stream, 200)?;
        let shown = check_ensure_bytes_w(ctx, st, ensures);
        return shown.then_some(()).ok_or_else(|| "an `ensures`: the words that the array holds are not seen to be the ones that it says".to_string());
    }
    let (w, n) = find_out_run(ctx, run).ok_or("an `ensures` of what is no run given to write")?;
    let mut list = (in_order(env), value);
    if (stands_as(ctx, st, w, n, value) || !is_each(ctx, DEEP, BYTES, value)) && sexpr_is_num(lo, 0) && sexpr_is_num(hi, n) {
        match same_at(ctx, env, st, Area::Out(w), &Int::zero(), n, value, stream)? {
            Some((_, None)) => return Ok(()),
            Some((_, Some(followed))) => list = followed,
            None => {}
        }
    }
    let (each, _) = each_of(ctx, NO_LIST, LIST, BYTES, &list.0, st, list.1, stream)?;
    let bytes = each.bytes();
    let start = range_start(ctx, env, st, lo, hi, bytes, stream)?;
    if n < start.saturating_add(bytes) {
        return Err("an `ensures`: list longer than the run".to_string());
    }
    let list = Listed { area: Area::Out(w), start: Int::from(start), each, use_spec: has_seq_held(st) };
    list.show(ctx, st, vec![Owed::Part(r_const_u64(start as u64), r_const_u64((start + bytes) as u64))], stream)
}

/// The number in the `size` bytes from `at` on is below this bound: a piece says so, or it is read and shown.
pub fn check_below(ctx: &FnCtx<'_>, st: &SymState, area: Area, at: &Int, size: usize, bound: &Int, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let lo = r_const(at.clone());
    let says = |p: &Piece| p.bounds.iter().any(|(o, s, b)| o == at && *s == size && b <= bound);
    if whole_at(&st.facts, area, &st.mem, &lo, &r_const(at + size)).is_some_and(says) {
        return Ok(());
    }
    let mut own = st.clone();
    let r = load_at(ctx, &mut own, area, &lo, size, stream)?;
    entail(&own.facts, &r_sub(&r_const(bound - 1), &r), stream)
}

/// The numbers in a run given to write are below the bounds that the contract declares.
pub fn check_out_bounds(ctx: &FnCtx<'_>, st: &SymState, stream: &mut ProofStream<'_>) -> Result<(), String> {
    for (run, off, size, bound) in &ctx.fn_decl.out_bounds {
        let (w, n) = find_out_run(ctx, run).ok_or("outbelow names an unknown output run")?;
        if !off.checked_add(*size).is_some_and(|end| end <= n) {
            return Err("outbelow extends past its output run".to_string());
        }
        if !matches!(size, 1 | 2 | 4 | 8) {
            return Err("outbelow width must be 1, 2, 4, or 8".to_string());
        }
        check_below(ctx, st, Area::Out(w), &Int::from(*off), *size, bound, stream)?;
    }
    Ok(())
}
