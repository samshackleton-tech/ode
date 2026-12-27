//! What a contract, or an invariant, says of a run given to write is shown of what is known of memory (`memory.rs`).

use std::borrow::Cow;
use std::collections::HashMap;

use num_traits::{Signed, ToPrimitive, Zero};

use crate::arith::{r_add, r_const, r_const_i64, r_const_u64, r_scale, r_scale_i64, r_sub, r_tighten, r_var, r_var_idx, pow2, Int, Row};
use crate::expr::{
    as_num_with, check_ensure_bytes_w, check_ensure_mut, each_of_strided, entail, entail_eq, eval_sexpr, eval_sexpr_assume, eval_sexpr_mode,
    eval_sexpr_num, eval_slist, expand_eq, find_out_run, has_seq_held, is_each, resolve_each_call, split_terms, DEEP,
};
use crate::memory::{load_at, not_known, number, stretches, whole_at, Area, Piece, Stretch};
use crate::parser::{ProofItem, ProofStream, SExpr};
use crate::state::{FnCtx, SpecVal, SymState};
use crate::step::is_byte_ensure_value;

const NO_LIST: &str = "an `ensures`: no list made thing by thing";

/// An array is said to hold a list made thing by thing: `f` of `args`, whose definition gives element `x` as `body`.
pub struct Listed<'a> {
    /// Where it stands, and the place of its first byte there.
    pub area: Area,
    pub start: Int,
    pub f: String,
    pub args: Vec<SpecVal>,
    /// `f` gives words, and their bytes are meant.
    pub words: bool,
    pub params: &'a [String],
    pub x: &'a str,
    pub body: Cow<'a, SExpr>,
    /// How many elements it has, and the bytes of each: 1, 2, 4 or 8.
    pub count: usize,
    pub elem: usize,
    /// An element that is a use of a definition is shown as such.
    pub use_spec: bool,
}

/// What is still to be shown of that.
pub enum Owed {
    /// The bytes from the first place to before the second are the list's.
    Part(Row, Row),
    /// This element stands at its place.
    Element(Row),
    /// This element of what another definition gives (words, where the flag stands) is the list's.
    Alike(String, Vec<SpecVal>, bool, Row),
    /// This use of a definition is this number, in a state of its own, of which nothing is kept.
    Fact(Box<SymState>, SpecVal, Row),
}

fn bound_to(params: &[String], args: &[SpecVal], x: &str, j: &Row) -> HashMap<String, SpecVal> {
    let mut env: HashMap<String, SpecVal> = params.iter().cloned().zip(args.iter().cloned()).collect();
    env.insert(x.to_string(), SpecVal::Row(j.clone()));
    env
}

/// The list made thing by thing that `e` is, said to stand in this area from this place on.
pub fn list_of<'a>(
    ctx: &'a FnCtx<'a>, no_list: &str, (area, start): (Area, Int), env: &HashMap<String, SpecVal>, st: &mut SymState, e: &'a SExpr, stream: &mut ProofStream<'_>,
) -> Result<Listed<'a>, String> {
    let (f, args, words) = resolve_each_call(ctx, no_list, DEEP, false, env, st, e, stream)?;
    let (params, x, body, count, elem) = each_of_strided(ctx, f, args.len(), words).ok_or(no_list)?;
    Ok(Listed { area, start, f: f.to_string(), args, words, params, x, body, count, elem, use_spec: false })
}

impl<'a> Listed<'a> {
    pub fn bytes(&self) -> usize {
        self.count.saturating_mul(self.elem)
    }

    /// Where element `j` begins.
    pub fn at(&self, j: &Row) -> Row {
        r_add(&r_const(self.start.clone()), &r_scale(&Int::from(self.elem), j))
    }

    /// Element `j` of the list that `f` gives of `args` is compared with the list's own, in a state of its own.
    fn alike(
        &self, ctx: &FnCtx<'_>, f: &str, args: &[SpecVal], words: bool, j: &Row, mut st: SymState, stream: &mut ProofStream<'_>,
    ) -> Result<Vec<Owed>, String> {
        let (params, x, body, _, _) = each_of_strided(ctx, f, args.len(), words).ok_or(NO_LIST)?;
        let theirs = eval_sexpr_assume(ctx, &body, &bound_to(params, args, x, j), &mut st, Some(stream))?;
        let ours = eval_sexpr(ctx, &self.body, &bound_to(self.params, &self.args, self.x, j), &mut st, Some(stream))?;
        match (theirs, ours) {
            (SpecVal::Row(a), SpecVal::Row(b)) => {
                entail_eq(&st.facts, &a, &b, stream)?;
                Ok(Vec::new())
            }
            (call @ SpecVal::Call(..), SpecVal::Row(a)) | (SpecVal::Row(a), call @ SpecVal::Call(..)) => Ok(vec![Owed::Fact(Box::new(st), call, a)]),
            (a @ SpecVal::Call(..), b @ SpecVal::Call(..)) => {
                let bound = pow2(8 * self.elem as u32);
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

    /// So many elements before a place, and a rest. Where the place's own form does not say that, the end of a piece that is seen to be
    /// the same place may.
    fn in_elements(&self, st: &SymState, o: &Row) -> (Row, Row) {
        let elem = Int::from(self.elem);
        let split = |at: &Row| split_terms(&r_sub(at, &r_const(self.start.clone())), &elem);
        let own = split(o);
        if number(&own.1).is_some() {
            return own;
        }
        let ends = st.mem.iter().filter(|p| p.area == self.area).flat_map(|p| [p.lo.clone(), p.hi()]);
        let same = |e: &Row| st.facts.const_of(&r_sub(o, e)).is_some_and(|k| k.is_zero());
        ends.filter(same).map(|e| split(&e)).find(|(_, rest)| number(rest).is_some()).unwrap_or(own)
    }

    /// What is to be shown so that the elements that begin in this stretch stand at their places. The stretch says the same list; or
    /// it was written as numbers or words, and its elements are shown one by one; or it says another list, which is compared at one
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
        let ((q, r), (z, over)) = (self.in_elements(st, &t.lo), self.in_elements(st, &t.hi));
        let (Some(r), Some(over)) = (number(&r), number(&over)) else { return Err(unknown()) };
        let first = if r.is_zero() { q } else { r_add(&q, &one) }; // the first element that begins in the stretch
        let inside = st.facts.const_of(&r_sub(&z, &first)); // how many of these end in it too
        let ends_there = over.is_zero() || inside.as_ref().is_some_and(Signed::is_negative);
        let last = (!ends_there).then(|| Owed::Element(z.clone()));
        let lists = p.lists();
        if lists.contains(&(self.bytes(), &self.f, &self.args, self.words, &r_const(self.start.clone()))) {
            return Ok(last.into_iter().collect());
        }
        let Some(&(_, f, args, words, start)) = lists.first() else {
            let n = inside.ok_or_else(unknown)?.to_i64().ok_or_else(unknown)?;
            return Ok((0..n).map(|k| Owed::Element(r_add(&first, &r_const_i64(k)))).chain(last).collect());
        };
        let (_, _, _, count, size) = each_of_strided(ctx, f, args.len(), words).ok_or(NO_LIST)?;
        if size != self.elem || count < self.count || *start != r_const(self.start.clone()) {
            return Err("an `ensures`: list length or width disagrees with the written range".to_string());
        }
        for a in args {
            if let SpecVal::Row(r) = a {
                if !r_var_idx(r).is_some_and(|v| st.word32_vars.contains(&v)) {
                    entail(&st.facts, r, stream)?;
                }
            }
        }
        if matches!(stream.peek(), Some(ProofItem::Tag(t, _)) if t == "each") {
            stream.pos += 1;
            let (Some(i), Some(j)) = (number(&first), number(&z)) else {
                return Err("each is only for elements at places that are numbers".to_string());
            };
            if j - i > Int::from(32) {
                return Err("each is only for ranges of at most 32 elements".to_string());
            }
            let n = (j - i).to_i64().unwrap_or(0);
            return Ok((0..n).map(|k| Owed::Alike(f.clone(), args.clone(), words, r_const(i + k))).chain(last).collect());
        }
        let mut own = st.clone();
        let j = r_var(own.nvars);
        own.nvars += 1;
        own.facts.push(r_sub(&r_sub(&z, &j), &one));
        own.facts.push(r_sub(&j, &first));
        own.facts.push(r_sub(&r_const(Int::from(self.count) - 1), &j));
        own.facts.push(j.clone());
        let mut owed = self.alike(ctx, f, args, words, &j, own, stream)?;
        owed.extend(last);
        Ok(owed)
    }

    /// One of these is shown; what it leaves to be shown is given back. Of a part each stretch is looked at: an element is shown where
    /// its first byte lies.
    fn show_one(&self, ctx: &FnCtx<'_>, st: &mut SymState, owed: Owed, stream: &mut ProofStream<'_>) -> Result<Vec<Owed>, String> {
        match owed {
            Owed::Element(j) => {
                let n = load_at(ctx, st, self.area, &self.at(&j), self.elem, stream)?;
                let env = bound_to(self.params, &self.args, self.x, &j);
                match eval_sexpr_mode(ctx, &self.body, &env, st, Some(stream), false)? {
                    (SpecVal::Row(v), _) => entail_eq(&st.facts, &v, &n, stream)?,
                    (call @ SpecVal::Call(..), _) if self.use_spec => expand_eq(ctx, &call, &SpecVal::Row(n), st, stream)?,
                    (call @ SpecVal::Call(..), below) => {
                        let v = as_num_with(ctx, call, below, st, Some(stream), DEEP, false)?;
                        entail_eq(&st.facts, &v, &n, stream)?;
                    }
                    _ => return Err("a number is expected (or a use of a definition whose value is held)".to_string()),
                }
                Ok(Vec::new())
            }
            Owed::Alike(f, args, words, j) => self.alike(ctx, &f, &args, words, &j, st.clone(), stream),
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

/// Both ends of what an `ensures` speaks of are evaluated and shown to be 0 and `count`.
fn whole_range(ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, lo: &SExpr, hi: &SExpr, count: usize, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let lo = eval_sexpr_num(ctx, lo, env, st, Some(stream))?;
    let top = eval_sexpr_num(ctx, hi, env, st, Some(stream))?;
    entail(&st.facts, &lo, stream)?;
    entail(&st.facts, &r_scale_i64(-1, &lo), stream)?;
    entail_eq(&st.facts, &top, &r_const_u64(count as u64), stream)
}

/// One `ensures` of what a run given to write holds.
pub fn check_ensures(
    ctx: &FnCtx<'_>,
    env: &HashMap<String, SpecVal>,
    st: &mut SymState,
    (run, lo, hi, value): &(String, SExpr, SExpr, SExpr),
    stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let Some((w, n)) = find_out_run(ctx, run) else {
        return Err("an `ensures` of what is no run given to write".to_string());
    };
    if !is_byte_ensure_value(ctx, DEEP, value) {
        st.touch(ctx, w);
    }
    if ctx.mut_run(w) {
        return check_ensure_mut(ctx, env, st, w, n, lo, hi, value, stream);
    }
    if check_ensure_bytes_w(ctx, st, run, lo, hi, value) {
        return Ok(());
    }
    if is_each(ctx, DEEP, false, value) {
        let mut list = list_of(ctx, NO_LIST, (Area::Out(w), Int::zero()), env, st, value, stream)?;
        let bytes = list.bytes();
        whole_range(ctx, env, st, lo, hi, bytes, stream)?;
        if bytes > n {
            return Err("an `ensures`: list longer than the run".to_string());
        }
        list.use_spec = has_seq_held(st);
        return list.show(ctx, st, vec![Owed::Part(r_const_i64(0), r_const_u64(bytes as u64))], stream);
    }
    // a list whose elements are written out
    let rows = eval_slist(ctx, 100, n, env, st, value, stream)?;
    let lo = eval_sexpr_num(ctx, lo, env, st, Some(stream))?;
    let hi = eval_sexpr_num(ctx, hi, env, st, Some(stream))?;
    let len = r_const_u64(rows.len() as u64);
    entail(&st.facts, &lo, stream)?;
    entail(&st.facts, &r_sub(&r_sub(&hi, &lo), &len), stream)?;
    entail(&st.facts, &r_sub(&r_add(&lo, &len), &hi), stream)?;
    entail(&st.facts, &r_sub(&r_const_u64(n as u64), &hi), stream)?;
    for (k, v) in rows.iter().enumerate() {
        let x = load_at(ctx, st, Area::Out(w), &r_add(&lo, &r_const_u64(k as u64)), 1, stream)?;
        entail_eq(&st.facts, &x, v, stream)?;
    }
    Ok(())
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
