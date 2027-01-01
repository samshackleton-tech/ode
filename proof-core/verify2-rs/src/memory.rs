//! What is known of memory: one list of what was written, the newest first.
//!
//! What a byte holds is what the first piece that has it says, and of a byte that no piece has nothing is known. So a store
//! puts a piece in front and has nothing else to look after. `stretches` is the one place where it is said which piece a byte
//! belongs to; whatever reads memory asks it.

use std::rc::Rc;

use num_traits::{Signed, ToPrimitive, Zero};

use crate::arith::{
    div_exact_pos, div_floor_pos, pow2, r_add, r_const, r_const_i64, r_const_u64, r_has_high, r_high, r_scale, r_sub, r_tighten,
    r_var, r_var_idx, r_word, rem_floor_pos, FactList, Int, Row, W32_U64,
};
use crate::expr::{
    as_num_with, compare_rows, entail, is_word32_row, key_of, quot_rem, read_array, read_before, span as span_at, split_terms, sym_low, sym_quot, sym_split,
    thing, CmpOrd, DEEP,
};
use crate::lists::{Each, Use};
use crate::parser::ProofStream;
use crate::state::{FlatKey, FnCtx, RegionLen, SpecVal, SymState};
use crate::step::{find_in_runs, val_of_term};
use crate::word::WordNode;

/// The function's frame, counted from the stack pointer at entry; or a run given to write, by its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Area {
    Frame,
    Out(usize),
}

/// What a piece says of its bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Says {
    /// They are the lowest bytes of this number, the lowest first.
    Num(Row),
    /// They are these words, four bytes each.
    Words(Vec<usize>),
    /// Byte `i` of this list of bytes stands at the place `start + i`, so far as the list and the piece go.
    Value(SpecVal, Row),
    /// The same of the bytes of a list made thing by thing, and that its elements in this piece have a value. Of elements elsewhere
    /// nothing is said, not even that they have one. (Between them: the use of a definition that gives these bytes, where there is one.)
    Made(Rc<Each>, Option<Use>, Row),
}

/// `len` bytes from `lo` on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub area: Area,
    pub lo: Row,
    pub len: Row,
    pub says: Vec<Says>,
    /// It is known not to depend on what is kept out of the trace.
    pub quiet: bool,
}

/// Why bytes cannot be read of which nothing is known.
pub fn not_known(area: Area) -> String {
    match area {
        Area::Frame => "a read of the frame where nothing was written",
        Area::Out(_) => "a byte of the run is not known written",
    }
    .to_string()
}

/// The number that a row is, where it is one.
pub fn number(r: &Row) -> Option<&Int> {
    r.v.is_empty().then_some(&r.c)
}

/// It is seen at once that `g` is no less than zero: one fact says so, or the bounds of the single numbers in it.
pub fn at_once(facts: &FactList, g: &Row) -> bool {
    facts.plain(g) || facts.plain(&r_tighten(g)) || facts.row_upper_bound(&r_scale(&Int::from(-1), g)).is_some_and(|u| !u.is_positive())
}

impl Piece {
    pub fn new(area: Area, lo: Row, len: Row, says: Vec<Says>, quiet: bool) -> Self {
        Piece { area, lo, len, says, quiet }
    }

    pub fn hi(&self) -> Row {
        r_add(&self.lo, &self.len)
    }

    /// It is seen at once that the piece has none of the bytes from `lo` to before `hi`.
    pub fn apart(&self, facts: &FactList, lo: &Row, hi: &Row) -> bool {
        at_once(facts, &r_sub(lo, &self.hi())) || at_once(facts, &r_sub(&self.lo, hi))
    }

    /// From where to where the piece has bytes of those from `lo` to before `hi`, where that is seen at once; and that it does
    /// have them, or what is cut off before it could reach beyond `hi`, into what a newer piece has.
    fn clip(&self, facts: &FactList, lo: &Row, hi: &Row) -> Option<(Row, Row)> {
        let end = self.hi();
        let from = if at_once(facts, &r_sub(lo, &self.lo)) {
            lo.clone()
        } else if at_once(facts, &r_sub(&self.lo, lo)) {
            self.lo.clone()
        } else {
            return None;
        };
        let to = if at_once(facts, &r_sub(&end, hi)) {
            hi.clone()
        } else if at_once(facts, &r_sub(hi, &end)) {
            end
        } else {
            return None;
        };
        at_once(facts, &r_sub(&to, &from)).then_some((from, to))
    }

    /// The other piece lies wholly under this one: nobody comes to it any more.
    pub fn covers(&self, older: &Piece) -> bool {
        if self.area != older.area {
            return false;
        }
        match (number(&self.lo), number(&self.len), number(&older.lo), number(&older.len)) {
            (Some(a), Some(n), Some(b), Some(m)) => a <= b && b + m <= a + n,
            _ => self.lo == older.lo && self.len == older.len,
        }
    }

    pub fn has_words(&self) -> bool {
        self.says.iter().any(|x| matches!(x, Says::Words(_)))
    }

    pub fn num(&self) -> Option<&Row> {
        self.says.iter().find_map(|x| match x {
            Says::Num(r) => Some(r),
            _ => None,
        })
    }

    /// The values that the piece says: as such, and a list made thing by thing, where the piece has all of it.
    /// It is seen at once that the piece has all `len` bytes from `start` on. (`Core.Piece.hasAll`)
    pub fn has_all(&self, facts: &FactList, start: &Row, len: u128) -> bool {
        let len = r_const(Int::from(len));
        (*start == self.lo && self.len == len) || (at_once(facts, &r_sub(start, &self.lo)) && at_once(facts, &r_sub(&self.hi(), &r_add(start, &len))))
    }

    pub fn values(&self, facts: &FactList, all: bool) -> Vec<(SpecVal, Row)> {
        self.says
            .iter()
            .filter_map(|x| match x {
                Says::Value(v, start) => Some((v.clone(), start.clone())),
                Says::Made(list, Some((f, args)), start) if self.has_all(facts, start, list.bytes()) => {
                    Some((SpecVal::MutCall(list.bytes(), f.clone(), args.clone()), start.clone()))
                }
                Says::Made(list, None, start) if all && self.has_all(facts, start, list.bytes()) => {
                    Some((SpecVal::Made(list.clone()), start.clone()))
                }
                _ => None,
            })
            .collect()
    }

    /// The piece with its words, where it is whole words: as they were at entry (`run`: the register that held the array's
    /// address then, and how many bytes it has), or the word or the two words of a number, or those of a value.
    fn add_words(&mut self, ctx: &FnCtx<'_>, run: Option<(usize, usize)>, st: &mut SymState) {
        let (Some(a), Some(n)) = (number(&self.lo).cloned(), number(&self.len).cloned()) else { return };
        let four = Int::from(4);
        if self.has_words() || !rem_floor_pos(&a, &four).is_zero() || !rem_floor_pos(&n, &four).is_zero() {
            return;
        }
        let word = |st: &mut SymState, r: &Row| st.tab.w_atom_k(&st.known_div_rem, &st.var_to_term, r);
        if let Some(r) = self.num().cloned() {
            if n == four {
                let id = word(st, &r);
                self.says.push(Says::Words(vec![id]));
            } else if n == Int::from(8) {
                // where the row shows its high half, that is the high half; any other number is divided
                let high = if r_has_high(&r) && is_word32_row(st, &r_word(&r)) { r_high(&r) } else { quot_rem(&r, &Int::from(W32_U64), st, true).0 };
                let (lo, hi) = (word(st, &r), word(st, &high));
                self.says.push(Says::Words(vec![lo, hi]));
            }
            return;
        }
        let at_entry = run.and_then(|(b, size)| {
            let here = self.says.iter().find_map(|x| match x {
                Says::Value(v @ SpecVal::InRun(w), start) if self.area == Area::Out(*w) && start.v.is_empty() && start.c.is_zero() => Some(v.clone()),
                _ => None,
            })?;
            let (a, n) = (a.to_usize()?, n.to_usize()?);
            (a + n <= size).then_some((here, b, a, n))
        });
        let words = match at_entry {
            Some((v, b, a, n)) => Some((0..n / 4).map(|k| st.entry_word(&v, b, a / 4 + k)).collect()),
            None => self.words_by_value(ctx, st),
        };
        self.says.extend(words.map(Says::Words));
    }

    /// The words of the piece, where all of it is known as what a definition gives. (`Piece.wordsByValue`)
    fn words_by_value(&self, ctx: &FnCtx<'_>, st: &mut SymState) -> Option<Vec<usize>> {
        let value = self.says.iter().find_map(|x| match x {
            Says::Value(v @ SpecVal::MutCall(n, ..), start) if *start == self.lo && number(&self.len) == Some(&Int::from(*n)) => Some(v.clone()),
            _ => None,
        })?;
        match st.hold_words(ctx, DEEP, &value)? {
            FlatKey::WBytes(ids) => Some(ids),
            _ => None,
        }
    }
}

/// Bytes that lie side by side, and the newest piece that has them all. None: nothing is known of them.
pub struct Stretch<'a> {
    pub lo: Row,
    pub hi: Row,
    pub piece: Option<&'a Piece>,
}

/// The bytes from `lo` to before `hi`, stretch by stretch. Where it is not seen at once which bytes a piece has, nothing is
/// known of any of them.
pub fn stretches<'a>(facts: &FactList, area: Area, mem: &'a [Piece], lo: &Row, hi: &Row) -> Vec<Stretch<'a>> {
    let mut out = Vec::new();
    split(facts, area, mem, lo, hi, &mut out);
    out
}

fn split<'a>(facts: &FactList, area: Area, mem: &'a [Piece], lo: &Row, hi: &Row, out: &mut Vec<Stretch<'a>>) {
    if at_once(facts, &r_sub(lo, hi)) {
        return; // no byte is left
    }
    let unknown = |out: &mut Vec<Stretch<'a>>| out.push(Stretch { lo: lo.clone(), hi: hi.clone(), piece: None });
    let Some(k) = mem.iter().position(|p| p.area == area && !p.apart(facts, lo, hi)) else { return unknown(out) };
    let (p, older) = (&mem[k], &mem[k + 1..]);
    let Some((from, to)) = p.clip(facts, lo, hi) else { return unknown(out) };
    split(facts, area, older, lo, &from, out);
    let after = to.clone();
    out.push(Stretch { lo: from, hi: to, piece: Some(p) });
    split(facts, area, older, &after, hi, out);
}

/// The one piece that has all of these bytes.
pub fn whole_at<'a>(facts: &FactList, area: Area, mem: &'a [Piece], lo: &Row, hi: &Row) -> Option<&'a Piece> {
    match stretches(facts, area, mem, lo, hi).as_slice() {
        [t] => t.piece,
        _ => None,
    }
}

/// Every one of these bytes is known not to depend on what is kept out of the trace.
pub fn quiet_at(facts: &FactList, area: Area, mem: &[Piece], lo: &Row, hi: &Row) -> bool {
    stretches(facts, area, mem, lo, hi).iter().all(|t| t.piece.is_some_and(|p| p.quiet))
}

impl Piece {
    /// The one value of length `n` that `self` says from `lo` on. (`Piece.wholeVal`)
    fn whole_val(&self, ctx: &FnCtx<'_>, facts: &FactList, lo: &Row, n: usize, one: bool) -> Option<SpecVal> {
        let all: Vec<SpecVal> = self.values(facts, one).into_iter().filter(|(v, start)| start == lo && ctx.has_len(v, n)).map(|(v, _)| v).collect();
        let made = |v: &&SpecVal| matches!(v, SpecVal::Made(_));
        all.iter().find(|v| !made(v)).or_else(|| all.iter().find(|_| one)).cloned()
    }

    /// Whether `self` is a single number of 1, 2, 4 or 8 bytes that lies inside `[lo, hi)`. (`Piece.numIn`)
    fn num_in(&self, facts: &FactList, lo: &Row, hi: &Row) -> Option<(Row, usize)> {
        let r = self.num()?;
        let k = number(&self.len)?.to_usize()?;
        if matches!(k, 1 | 2 | 4 | 8) && at_once(facts, &r_sub(&self.lo, lo)) && at_once(facts, &r_sub(hi, &self.hi())) {
            Some((r.clone(), k))
        } else {
            None
        }
    }
}

impl Says {
    /// It says that the run given to write number `w`, which has `len`, holds what it held at entry. (`Core.Says.entry`)
    fn at_entry(&self, w: usize, len: RegionLen) -> bool {
        let begins = |start: &Row| start.v.is_empty() && start.c.is_zero();
        match self {
            Says::Value(SpecVal::InRun(x), start) => *x == w && begins(start),
            Says::Made(list, _, start) => {
                let (unit, all) = match len {
                    RegionLen::Reg(_, each) => (each, 1 << 64),
                    RegionLen::Const(n) => (n, n as u128),
                };
                begins(start) && list.is_of(&SpecVal::InRun(w)) && unit % list.elem == 0 && all <= list.bytes()
            }
            _ => false,
        }
    }
}

/// The bytes from `lo` to before `hi` of the run number `w` of those given to write are as they were at entry, as many of them as it has (nobody changes one that
/// lies before or after it): the newest piece that may have some of them has them all, and says so. `quiet`: and they do not depend on what is kept out of the trace. (`Core.asAtEntry`)
pub fn as_at_entry(st: &SymState, w: usize, len: RegionLen, lo: &Row, hi: &Row, quiet: bool) -> bool {
    let Some(p) = st.mem.iter().find(|p| p.area == Area::Out(w) && !p.apart(&st.facts, lo, hi)) else { return false };
    let from_start = p.lo.v.is_empty() && p.lo.c.is_zero();
    p.says.iter().any(|x| x.at_entry(w, len)) && (p.quiet || !quiet) && (from_start || at_once(&st.facts, &r_sub(lo, &p.lo)))
        && (p.hi() == len.row() || at_once(&st.facts, &r_sub(&p.hi(), hi)))
}

/// The bytes from `lo` to before `hi` of the run given to read whose address the register `base` held at entry are as they were then. They are, but where a run
/// given to write may have some of them: then it is asked of that run, of its bytes at the same addresses. Of one that is the same array these have the same
/// numbers; of one that overlaps in any way, numbers by how far the one begins from the other. (`Core.still`)
pub fn still(ctx: &FnCtx<'_>, st: &SymState, base: usize, lo: &Row, hi: &Row, quiet: bool) -> bool {
    let shared = |name: &String, how: bool| ctx.fn_decl.shared.iter().any(|(w, r, any)| w == name && *any == how && ctx.arg_reg_idx_by_name.get(r) == Some(&base));
    ctx.fn_decl.shared.is_empty() || ctx.outs_list.iter().enumerate().all(|(w, o)| {
        let there = |x: &Row| r_add(x, &r_sub(&r_var(base), &r_var(o.base)));
        (!shared(&o.name, false) || as_at_entry(st, w, o.len, lo, hi, quiet)) && (!shared(&o.name, true) || as_at_entry(st, w, o.len, &there(lo), &there(hi), quiet))
    })
}

/// Why an array is not read where it may have been written.
pub const MAY_HAVE_CHANGED: &str = "a read of an array that may have bytes in common with one that was changed there";

/// The value that the `n` bytes from `lo` on are, as one: what was there as a whole, with the single bytes written since put
/// into it; and whether all of it is quiet. `one`: also a list made thing by thing that no definition gives.
pub fn value_at(ctx: &FnCtx<'_>, facts: &FactList, area: Area, lo: &Row, n: usize, one: bool, mem: &[Piece]) -> Option<(SpecVal, bool)> {
    let hi = r_add(lo, &r_const_u64(n as u64));
    let k = mem.iter().position(|p| p.area == area && !p.apart(facts, lo, &hi))?;
    let (p, older) = (&mem[k], &mem[k + 1..]);
    if p.lo == *lo && number(&p.len) == Some(&Int::from(n)) {
        return p.whole_val(ctx, facts, lo, n, one).map(|v| (v, p.quiet));
    }
    if number(&p.len) == Some(&Int::from(1)) && at_once(facts, &r_sub(&p.lo, lo)) && at_once(facts, &r_sub(&hi, &p.hi())) {
        let r = p.num()?;
        let (base, quiet) = value_at(ctx, facts, area, lo, n, one, older)?;
        if facts.plain(&r_sub(&r_const_i64(255), r)) {
            return Some((SpecVal::Put(Rc::new(base), r_sub(&p.lo, lo), r.clone()), p.quiet && quiet));
        }
    }
    None
}

/// The whole-array value under the numbers that were written into these `n` bytes. (`Core.baseAt`)
pub fn base_at(ctx: &FnCtx<'_>, facts: &FactList, area: Area, lo: &Row, n: usize, one: bool, mem: &[Piece]) -> Option<SpecVal> {
    let hi = r_add(lo, &r_const_u64(n as u64));
    let k = mem.iter().position(|p| p.area == area && !p.apart(facts, lo, &hi))?;
    let (p, older) = (&mem[k], &mem[k + 1..]);
    if p.lo == *lo && number(&p.len) == Some(&Int::from(n)) {
        return p.whole_val(ctx, facts, lo, n, one);
    }
    if p.num_in(facts, lo, &hi).is_some() {
        return base_at(ctx, facts, area, lo, n, one, older);
    }
    None
}

/// Put the lowest `n` bytes of `x` into `base` from `o` on, the lowest first. (`Sym.putBytes`)
fn put_bytes(st: &mut SymState, mut base: SpecVal, o: &Row, x: &Row, n: usize) -> SpecVal {
    let mut cur = x.clone();
    for k in 0..n {
        let (q, r) = div_byte(st, &cur);
        base = SpecVal::Put(Rc::new(base), r_add(o, &r_const_u64(k as u64)), r);
        cur = q;
    }
    base
}

/// Like `value_at`, and puts wide numbers (`2`, `4`, `8` bytes) into the value byte by byte. (`Core.valueAtBytes`)
pub fn value_at_bytes(ctx: &FnCtx<'_>, st: &mut SymState, area: Area, lo: &Row, n: usize, one: bool, start: usize) -> Option<(SpecVal, bool)> {
    let hi = r_add(lo, &r_const_u64(n as u64));
    let k = st.mem[start..].iter().position(|p| p.area == area && !p.apart(&st.facts, lo, &hi))?;
    let idx = start + k;
    let p_lo = st.mem[idx].lo.clone();
    let p_len = st.mem[idx].len.clone();
    let p_quiet = st.mem[idx].quiet;
    if p_lo == *lo && number(&p_len) == Some(&Int::from(n)) {
        return st.mem[idx].whole_val(ctx, &st.facts, lo, n, one).map(|v| (v, p_quiet));
    }
    let (r, sz) = st.mem[idx].num_in(&st.facts, lo, &hi)?;
    let (base, quiet) = value_at_bytes(ctx, st, area, lo, n, one, idx + 1)?;
    let v = put_bytes(st, base, &r_sub(&p_lo, lo), &r, sz);
    Some((v, p_quiet && quiet))
}

/// Lower than any place of a frame.
pub fn lowest() -> Int {
    -pow2(64)
}

impl SymState {
    /// Something is written: a piece in front.
    pub fn write(&mut self, p: Piece) {
        self.mem.retain(|q| !p.covers(q));
        self.mem.insert(0, p);
    }

    /// A value is written, `n` bytes from `lo` on: as a whole, and the places replaced in it as pieces of their own.
    pub fn lay(&mut self, area: Area, lo: &Row, n: usize, quiet: bool, v: &SpecVal) {
        match v {
            SpecVal::Put(base, at, r) => {
                self.lay(area, lo, n, quiet, base);
                self.write(Piece::new(area, r_add(lo, at), r_const_i64(1), vec![Says::Num(r.clone())], quiet));
            }
            _ => self.write(Piece::new(area, lo.clone(), r_const_u64(n as u64), vec![Says::Value(v.clone(), lo.clone())], quiet)),
        }
    }

    /// Nothing is known of the frame below the stack pointer. (A piece must not be taken out: what an older one says of the same
    /// bytes would come to light. To forget is to write a piece that says nothing.)
    pub fn forget_below(&mut self, sp: &Int) {
        if self.mem.iter().any(|p| p.area == Area::Frame && !number(&p.lo).is_some_and(|o| sp <= o)) {
            self.write(Piece::new(Area::Frame, r_const(lowest()), r_const(sp - lowest()), Vec::new(), false));
        }
    }

    /// The number in the eight bytes of the frame at `o`, where one stands there as such.
    pub fn cell_at(&self, o: i64) -> Option<&Row> {
        let p = whole_at(&self.facts, Area::Frame, &self.mem, &r_const_i64(o), &r_const(Int::from(o) + 8))?;
        (p.lo == r_const_i64(o) && p.len == r_const_i64(8)).then(|| p.num()).flatten()
    }

    /// Word `k` of an array as it was at entry, of which register `b` held the address: by what was read of it before, or a word of the table.
    /// (`Sym.entryWord`)
    pub fn entry_word(&mut self, src: &SpecVal, b: usize, k: usize) -> usize {
        match read_before(self, src, &r_const_u64(4 * k as u64), 4) {
            Some(r) => self.tab.w_atom_k(&self.known_div_rem, &self.var_to_term, &r),
            None => self.tab.intern(WordNode::Input(b, k)),
        }
    }

    /// The words of an array that is known as one value: each is the read of its four bytes. (`Sym.valueWords`)
    fn value_words(&mut self, v: &SpecVal, count: usize) -> Vec<usize> {
        let word = |k: usize| {
            let at = r_const_u64(4 * k as u64);
            let r = read_before(self, v, &at, 4).unwrap_or_else(|| r_var(span_at(self, v, &at, 4)));
            self.tab.w_atom_k(&self.known_div_rem, &self.var_to_term, &r)
        };
        (0..count).map(word).collect()
    }

    /// A value as a key. An array that a definition gives is one by its words, of which it is known from then on what they are. None: that is not
    /// followed, and nothing has changed. (`Sym.holdWords`)
    fn hold_words(&mut self, ctx: &FnCtx<'_>, fuel: usize, v: &SpecVal) -> Option<FlatKey> {
        if !can_hold(ctx, fuel, v) {
            return None;
        }
        match v {
            _ if fuel == 0 => key_of(ctx, v),
            SpecVal::Made(_) => {
                let ids = words_made(v)?.iter().map(|r| self.tab.w_atom_k(&self.known_div_rem, &self.var_to_term, r)).collect();
                Some(FlatKey::WBytes(ids))
            }
            SpecVal::MutCall(n, f, vs) => {
                let ids = self.value_words(v, (n / 4) as usize);
                let known = self.known_calls.by_fn.get(f).is_some_and(|uses| uses.iter().any(|(_, known)| *known == ids));
                if !known && vs.iter().all(|v| can_hold(ctx, fuel - 1, v)) {
                    let keys = vs.iter().map(|v| self.hold_words(ctx, fuel - 1, v)).collect::<Option<Vec<_>>>()?;
                    self.known_calls.add(f, keys, ids.clone());
                }
                Some(FlatKey::WBytes(ids))
            }
            _ => key_of(ctx, v),
        }
    }

    fn touch_these(&mut self, ctx: &FnCtx<'_>, which: &[bool], run: Option<usize>) {
        let run = run.and_then(|w| Some((ctx.outs_list[w].base, ctx.out_size(w)?)));
        let mut mem = std::mem::take(&mut self.mem);
        for (p, _) in mem.iter_mut().zip(which).filter(|(_, w)| **w) {
            p.add_words(ctx, run, self);
        }
        self.mem = mem;
    }

    /// The words of the run given to write are put into the table, wherever a piece of it is whole words.
    pub fn touch(&mut self, ctx: &FnCtx<'_>, w: usize) {
        let which: Vec<bool> = self.mem.iter().map(|p| p.area == Area::Out(w)).collect();
        self.touch_these(ctx, &which, Some(w));
    }

    /// The same where a piece has some of the bytes of it from `lo` to before `hi`.
    pub fn touch_part(&mut self, ctx: &FnCtx<'_>, w: usize, lo: &Int, hi: &Int) {
        let which = self.reaching(Area::Out(w), lo, hi);
        self.touch_these(ctx, &which, Some(w));
    }

    /// Which pieces are not seen to have none of these bytes.
    fn reaching(&self, area: Area, lo: &Int, hi: &Int) -> Vec<bool> {
        let (lo, hi) = (r_const(lo.clone()), r_const(hi.clone()));
        self.mem.iter().map(|p| p.area == area && !p.apart(&self.facts, &lo, &hi)).collect()
    }

    pub fn touch_named(&mut self, ctx: &FnCtx<'_>, run: &str) {
        if let Some(w) = ctx.outs_list.iter().position(|o| o.name == run) {
            self.touch(ctx, w);
        }
    }

    /// The same for the bytes of the frame from `lo` to before `hi`.
    pub fn touch_frame(&mut self, ctx: &FnCtx<'_>, lo: &Int, hi: &Int) {
        let which = self.reaching(Area::Frame, lo, hi);
        self.touch_these(ctx, &which, None);
    }

    /// The same for the `n` bytes from the place `o` of an area on.
    pub fn touch_at(&mut self, ctx: &FnCtx<'_>, area: Area, o: &Int, n: usize) {
        match area {
            Area::Out(w) => self.touch(ctx, w),
            Area::Frame => self.touch_frame(ctx, o, &(o + n)),
        }
    }

    /// A number that was read where a word of the table is known to stand is that word. (`Sym.isTerm`)
    fn is_term(&mut self, r: &Row, term: usize) {
        let Some(v) = r_var_idx(r) else { return };
        let known = self.var_to_term.contains_key(&v);
        if !known && !matches!(self.tab.arr.get(term), Some(WordNode::Atom(a)) if a == r) && self.tab.find(&WordNode::Atom(r.clone())).is_none() {
            self.is_word_of(v, term);
        }
    }

    /// The word of the table that is known to stand at `o`.
    pub fn word_at(&self, area: Area, o: &Int) -> Option<usize> {
        let p = whole_at(&self.facts, area, &self.mem, &r_const(o.clone()), &r_const(o + 4))?;
        let k: Int = o - number(&p.lo)?;
        if k < Int::zero() || !rem_floor_pos(&k, &Int::from(4)).is_zero() {
            return None;
        }
        let k = div_floor_pos(&k, &Int::from(4)).to_usize()?;
        p.says.iter().find_map(|x| match x {
            Says::Words(ids) => ids.get(k).copied(),
            _ => None,
        })
    }

    /// The words from `o` on, `count` of them.
    pub fn words_at(&self, area: Area, o: &Int, count: usize) -> Option<Vec<usize>> {
        (0..count).map(|k| self.word_at(area, &(o + 4 * k))).collect()
    }
}

/// The numbers whose four bytes each such a list is, where it is one written out. (Of `Sym.holdWords`)
fn words_made(v: &SpecVal) -> Option<Vec<Row>> {
    let SpecVal::Made(list) = v else { return None };
    let Some(SpecVal::Items(vs)) = list.by_index() else { return None };
    let numbers = vs.iter().map(|v| match v {
        SpecVal::Row(r) => Some(r.clone()),
        _ => None,
    });
    (list.elem == 4 && list.count == vs.len() as u128).then(|| numbers.collect()).flatten()
}

/// Is there a key for this value?
fn can_hold(ctx: &FnCtx<'_>, fuel: usize, v: &SpecVal) -> bool {
    match v {
        _ if fuel == 0 => key_of(ctx, v).is_some(),
        SpecVal::Made(_) => words_made(v).is_some(),
        SpecVal::MutCall(n, ..) => n % 4 == 0 && *n <= 4096, // (that is work for each word: a longer one is not followed)
        _ => key_of(ctx, v).is_some(),
    }
}

/// May the function read there? A run given only to write is not read, not even where something was written to it.
pub fn readable(ctx: &FnCtx<'_>, area: Area) -> bool {
    match area {
        Area::Frame => true,
        Area::Out(w) => ctx.outs_list[w].readable,
    }
}

/// Which area an address lies in, and where.
pub fn area_of(ctx: &FnCtx<'_>, addr: &Row) -> Option<(Area, Row)> {
    if let Some((w, off)) = find_in_runs(ctx, addr) {
        return Some((Area::Out(w), off));
    }
    let sp = &ctx.entry_regs[ctx.sp_reg];
    addr.coeff_is_one(r_var_idx(sp)?).then(|| (Area::Frame, r_sub(addr, sp)))
}

/// From where to where a function may write now: of a run, all of it; of the frame, what lies above the stack pointer, where that
/// stands at a known place in the frame that the contract allows.
pub fn span(ctx: &FnCtx<'_>, st: &SymState, area: Area) -> Result<(Int, Row), String> {
    match area {
        Area::Frame => match ctx.cur_sp_off(st) {
            Some(sp) if sp <= 0 && -(ctx.fn_decl.stack as i128) <= sp as i128 => Ok((Int::from(sp), r_const_i64(0))),
            _ => Err("the stack pointer is not at a known place in the frame that the contract allows".to_string()),
        },
        Area::Out(w) => Ok((Int::zero(), ctx.outs_list[w].len.row())),
    }
}

/// `size` bytes from `o` on lie in the area: in the run, or in the frame in use. What is shown of a place that is no number is
/// kept, so that others are seen to be apart from it.
pub fn in_area(ctx: &FnCtx<'_>, st: &mut SymState, area: Area, o: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let (lo, hi) = span(ctx, st, area)?;
    let from = r_sub(o, &r_const(lo));
    let to = r_sub(&r_sub(&hi, &r_const_u64(size as u64)), o);
    entail(&st.facts, &from, stream)?;
    entail(&st.facts, &to, stream)?;
    if number(o).is_none() {
        st.facts.push(from);
        st.facts.push(to);
    }
    Ok(())
}

/// `x` divided by 256, and what is left.
pub fn div_byte(st: &mut SymState, x: &Row) -> (Row, Row) {
    let m = Int::from(256);
    if let Some(v) = x.v.iter().map(|(i, c)| div_exact_pos(c, &m).map(|q| (*i, q))).collect::<Option<Vec<_>>>() {
        return (Row { c: div_floor_pos(&x.c, &m), v }, r_const(rem_floor_pos(&x.c, &m)));
    }
    if st.facts.plain(&r_sub(&r_const_i64(255), x)) {
        return (r_const_i64(0), x.clone());
    }
    sym_split(&st.facts, x, &m, &st.word32_vars).unwrap_or_else(|| quot_rem(x, &m, st, true))
}

/// A number is written. One byte is taken modulo 256 so `value_at` can put it into an array value; wider stores stay whole pieces.
pub fn store_number(ctx: &FnCtx<'_>, st: &mut SymState, addr: &Row, size: usize, x: &Row, quiet: bool, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let Some((area, o)) = area_of(ctx, addr) else {
        return Err("a write to a run given only to read, or to no run given".to_string());
    };
    in_area(ctx, st, area, &o, size, stream)?;
    let v = if size == 1 { div_byte(st, x).1 } else { x.clone() };
    st.write(Piece::new(area, o, r_const_u64(size as u64), vec![Says::Num(v)], quiet));
    Ok(())
}

/// The known words of a vector register are written.
pub fn store_words(ctx: &FnCtx<'_>, st: &mut SymState, addr: &Row, ids: &[usize], width: usize, stream: &mut ProofStream<'_>) -> Result<(), String> {
    let Some((area, o)) = area_of(ctx, addr) else {
        return Err(format!("{} bytes written to what is no run given to write", 4 * width));
    };
    if ids.len() != width {
        return Err("the vector store's width does not match its known lanes".to_string());
    }
    in_area(ctx, st, area, &o, 4 * width, stream)?;
    st.write(Piece::new(area, o, r_const_u64(4 * width as u64), vec![Says::Words(ids.to_vec())], false));
    Ok(())
}

/// The number that bytes `k` to `k + size - 1` are, of a number `x` of which the lowest `n` bytes stand there.
pub fn part_of(st: &mut SymState, x: &Row, k: usize, n: &Int, size: usize) -> Row {
    let q = sym_quot(x, &pow2(8 * k as u32), st);
    if k + size == 8 && *n == Int::from(8) { q } else { sym_low(&q, &pow2(8 * size as u32), st) }
}

/// Whether bytes `k` to `k + size - 1` of these words are a number that is read off them: two words, or part of one.
fn in_words(ids: &[usize], k: usize, size: usize) -> bool {
    k / 4 < ids.len() && (if k % 4 == 0 && size == 8 { k / 4 + 1 < ids.len() } else { k % 4 + size <= 4 })
}

fn part_of_words(st: &mut SymState, ids: &[usize], k: usize, size: usize) -> Row {
    let low = val_of_term(st, ids[k / 4]);
    if k % 4 == 0 && size == 8 {
        let high = val_of_term(st, ids[k / 4 + 1]);
        return r_add(&low, &r_scale(&Int::from(W32_U64), &high));
    }
    part_of(st, &low, k % 4, &Int::from(4), size)
}

/// The number of `size` bytes from byte `r` on of thing `q` of a list made thing by thing: a part of what the list says that it is. (`Core.readThing`)
fn read_thing(ctx: &FnCtx<'_>, st: &mut SymState, list: &Each, q: Row, r: usize, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    let below = pow2(8 * list.elem as u32);
    // of a use of a definition the proof says whether it is held or opened
    let (v, hi) = thing(ctx, st, list, &q, stream)?;
    let v = as_num_with(ctx, v, hi, st, Some(stream), 64, true)?;
    let top = r_sub(&r_const(below - 1), &v);
    if !st.facts.plain(&top) {
        st.facts.push(top);
    }
    if !st.facts.plain(&v) {
        st.facts.push(v.clone());
    }
    Ok(part_of(st, &v, r, &Int::from(list.elem), size))
}

/// The number of `size` bytes from byte `k` on of such a list: they are of one thing, or of several one after the other. (`Core.readMade`)
pub fn read_made(ctx: &FnCtx<'_>, st: &mut SymState, list: &Each, k: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    let (mut whole, mut done) = (r_const_i64(0), 0);
    while done < size {
        let (q, r) = split_terms(&r_add(k, &r_const_u64(done as u64)), &Int::from(list.elem));
        let r = number(&r).and_then(|r| r.to_usize()).ok_or("a read of a list at a place that is not seen to be that of an element")?;
        let here = (list.elem - r).min(size - done); // so many bytes has this thing of them
        let x = read_thing(ctx, st, list, q, r, here, stream)?;
        whole = r_add(&whole, &r_scale(&pow2(8 * done as u32), &x));
        done += here;
    }
    Ok(whole)
}

/// The number of `size` bytes at `o`, which this piece has: a number that was written, an element of a list, words, a byte of a
/// value, in this order. (Eight bytes are two words before they are bytes of a value.)
pub fn read_piece(ctx: &FnCtx<'_>, st: &mut SymState, p: &Piece, o: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    let k = st.facts.const_of(&r_sub(o, &p.lo));
    let values = p.values(&st.facts, true);
    let r = if let (Some(x), Some(k), Some(n)) = (p.num(), &k, number(&p.len)) {
        part_of(st, x, k.to_usize().unwrap_or(0), n, size)
    } else if let Some(Says::Made(list, _, start)) = p.says.iter().find(|x| matches!(x, Says::Made(l, ..) if !(l.array().is_some() && !values.is_empty()))) {
        read_made(ctx, st, list, &r_sub(o, start), size, stream)?
    } else {
        let words = k.and_then(|k| k.to_usize()).and_then(|k| {
            p.says.iter().find_map(|x| match x {
                Says::Words(ids) if in_words(ids, k, size) => Some((ids, k)),
                _ => None,
            })
        });
        let bytes = values.iter().find(|(v, _)| matches!(v, SpecVal::MutCall(..))).filter(|_| size != 8 || words.is_none());
        match (bytes, words, values.first()) {
            (Some((v, start)), _, _) | (None, None, Some((v, start))) => read_array(ctx, st, v, &r_sub(o, start), size, stream)?,
            (None, Some((ids, k)), _) => part_of_words(st, ids, k, size),
            (None, None, None) => return Err(not_known(p.area)),
        }
    };
    if size == 4 && p.has_words() {
        if let Some(id) = number(o).and_then(|at| st.word_at(p.area, at)) {
            st.is_term(&r, id);
        }
    }
    Ok(r)
}

/// The number of `size` bytes that stands at `o`, stretch by stretch. Where it is not seen at once which of the bytes a piece has,
/// the proof says so: two places of one byte are compared, and any other is shown to lie in the piece.
pub fn load_at(ctx: &FnCtx<'_>, st: &mut SymState, area: Area, o: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    let (mut o, mut size) = (o.clone(), size);
    let (mut sum, mut unit) = (r_const_i64(0), Int::from(1));
    // each round reads a byte, or settles which of these bytes one piece has
    for _ in 0..=size + st.mem.len() {
        let top = r_add(&o, &r_const_u64(size as u64));
        let after = |st: &SymState, r: &Row| st.facts.const_of(&r_sub(r, &o));
        let first = stretches(&st.facts, area, &st.mem, &o, &top).first().and_then(|t| {
            let n = after(st, &t.hi).filter(|n| *n > Int::zero())?.to_usize()?;
            (after(st, &t.lo)?.is_zero()).then_some((t.piece?.clone(), n))
        });
        if let Some((p, n)) = first {
            let n = n.min(size);
            let x = read_piece(ctx, st, &p, &o, n, stream)?;
            sum = r_add(&sum, &r_scale(&unit, &x));
            if n == size {
                return Ok(sum);
            }
            unit *= pow2(8 * n as u32);
            o = r_add(&o, &r_const_u64(n as u64));
            size -= n;
            continue;
        }
        let unclear = st.mem.iter().find(|p| {
            p.area == area
                && !p.apart(&st.facts, &o, &top)
                && !p.clip(&st.facts, &o, &top).is_some_and(|(l, h)| after(st, &l).is_some() && after(st, &h).is_some())
        });
        let Some(p) = unclear.cloned() else {
            return Err(not_known(area));
        };
        let (from, to) = (r_sub(&o, &p.lo), r_sub(&p.hi(), &top));
        if size == 1 && number(&p.len) == Some(&Int::from(1)) {
            match compare_rows(&st.facts, &o, &p.lo, stream)? {
                CmpOrd::Eq => {
                    st.facts.push(r_sub(&p.lo, &o));
                    st.facts.push(from);
                }
                CmpOrd::Lt => st.facts.push(r_sub(&p.lo, &top)),
                CmpOrd::Gt => st.facts.push(r_sub(&o, &p.hi())),
            }
        } else {
            entail(&st.facts, &from, stream)?;
            entail(&st.facts, &to, stream)?;
            st.facts.push(from);
            st.facts.push(to);
        }
    }
    Err("a read of memory comes to no end".to_string())
}

/// A number read from the frame or from a run given to write.
pub fn load_number(ctx: &FnCtx<'_>, st: &mut SymState, area: Area, o: &Row, size: usize, stream: &mut ProofStream<'_>) -> Result<Row, String> {
    if let Area::Out(_) = area {
        if !readable(ctx, area) {
            return Err("a read of a run given only to write".to_string());
        }
        in_area(ctx, st, area, o, size, stream)?;
    }
    load_at(ctx, st, area, o, size, stream)
}

/// After an instruction the stack pointer is at a known place in the frame that the contract allows, and nothing is remembered below it.
pub fn settle(ctx: &FnCtx<'_>, st: &mut SymState) -> Result<(), String> {
    let (sp, _) = span(ctx, st, Area::Frame)?;
    st.forget_below(&sp);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(lo: i64, len: i64, value: i64) -> Piece {
        Piece::new(Area::Frame, r_const_i64(lo), r_const_i64(len), vec![Says::Num(r_const_i64(value))], true)
    }

    fn seen(facts: &FactList, mem: &[Piece], lo: &Row, hi: &Row) -> Vec<(Row, Row, Option<Row>)> {
        stretches(facts, Area::Frame, mem, lo, hi).into_iter().map(|t| (t.lo, t.hi, t.piece.and_then(|p| p.num().cloned()))).collect()
    }

    /// A store in the middle of an older one leaves its two ends, and what was never written is not known.
    #[test]
    fn the_newest_piece_has_the_byte() {
        let n = r_const_i64;
        let mem = [at(4, 2, 1), at(0, 8, 2)];
        let got = seen(&FactList::new(), &mem, &n(0), &n(10));
        assert_eq!(got, vec![(n(0), n(4), Some(n(2))), (n(4), n(6), Some(n(1))), (n(6), n(8), Some(n(2))), (n(8), n(10), None)]);
    }

    /// Of a piece at a place that may or may not be among the bytes, nothing is known of any of them; once it is known to lie
    /// before them, they are what they were.
    #[test]
    fn a_place_that_is_not_known_hides_the_rest() {
        let (n, x) = (r_const_i64, r_var(0));
        let mem = [Piece::new(Area::Frame, x.clone(), n(1), vec![Says::Num(n(9))], true), at(0, 8, 2)];
        let mut facts = FactList::new();
        assert_eq!(seen(&facts, &mem, &n(4), &n(8)), vec![(n(4), n(8), None)]);
        facts.push(r_sub(&n(3), &x));
        assert_eq!(seen(&facts, &mem, &n(4), &n(8)), vec![(n(4), n(8), Some(n(2)))]);
    }

    /// A piece leaves the list only under one that has all of its bytes; to forget is to write what says nothing.
    #[test]
    fn a_piece_leaves_only_when_all_of_it_is_covered() {
        let mut st = SymState::default();
        for p in [at(-16, 8, 1), at(-12, 4, 2), at(-12, 4, 3)] {
            st.write(p);
        }
        assert_eq!(st.mem, vec![at(-12, 4, 3), at(-16, 8, 1)]);
        st.forget_below(&Int::from(-12));
        assert_eq!(seen(&st.facts, &st.mem, &r_const_i64(-16), &r_const_i64(-12)), vec![(r_const_i64(-16), r_const_i64(-12), None)]);
        assert_eq!(seen(&st.facts, &st.mem, &r_const_i64(-12), &r_const_i64(-8)), vec![(r_const_i64(-12), r_const_i64(-8), Some(r_const_i64(3)))]);
    }
}
