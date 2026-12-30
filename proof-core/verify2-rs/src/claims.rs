//! What the states of this verifier claim, held against runs of the code.
//!
//! `accord-verify-lean` has a theorem: at every instruction, what its state says is so of the machine (`Holds` in `SoundState.lean`). This
//! verifier has none, so the same is tested here. `test_claims.py` runs functions with `core/conc.py`, which was compared with
//! processors, and writes down the machine before each instruction. Then the function is verified, and each state of the verifier is
//! compared with the runs that come there: registers, flags, inequalities, the frame, arrays, words, vectors, and what definitions
//! give. Two runs that differ only in what is kept out of the trace go together: what has no mark must be the same in both.
//! Of a function that the verifier accepts, each run ends as its contract says, and the two of a pair show the same of themselves.
//!
//! An unknown of the verifier is a number that exists. Its value is what the rules say it was made of, or what the machine shows.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use num_bigint::Sign;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{pow2, r_neg, r_var_idx, Int, Row};
use crate::calls::{callee_arg_regs, callee_keeps_set, callee_keeps_vec_set, callee_ret_reg};
use crate::expr::{r_row_upper, view_width};
use crate::memory::{lowest, Area, Says};
use crate::parser::{ArgKind, DefDecl, FnDecl, SExpr};
use crate::state::*;
use crate::table::{EffExpr, EffStmt};
use crate::word::{WordBinOp, WordNode, WordShiftOp, WordTab};

type Memory = HashMap<u64, u8>;
type Lanes = [Option<u32>; 16];

/// The machine before one instruction. A flag or a lane that the instructions before leave open has no value.
#[derive(Clone, Debug)]
struct Moment {
    pc: u64,
    zf: Option<bool>,
    cf: Option<bool>,
    regs: Vec<u64>,
    vec: Rc<Vec<Lanes>>,
    mem: Rc<Memory>,
}

/// A run that comes to a state of the verifier: which moment of it is next, and what the unknowns are.
#[derive(Clone, Debug)]
struct At {
    run: usize,
    next: usize,
    unknowns: Vec<Option<Int>>,
}

/// What a state of the verifier carries with it under test.
#[derive(Clone, Debug, Default)]
pub struct Trail {
    node: usize,
    at: Vec<At>,
    /// At a place: how many unknowns have the values that they had on first coming there.
    pub kept: Option<usize>,
}

// ---- What contracts mean

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Val {
    Int(Int),
    Bool(bool),
    List(Rc<Vec<Val>>),
}

fn number(n: impl Into<Int>) -> Val {
    Val::Int(n.into())
}

fn low32(n: &Int) -> u32 {
    n.mod_floor(&pow2(32)).to_u32().unwrap()
}

fn low64(n: &Int) -> u64 {
    n.mod_floor(&pow2(64)).to_u64().unwrap()
}

fn list_of_bytes(bs: impl IntoIterator<Item = u8>) -> Val {
    Val::List(Rc::new(bs.into_iter().map(number).collect()))
}

fn list_of_words(ws: &[u32]) -> Val {
    Val::List(Rc::new(ws.iter().map(|w| number(*w)).collect()))
}

fn bytes_in(v: &Val) -> Option<Vec<u8>> {
    let Val::List(l) = v else { return None };
    l.iter().map(|x| match x { Val::Int(n) => n.to_u8(), _ => None }).collect()
}

fn operation(op: &str, a: Val, b: Val) -> Option<Val> {
    let (Val::Int(a), Val::Int(b)) = (a, b) else { return None };
    let nat = !a.is_negative() && !b.is_negative();
    Some(match op {
        "+" => Val::Int(a + b),
        "-" if b <= a => Val::Int(a - b),
        "*" => Val::Int(a * b),
        "==" => Val::Bool(a == b),
        "!=" => Val::Bool(a != b),
        "<" => Val::Bool(a < b),
        "<=" => Val::Bool(a <= b),
        ">" => Val::Bool(a > b),
        ">=" => Val::Bool(a >= b),
        "%" if b.is_positive() => Val::Int(a.mod_floor(&b)),
        "/" if b.is_positive() => Val::Int(a.div_floor(&b)),
        "|" if nat => Val::Int(a | b),
        "&" if nat => Val::Int(a & b),
        "^" if nat => Val::Int(a ^ b),
        "+32" if nat => number(low32(&a).wrapping_add(low32(&b))),
        "-32" if nat => number(low32(&a).wrapping_sub(low32(&b))),
        "*32" if nat => number(low32(&a).wrapping_mul(low32(&b))),
        ">>>32" if nat && a < pow2(32) && b <= Int::from(32) => {
            number(a.to_u32()?.rotate_right(b.to_u32()? % 32))
        }
        ">>32" if nat && b < Int::from(32) => Val::Int(a.div_floor(&pow2(b.to_u32()?))),
        "+64" if nat => number(low64(&a).wrapping_add(low64(&b))),
        "-64" if nat => number(low64(&a).wrapping_sub(low64(&b))),
        "*%" if nat => Val::Int((a * b).mod_floor(&pow2(64))),
        ">>>" if nat && a < pow2(64) && b <= Int::from(64) => {
            let av = a.to_u64()?;
            let bv = b.to_u32()?;
            Val::Int(Int::from(av.rotate_right(bv % 64)))
        }
        _ => return None,
    })
}

fn own_function(f: &str, args: &[Val]) -> Option<Val> {
    Some(match (f, args) {
        ("len", [Val::List(l)]) => number(l.len()),
        ("word" | "lo", [Val::Int(n)]) if !n.is_negative() => number(low32(n)),
        ("counter", [Val::Int(n)]) if !n.is_negative() => number(low64(n)),
        ("hi", [Val::Int(n)]) if !n.is_negative() => number((low64(n) >> 32) as u32),
        ("words", [l]) => {
            let bs = bytes_in(l)?;
            (bs.len() % 4 == 0).then_some(())?;
            Val::List(Rc::new(bs.chunks(4).map(|c| number(u32::from_le_bytes(c.try_into().unwrap()))).collect()))
        }
        ("bytes_of", [Val::List(l)]) => {
            let ws: Option<Vec<u32>> = l.iter().map(|x| match x { Val::Int(n) => n.to_u32(), _ => None }).collect();
            list_of_bytes(ws?.iter().flat_map(|w| w.to_le_bytes()))
        }
        ("le_bytes", [Val::Int(w), Val::List(l)]) => {
            let w = w.to_usize().filter(|w| [1, 2, 4, 8].contains(w))?;
            let ns: Option<Vec<u64>> = l
                .iter()
                .map(|x| match x { Val::Int(n) if *n < pow2(8 * w as u32) => n.to_u64(), _ => None })
                .collect();
            list_of_bytes(ns?.iter().flat_map(|n| n.to_le_bytes()[..w].to_vec()))
        }
        (_, [Val::List(l), Val::Int(o)]) => {
            let (o, w) = (o.to_usize()?, view_width(f)?);
            let mut sum = Int::zero();
            for x in l.get(o..o.checked_add(w)?)?.iter().rev() {
                let Val::Int(x) = x else { return None };
                sum = sum * 256 + x;
            }
            Val::Int(sum)
        }
        _ => return None,
    })
}

/// What an expression of a contract means: `evalSpec` in `Contract.lean`. Nothing, where it has no value.
fn meaning(defs: &HashMap<String, DefDecl>, fuel: usize, env: &mut Vec<(String, Val)>, e: &SExpr) -> Option<Val> {
    let fuel = fuel.checked_sub(1)?;
    let SExpr::List(items) = e else { return None };
    let (head, rest) = items.split_first()?;
    let int = |v: Option<Val>| match v { Some(Val::Int(n)) => Some(n), _ => None };
    match (head.as_atom()?, rest) {
        ("num", [n]) => crate::arith::parse_int(n.as_atom()?).ok().filter(|n| !n.is_negative()).map(Val::Int),
        ("name", [x]) => env.iter().rev().find(|(y, _)| Some(y.as_str()) == x.as_atom()).map(|(_, v)| v.clone()),
        ("bin", [op, a, b]) => {
            let (a, b) = (meaning(defs, fuel, env, a)?, meaning(defs, fuel, env, b)?);
            operation(op.as_atom()?, a, b)
        }
        ("ifx", [c, a, b]) => match meaning(defs, fuel, env, c)? {
            Val::Bool(true) => meaning(defs, fuel, env, a),
            Val::Bool(false) => meaning(defs, fuel, env, b),
            _ => None,
        },
        ("index", [a, i]) => match meaning(defs, fuel, env, a)? {
            Val::List(l) => l.get(int(meaning(defs, fuel, env, i))?.to_usize()?).cloned(),
            _ => None,
        },
        ("call", [f, args @ ..]) => {
            let vs: Option<Vec<Val>> = args.iter().map(|a| meaning(defs, fuel, env, a)).collect();
            use_of(defs, fuel, f.as_atom()?, vs?)
        }
        ("list", items) => items.iter().map(|x| meaning(defs, fuel, env, x)).collect::<Option<Vec<_>>>().map(|v| Val::List(Rc::new(v))),
        ("let", [x, e, rest]) => {
            let v = meaning(defs, fuel, env, e)?;
            env.push((x.as_atom()?.to_string(), v));
            let out = meaning(defs, fuel, env, rest);
            env.pop();
            out
        }
        ("each", [e, x, a, b]) => {
            let (a, b) = (int(meaning(defs, fuel, env, a))?, int(meaning(defs, fuel, env, b))?);
            let mut out = Vec::new();
            for k in 0..(b - &a).to_usize().unwrap_or(0) {
                env.push((x.as_atom()?.to_string(), Val::Int(&a + Int::from(k))));
                let v = meaning(defs, fuel, env, e);
                env.pop();
                out.push(v?);
            }
            Some(Val::List(Rc::new(out)))
        }
        ("slice", [a, lo, hi]) => match meaning(defs, fuel, env, a)? {
            Val::List(l) => {
                let (lo, hi) = (int(meaning(defs, fuel, env, lo))?.to_usize()?, int(meaning(defs, fuel, env, hi))?.to_usize()?);
                l.get(lo..hi).map(|part| Val::List(Rc::new(part.to_vec())))
            }
            _ => None,
        },
        ("with", [a, puts @ ..]) => {
            let Val::List(mut l) = meaning(defs, fuel, env, a)? else { return None };
            let vec = Rc::make_mut(&mut l);
            for put in puts.chunks(2) {
                let [i, x] = put else { return None };
                let i = int(meaning(defs, fuel, env, i))?.to_usize()?;
                *vec.get_mut(i)? = meaning(defs, fuel, env, x)?;
            }
            Some(Val::List(l))
        }
        _ => None,
    }
}

thread_local! {
    static USE_MEMO: RefCell<HashMap<(String, Vec<Val>), Option<Val>>> = RefCell::new(HashMap::new());
}

fn use_of(defs: &HashMap<String, DefDecl>, fuel: usize, f: &str, args: Vec<Val>) -> Option<Val> {
    if let Some(d) = defs.get(f) {
        (d.params.len() == args.len()).then_some(())?;
        if fuel == DEEP {
            let key = (f.to_string(), args.clone());
            if let Some(hit) = USE_MEMO.with(|m| m.borrow().get(&key).cloned()) {
                return hit;
            }
            let out = meaning(defs, fuel, &mut d.params.iter().cloned().zip(args).collect(), &d.body);
            USE_MEMO.with(|m| { m.borrow_mut().insert(key, out.clone()); });
            return out;
        }
        return meaning(defs, fuel, &mut d.params.iter().cloned().zip(args).collect(), &d.body);
    }
    own_function(f, &args)
}

const DEEP: usize = 3000;

// ---- What a state claims, of one moment of a run

struct World<'a> {
    ctx: &'a FnCtx<'a>,
    start: &'a Moment,
    now: &'a Moment,
}

fn row(at: &At, r: &Row) -> Option<Int> {
    let mut n = r.c.clone();
    for (i, c) in &r.v {
        n += c * at.unknowns.get(*i)?.as_ref()?;
    }
    Some(n)
}

/// A row has this value: so an unknown in it has one, where the others have, and so have two, where they are words side by side
/// (`v + 2^32 w`: the eight bytes that a called function has written).
fn fit(at: &mut At, r: &Row, value: &Int) {
    let open: Vec<&(usize, Int)> = r.v.iter().filter(|(i, _)| at.unknowns[*i].is_none()).collect();
    let mut rest = value - &r.c;
    for (j, d) in &r.v {
        rest -= d * at.unknowns[*j].clone().unwrap_or_default();
    }
    match open[..] {
        [(i, c)] if rest.is_multiple_of(c) => at.unknowns[*i] = Some(rest / c),
        [(v, one), (w, much)] if one.is_one() && *much == pow2(32) => {
            let (high, low) = rest.div_mod_floor(much);
            at.unknowns[*v] = Some(low);
            at.unknowns[*w] = Some(high);
        }
        _ => {}
    }
}

fn bytes_at(mem: &Memory, at: &Int, n: usize) -> Option<Vec<u8>> {
    let a = at.to_u64()?;
    (0..n as u64).map(|k| mem.get(&a.checked_add(k)?).copied()).collect()
}

fn load(mem: &Memory, at: &Int, n: usize) -> Option<Int> {
    bytes_at(mem, at, n).map(|bs| Int::from_bytes_le(Sign::Plus, &bs))
}

/// Where a piece lies in a run: in which area, from where to before where.
type Place = (Area, Int, Int);

/// No newer piece than number `k` has this byte.
fn is_open(places: &[Place], k: usize, b: &Int) -> bool {
    !places[..k].iter().any(|(area, lo, hi)| *area == places[k].0 && lo <= b && b < hi)
}

/// The bytes of piece `k` that no newer one has.
fn open(places: &[Place], k: usize) -> Vec<Int> {
    let (_, lo, hi) = &places[k];
    let n = (hi - lo).to_i64().unwrap_or(0);
    (0..n).map(|i| lo + i).filter(|b| is_open(places, k, b)).collect()
}

macro_rules! claim {
    ($is:expr, $($what:tt)*) => { if !$is { return Err(format!($($what)*)); } };
}

impl World<'_> {
    /// (It is register 4 of both processors here, as in `table.rs`.)
    fn sp(&self) -> Int {
        Int::from(self.start.regs[4])
    }

    /// The address and the size of a run given to write.
    fn run(&self, w: usize) -> (Int, usize) {
        let (_, r, n) = &self.ctx.outs_list[w];
        (Int::from(self.start.regs[*r]), *n)
    }

    /// The address of the place 0 of an area; and from where to before where the function may write in it.
    fn area(&self, area: Area) -> (Int, Int, Int) {
        match area {
            Area::Frame => (self.sp(), lowest(), Int::zero()),
            Area::Out(w) => {
                let (at, n) = self.run(w);
                (at, Int::zero(), Int::from(n))
            }
        }
    }

    fn byte(&self, area: Area, b: &Int) -> Option<u8> {
        self.now.mem.get(&(self.area(area).0 + b).to_u64()?).copied()
    }

    /// Where the pieces lie. One of which that is not known yet may lie over all of its area.
    fn places(&self, at: &At, st: &SymState) -> Vec<Place> {
        let place = |p: &crate::memory::Piece| {
            let (lo, hi) = row(at, &p.lo).zip(row(at, &p.hi())).unwrap_or_else(|| (lowest(), -lowest()));
            (p.area, lo, hi)
        };
        st.mem.iter().map(place).collect()
    }

    /// So many bytes behind the address that a register held at entry, as they were then.
    fn input(&self, r: usize, byte: usize, n: usize) -> Option<Int> {
        load(&self.start.mem, &(Int::from(self.start.regs[r]) + Int::from(byte)), n)
    }

    fn made(&self, at: &At, m: &Made) -> Option<Int> {
        let nat = |r: &Row| row(at, r).and_then(|n| n.to_biguint());
        Some(match m {
            Made::Bin(op, x, y) => {
                let (x, y) = (nat(x)?, nat(y)?);
                match op {
                    KnownBinOp::Or => Int::from(x | y),
                    KnownBinOp::And => Int::from(x & y),
                    KnownBinOp::Xor => Int::from(x ^ y),
                    KnownBinOp::Mul64 => Int::from(x * y).mod_floor(&pow2(64)),
                }
            }
            Made::Shr(x, n) => row(at, x)?.div_floor(&pow2(*n)),
            Made::Low(x, n) => row(at, x)?.mod_floor(&pow2(*n)),
            Made::Rotr(x, n) => Int::from(low32(&row(at, x)?).rotate_right(*n % 32)),
            Made::Mul(x, y) => (row(at, x)? * row(at, y)?).mod_floor(&pow2(32)),
        })
    }

    /// Every term of the table of words, as far as it is known.
    fn terms(&self, at: &At, tab: &WordTab) -> Vec<Option<u32>> {
        let mut out: Vec<Option<u32>> = Vec::with_capacity(tab.arr.len());
        for node in &tab.arr {
            let get = |i: &usize| out.get(*i).copied().flatten();
            let v = match node {
                WordNode::Atom(r) => row(at, r).map(|n| low32(&n)),
                WordNode::Input(r, k) => self.input(*r, 4 * k, 4).map(|n| low32(&n)),
                WordNode::Add(xs) => xs.iter().try_fold(0u32, |sum, (i, c)| Some(sum.wrapping_add(get(i)?.wrapping_mul(*c)))),
                WordNode::Bin(op, a, b) => get(a).zip(get(b)).map(|(a, b)| match op {
                    WordBinOp::Xor => a ^ b,
                    WordBinOp::Mul => a.wrapping_mul(b),
                    WordBinOp::Band => a & b,
                    WordBinOp::Ult => u32::from(a < b),
                }),
                WordNode::Shift(op, a, n) => get(a).map(|a| match op {
                    WordShiftOp::Rotr => a.rotate_right(n % 32),
                    WordShiftOp::Shl => a.checked_shl(*n).unwrap_or(0),
                    WordShiftOp::Shr => a.checked_shr(*n).unwrap_or(0),
                }),
                WordNode::Sel(m, a, b) => get(m).and_then(|m| if m == 0 { get(b) } else { get(a) }),
            };
            out.push(v);
        }
        out
    }

    fn value(&self, at: &At, v: &SpecVal) -> Option<Val> {
        match v {
            SpecVal::Row(r) => row(at, r).map(Val::Int),
            SpecVal::Words(v) => use_of(self.ctx.defs, DEEP, "words", vec![self.value(at, v)?]),
            SpecVal::Items(l) => l.iter().map(|v| self.value(at, v)).collect::<Option<Vec<_>>>().map(|v| Val::List(Rc::new(v))),
            SpecVal::Bool(b) => Some(Val::Bool(*b)),
            SpecVal::Bit(r) => row(at, r).map(|n| Val::Bool(!n.is_zero())),
            SpecVal::Buf(x) => {
                let (base, n) = (row(at, &self.ctx.buf_base[x])?, row(at, &self.ctx.buf_len[x])?.to_usize()?);
                bytes_at(&self.start.mem, &base, n).map(list_of_bytes)
            }
            SpecVal::Slice(x, off, len) => {
                let (base, n) = (row(at, &self.ctx.buf_base[x])? + row(at, off)?, row(at, len)?.to_usize()?);
                bytes_at(&self.start.mem, &base, n).map(list_of_bytes)
            }
            SpecVal::Made(l) => {
                let all: Vec<Int> = (0..l.bytes()).map(Int::from).collect();
                let out = self.elements(at, &l.env, &l.x, &l.body, (l.count, l.elem, false), &Int::from(0), &all).ok()??;
                out.into_iter().collect::<Option<Vec<u8>>>().map(list_of_bytes)
            }
            SpecVal::Call(f, args) | SpecVal::MutCall(_, f, args) => {
                let vs: Option<Vec<Val>> = args.iter().map(|a| self.value(at, a)).collect();
                use_of(self.ctx.defs, DEEP, f, vs?)
            }
            SpecVal::InRun(w) => {
                let (a, n) = self.run(*w);
                bytes_at(&self.start.mem, &a, n).map(list_of_bytes)
            }
            SpecVal::Put(base, o, x) => {
                let Val::List(mut l) = self.value(at, base)? else { return None };
                *Rc::make_mut(&mut l).get_mut(row(at, o)?.to_usize()?)? = Val::Int(row(at, x)?);
                Some(Val::List(l))
            }
        }
    }

    fn key(&self, at: &At, words: &[Option<u32>], k: &FlatKey) -> Option<Val> {
        let all = |ids: &[usize]| ids.iter().map(|i| words[*i]).collect::<Option<Vec<u32>>>();
        match k {
            FlatKey::Num(r) => row(at, r).map(Val::Int),
            FlatKey::Counter(r) => row(at, r).map(|n| number(low64(&n))),
            FlatKey::Word(w) => {
                let add = |sum: u32, (i, c): &(usize, u32)| Some(sum.wrapping_add(words[*i]?.wrapping_mul(*c)));
                w.ts.iter().try_fold(low32(&row(at, &w.row)?), add).map(number)
            }
            FlatKey::Words(ids) => all(ids).map(|ws| list_of_words(&ws)),
            FlatKey::WBytes(ids) => all(ids).map(|ws| list_of_bytes(ws.iter().flat_map(|w| w.to_le_bytes()))),
            FlatKey::Span(r, off, len) => {
                bytes_at(&self.start.mem, &(Int::from(self.start.regs[*r]) + row(at, off)?), row(at, len)?.to_usize()?).map(list_of_bytes)
            }
        }
    }

    /// The values of the unknowns: what the rules say they were made of, and what the machine shows.
    fn settle(&self, at: &mut At, st: &SymState) {
        at.unknowns.resize(st.nvars, None);
        let left = |at: &At| at.unknowns.iter().filter(|v| v.is_none()).count();
        loop {
            let open = left(at);
            for (v, m) in &st.made {
                if at.unknowns[*v].is_none() {
                    at.unknowns[*v] = self.made(at, m);
                }
            }
            for ((x, m), (q, r)) in &st.div_cache {
                if let Some(x) = row(at, x) {
                    fit(at, q, &x.div_floor(m));
                    fit(at, r, &x.mod_floor(m));
                }
            }
            for ((r, c), v) in &st.known_load {
                at.unknowns[*v] = self.input(*r, *c, 8);
            }
            for (v, src, off, w) in &st.spans {
                let val = match src {
                    SpecVal::Buf(x) => row(at, &self.ctx.buf_base[x])
                        .zip(row(at, off))
                        .and_then(|(base, off)| load(&self.start.mem, &(base + off), *w)),
                    _ => self.value(at, src)
                        .and_then(|l| bytes_in(&l))
                        .zip(row(at, off).and_then(|o| o.to_usize()))
                        .and_then(|(bs, k)| {
                            if k + *w <= bs.len() {
                                let mut acc = Int::zero();
                                for j in (0..*w).rev() {
                                    acc = acc * 256u32 + Int::from(bs[k + j]);
                                }
                                Some(acc)
                            } else {
                                None
                            }
                        }),
                };
                if let Some(n) = val {
                    at.unknowns[*v] = Some(n);
                }
            }
            for (a, b) in st.eqs.iter().flat_map(|(a, b)| [(a, b), (b, a)]) {
                if let (SpecVal::Row(r), Some(Val::Int(n))) = (a, self.value(at, b)) {
                    fit(at, r, &n);
                }
            }
            for (r, v) in self.ctx.reg_names.iter().zip(&self.now.regs) {
                fit(at, &st.regs[*r], &Int::from(*v));
            }
            // A term that is an unknown below 2^32, where the machine shows the word.
            let mut shown: Vec<(usize, Option<u32>)> = Vec::new();
            for (x, ids) in &st.vec {
                shown.extend(ids.iter().zip(self.now.vec[*x].iter()).map(|(i, w)| (*i, *w)));
            }
            // And what a piece says of bytes that no newer one has the machine shows too.
            let places = self.places(at, st);
            for (k, p) in st.mem.iter().enumerate().filter(|(k, _)| places[*k].1 != lowest()) {
                let ((zero, _, _), (_, lo, hi)) = (self.area(p.area), &places[k]);
                let here = |o: usize, n: usize| {
                    let from = lo + o;
                    let whole = &from + n <= *hi && (0..n).all(|i| is_open(&places, k, &(&from + i)));
                    if whole { load(&self.now.mem, &(&zero + from), n) } else { None }
                };
                for x in &p.says {
                    match x {
                        Says::Num(r) => {
                            let n = (hi - lo).to_usize().filter(|n| *n <= 8).unwrap_or(0);
                            let small = n == 8 || r_row_upper(&st.facts, r, &st.word32_vars).is_some_and(|most| most < pow2(8 * n as u32));
                            if let Some(is) = here(0, n).filter(|_| small) {
                                fit(at, r, &is);
                            }
                        }
                        Says::Words(ids) => shown.extend(ids.iter().enumerate().map(|(i, id)| (*id, here(4 * i, 4).map(|n| low32(&n))))),
                        _ => {}
                    }
                }
            }
            for (i, w) in shown {
                if let (Some(WordNode::Atom(r)), Some(w)) = (st.tab.arr.get(i), w) {
                    if r_var_idx(r).is_some_and(|v| st.word32_vars.contains(&v) || st.facts.var_upper(v).is_some_and(|u| *u < pow2(32))) {
                        fit(at, r, &Int::from(w));
                    }
                }
            }
            let words = self.terms(at, &st.tab);
            for (v, i) in &st.var_to_term {
                if at.unknowns[*v].is_none() {
                    at.unknowns[*v] = words[*i].map(Int::from);
                }
            }
            for f in st.facts.items.iter().filter(|f| st.facts.contains_exact(&r_neg(f))) {
                fit(at, f, &Int::zero());
            }
            if left(at) == open {
                break;
            }
        }
        // Nothing shows these: any number will do that the inequalities leave.
        for v in 0..st.nvars {
            if at.unknowns[v].is_none() {
                at.unknowns[v] = Some(st.facts.var_lower(v).unwrap_or_default());
            }
        }
    }

    /// Everything that the state says is so of the machine now. (The state is taken apart by name, so that no claim is left out.)
    fn holds(&self, at: &At, st: &SymState) -> Result<(), String> {
        let SymState {
            nvars, opened, regs, marks: _, low_clean: _, flags_zf, flags_cf, flag_mark_zf: _, flag_mark_cf: _, facts, eqs, defined_nat, neq, mem,
            spans, div_cache, made, tab, vec, vec_intact, word32_vars, var_to_term, known_load, known_div_rem,
            known_calls, trail: _,
        } = st;
        claim!(*opened == 0, "{opened} definitions are still open");
        let ev = |r: &Row| row(at, r).ok_or_else(|| format!("an unknown past the {nvars} in use"));
        let words = self.terms(at, tab);
        let den = |i: &usize| words.get(*i).copied().flatten().ok_or_else(|| format!("term {i} is nothing"));
        let dens = |ids: &[usize]| ids.iter().map(den).collect::<Result<Vec<u32>, String>>();
        for (r, v) in self.ctx.reg_names.iter().zip(&self.now.regs) {
            let said = ev(&regs[*r])?;
            claim!(said == Int::from(*v), "register {r} is {v:#x}, and the state says {said:#x}");
        }
        for (name, said, is) in [("zf", flags_zf, self.now.zf), ("cf", flags_cf, self.now.cf)] {
            let Some(rel) = said else { continue };
            let want = match rel { FlagRel::Eq(a, b) => ev(a)? == ev(b)?, FlagRel::Lt(a, b) => ev(a)? < ev(b)? };
            claim!(is == Some(want), "{name} is {is:?}, and the state says {want}");
        }
        for f in &facts.items {
            let n = ev(f)?;
            claim!(!n.is_negative(), "an inequality is off by {n}: {f:?}");
        }
        for r in neq {
            claim!(!ev(r)?.is_zero(), "a difference is nothing: {r:?}");
        }
        for (a, b) in eqs {
            let (x, y) = (self.value(at, a), self.value(at, b));
            claim!(x == y, "{a:?} is {x:?}, and {b:?} is {y:?}");
        }
        for (v, most) in defined_nat {
            let is = self.value(at, v);
            claim!(matches!(&is, Some(Val::Int(n)) if !n.is_negative() && most.as_ref().is_none_or(|m| n < m)), "{v:?} is {is:?}, not below {most:?}");
        }
        let places = self.places(at, st);
        for (k, p) in mem.iter().enumerate().filter(|(_, p)| !p.says.is_empty() || !p.bounds.is_empty()) {
            let ((zero, from, to), (area, lo, hi)) = (self.area(p.area), &places[k]);
            claim!(lo >= hi || from <= *lo && *hi <= to, "a piece from {lo} to {hi} of {area:?}");
            let bytes = open(&places, k);
            for x in &p.says {
                for (b, said) in bytes.iter().zip(self.said(at, &words, x, lo, &bytes)?) {
                    let is = self.byte(*area, b);
                    claim!(said.is_none() || is == said, "byte {b} of {area:?} is {is:?}, and the state says {said:?}: {x:?}");
                }
            }
            for (o, n, most) in p.bounds.iter().filter(|(o, n, _)| (0..*n).all(|i| bytes.contains(&(o + i)))) {
                let is = load(&self.now.mem, &(&zero + o), *n);
                claim!(is.as_ref().is_some_and(|is| is < most), "{area:?} at {o} holds {is:?}, not below {most}");
            }
        }
        let mut seen: Vec<(&SpecVal, Option<Vec<u8>>)> = Vec::new();
        for (v, src, off, w) in spans {
            claim!(matches!(*w, 1 | 2 | 4 | 8), "span width {w} is not 1, 2, 4, or 8");
            let val = at.unknowns[*v].as_ref().ok_or_else(|| format!("span unknown v{v} has no value"))?;
            match src {
                SpecVal::Buf(x) => {
                    let (off, len) = (ev(off)?, ev(&self.ctx.buf_len[x])?);
                    claim!(!off.is_negative() && &off + Int::from(*w) <= len, "span {off}..+{w} of the {len} of {x}");
                    let was = load(&self.start.mem, &(ev(&self.ctx.buf_base[x])? + &off), *w);
                    claim!(was.as_ref() == Some(val), "{x}[{off}..+{w}] was {was:?}, state says {val}");
                }
                _ => {
                    let bytes = match seen.iter().find(|(k, _)| *k == src) {
                        Some((_, b)) => b.as_ref(),
                        None => {
                            seen.push((src, self.value(at, src).and_then(|l| bytes_in(&l))));
                            seen.last().unwrap().1.as_ref()
                        }
                    };
                    let is = bytes.zip(ev(off)?.to_usize()).and_then(|(l, k)| {
                        if k + *w <= l.len() {
                            let mut acc = Int::zero();
                            for j in (0..*w).rev() {
                                acc = acc * 256u32 + Int::from(l[k + j]);
                            }
                            Some(acc)
                        } else {
                            None
                        }
                    });
                    claim!(is.as_ref() == Some(val), "a {w}-byte span of an array is {is:?}, state says {val}: {src:?}");
                }
            }
        }
        for ((x, m), (q, r)) in div_cache {
            let n = ev(x)?;
            claim!((ev(q)?, ev(r)?) == (n.div_floor(m), n.mod_floor(m)), "{n} by {m}");
        }
        for (v, m) in made {
            claim!(self.made(at, m) == at.unknowns[*v], "what an unknown was made of: {m:?}");
        }
        for (i, node) in tab.arr.iter().enumerate() {
            claim!(WordTab::node_ok(*nvars, i, node), "term {i} of the table: {node:?}");
        }
        for (x, ids) in vec {
            for (k, i) in ids.iter().enumerate() {
                let (is, said) = (self.now.vec[*x][k], den(i)?);
                claim!(is == Some(said), "lane {k} of vector register {x} is {is:x?}, and the state says {said:x}");
            }
        }
        for x in vec_intact {
            claim!(self.now.vec[*x] == self.start.vec[*x], "vector register {x} is not what it was");
        }
        for v in word32_vars.iter().filter(|v| **v < *nvars) {
            let n = at.unknowns[*v].as_ref().unwrap();
            claim!(!n.is_negative() && *n < pow2(32), "an unknown that is {n}, and no word");
        }
        for (v, i) in var_to_term {
            let (n, said) = (at.unknowns[*v].as_ref().unwrap(), den(i)?);
            claim!(*n == Int::from(said), "an unknown is {n}, and its term {said}");
        }
        for ((r, c), v) in known_load {
            let was = self.input(*r, *c, 8);
            claim!(was.is_some() && was == at.unknowns[*v], "eight bytes at {c} from the address in register {r} were {was:?}");
        }
        for (v, x) in known_div_rem {
            claim!((ev(x)? - at.unknowns[*v].as_ref().unwrap()).mod_floor(&pow2(32)).is_zero(), "what is left by 2^32: {x:?}");
        }
        for (f, uses) in &known_calls.by_fn {
            for (keys, known) in uses {
                let vs: Option<Vec<Val>> = keys.iter().map(|k| self.key(at, &words, k)).collect();
                let is = vs.and_then(|vs| use_of(self.ctx.defs, DEEP, f, vs));
                let ws = dens(&known.ids)?;
                let said = if known.bytes { list_of_bytes(ws.iter().flat_map(|w| w.to_le_bytes())) } else { list_of_words(&ws) };
                claim!(is.as_ref() == Some(&said), "`{f}` gives {is:?}, and the state says {said:?}");
            }
        }
        // Nothing else was written to: but for the frame and the runs given to write, memory is as it was.
        let outs = self.ctx.outs_list.iter().map(|(_, r, n)| (self.start.regs[*r], *n)).collect::<Vec<_>>();
        as_it_was(self.start, self.now, self.start.regs[4], &outs)?;
        Ok(())
    }

    /// What a piece that begins at `lo` says of these bytes of it: of each its value, or nothing.
    fn said(&self, at: &At, words: &[Option<u32>], x: &Says, lo: &Int, bytes: &[Int]) -> Result<Vec<Option<u8>>, String> {
        let nothing = || format!("a piece says what has no value: {x:?}");
        let part = |all: &[u8], start: &Int| bytes.iter().map(|b| (b - start).to_usize().and_then(|k| all.get(k).copied())).collect();
        Ok(match x {
            Says::Num(r) => {
                let n = row(at, r).ok_or_else(nothing)?;
                bytes.iter().map(|b| n.div_floor(&pow2(8 * (b - lo).to_u32()?)).mod_floor(&pow2(8)).to_u8()).collect()
            }
            Says::Words(ids) => {
                let ws = ids.iter().map(|i| words[*i]).collect::<Option<Vec<u32>>>().ok_or_else(nothing)?;
                part(&ws.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>(), lo)
            }
            Says::Value(v, start) => {
                let all = self.value(at, v).and_then(|l| bytes_in(&l)).ok_or_else(nothing)?;
                part(&all, &row(at, start).ok_or_else(nothing)?)
            }
            Says::Made(list, by, start) => {
                let start = row(at, start).ok_or_else(nothing)?;
                let out = self.elements(at, &list.env, &list.x, &list.body, (list.count, list.elem, false), &start, bytes)?.ok_or_else(nothing)?;
                if let Some((f, args)) = by {
                    // a definition gives them too: `[e for x in 0..n]`, `bytes_of([e for x in 0..n])`, or `le_bytes(size, [e for x in 0..n])`
                    let d = &self.ctx.defs[f];
                    let (each, size, words) = match d.body.definition_use() {
                        Some(("le_bytes", [size, each])) => (each, size.as_list().and_then(|n| n[1].as_atom()?.parse().ok()), false),
                        Some(("bytes_of", [each])) => (each, Some(4), true),
                        _ => (&d.body, Some(1), false),
                    };
                    let (Some([_, e, x, _, n]), Some(size)) = (each.as_list(), size) else { return Err(nothing()) };
                    let n = n.as_list().and_then(|n| n[1].as_atom()?.parse().ok()).ok_or_else(nothing)?;
                    let env: Vec<(String, SpecVal)> = d.params.iter().cloned().zip(args.iter().cloned()).collect();
                    let given = self.elements(at, &env, x.as_atom().unwrap(), e, (n, size, words), &start, bytes)?;
                    claim!(given.as_ref() == Some(&out), "`{f}` gives {given:?}, and the list is {out:?}");
                }
                out
            }
        })
    }

    /// These bytes of the list whose number (or word) `x` is what `e` gives, `n` of them, `size` bytes each, from `start` on. Only the elements that have one of
    /// them need a value; nothing where one has none.
    fn elements(
        &self, at: &At, env: &[(String, SpecVal)], x: &str, e: &SExpr, (n, size, words): (usize, usize, bool), start: &Int, bytes: &[Int],
    ) -> Result<Option<Vec<Option<u8>>>, String> {
        let Some(mut env) = env.iter().map(|(name, v)| Some((name.clone(), self.value(at, v)?))).collect::<Option<Vec<(String, Val)>>>() else { return Ok(None) };
        let mut last: Option<(usize, [u8; 8])> = None;
        let mut out = Vec::with_capacity(bytes.len());
        for b in bytes {
            let Some(k) = (b - start).to_usize().filter(|k| *k < n * size) else {
                out.push(None);
                continue;
            };
            if last.as_ref().is_none_or(|(j, _)| *j != k / size) {
                env.push((x.to_string(), number(k / size)));
                let v = meaning(self.ctx.defs, DEEP, &mut env, e);
                env.pop();
                let _ = words;
                let Some(Val::Int(v)) = v else { return Ok(None) };
                let Some(v) = v.to_u64().filter(|_| v < pow2(8 * size as u32)) else { return Ok(None) };
                last = Some((k / size, v.to_le_bytes()));
            }
            out.push(last.as_ref().map(|(_, v)| v[k % size]));
        }
        Ok(Some(out))
    }

    /// What has no mark is the same in another run with the same things given to the trace.
    fn same_as(&self, a: &At, other: &World<'_>, b: &At, st: &SymState) -> Result<(), String> {
        for (k, r) in self.ctx.reg_names.iter().enumerate() {
            let (a, b) = (self.now.regs[k], other.now.regs[k]);
            claim!(st.marks[*r] || a == b, "register {r} has no mark, and is {a:#x} or {b:#x}");
            claim!(!st.low_clean.contains(*r) || a as u8 == b as u8, "the low byte of {r} has no mark, and is {a:#x} or {b:#x}");
        }
        for (name, mark, a, b) in [("zf", st.flag_mark_zf, self.now.zf, other.now.zf), ("cf", st.flag_mark_cf, self.now.cf, other.now.cf)] {
            claim!(mark || a == b, "{name} has no mark, and is {a:?} or {b:?}");
        }
        let (mine, theirs) = (self.places(a, st), other.places(b, st));
        for (k, p) in st.mem.iter().enumerate().filter(|(_, p)| p.quiet) {
            claim!(mine[k] == theirs[k], "a piece that has no mark lies at {:?} or {:?}", mine[k], theirs[k]);
            for o in open(&mine, k) {
                let (x, y) = (self.byte(p.area, &o), other.byte(p.area, &o));
                claim!(x == y, "byte {o} of {:?} has no mark, and is {x:?} or {y:?}", p.area);
            }
        }
        Ok(())
    }
}

/// The frame is smaller than this, and no array is so near to the stack pointer (`test_claims.py`).
const FRAME: u64 = 1 << 20;

/// Memory holds what it held at the start, but in the frame below `sp` and in the arrays given to write. (A run that writes where it was
/// given nothing ends there: `fault`.)
fn as_it_was(start: &Moment, now: &Moment, sp: u64, outs: &[(u64, usize)]) -> Result<(), String> {
    for (a, b) in start.mem.iter() {
        let may = (sp - FRAME..sp).contains(a) || outs.iter().any(|(at, n)| (*at..*at + *n as u64).contains(a));
        claim!(may || now.mem.get(a) == Some(b), "memory at {a:#x} was written to");
    }
    Ok(())
}

// ---- The states of the verifier, and the runs that come to them

/// A state of the verifier, a run, and one of its moments.
type Link = (usize, usize, usize);

/// A state that the verifier has had: the one before it, the one with which it began the function, whether more than one can follow it,
/// and whether the function has called itself by then: what is so after that rests on the contract that is still to be shown.
struct Node {
    before: usize,
    first: usize,
    splits: bool,
    again: bool,
}

#[derive(Default)]
struct Test {
    /// For each function its runs, two by two.
    runs: HashMap<String, Rc<Vec<Vec<Moment>>>>,
    nodes: Vec<Node>,
    /// After a state: the moment of a run that a state has to follow for.
    awaited: Vec<Link>,
    good: HashSet<Link>,
    wrong: HashMap<Link, String>,
    /// The moments at which a run is at a place, and whether what the place says is so then. (The first: where the function began.)
    placed: HashMap<Link, Result<(), String>>,
    /// Of two runs that go together: after which state something differs that has no mark, and what.
    apart: Vec<(usize, String)>,
    compared: usize,
}

thread_local! {
    static TEST: RefCell<Option<Test>> = const { RefCell::new(None) };
}

/// The verifier takes the instruction at `pc` in this state, inside these loops.
pub fn held(ctx: &FnCtx<'_>, loops: &[LoopSeen], pc: u64, st: &mut SymState) {
    TEST.with_borrow_mut(|t| {
        if let Some(t) = t {
            t.held(ctx, loops, pc, st);
        }
    });
}

impl Test {
    fn held(&mut self, ctx: &FnCtx<'_>, loops: &[LoopSeen], pc: u64, st: &mut SymState) {
        let Some(runs) = self.runs.get(&ctx.fn_decl.name).cloned() else { return };
        let Trail { node: mut from, mut at, kept } = std::mem::take(&mut st.trail);
        if from == 0 {
            // The verifier begins with the function (or again, for its result): a state before the first, which all runs have to come out of.
            from = self.nodes.len().max(1);
            self.nodes.resize_with(from + 1, || Node { before: 0, first: from, splits: false, again: false });
            let entry = |run: &Vec<Moment>| run[0].regs.iter().map(|r| Some(Int::from(*r))).collect();
            at = runs.iter().enumerate().map(|(k, run)| At { run: k, next: 0, unknowns: entry(run) }).collect();
            self.awaited.extend(at.iter().map(|a| (from, a.run, 0)));
        }
        let first = self.nodes[from].first;
        if let Some(kept) = kept {
            at = at.into_iter().flat_map(|a| arrivals(ctx, &runs[a.run], a, pc, kept, loops)).collect();
        }
        let node = self.nodes.len();
        let text = &ctx.fn_decl.instrs[&pc].2;
        let effect = &ctx.table.find(&crate::table::parse_row(text).unwrap()).unwrap().0.effect;
        let splits = effect.iter().any(|e| match e {
            EffStmt::Set(_, EffExpr::Call(f, _)) => f == "select",
            EffStmt::Jump(_, cond) => cond.is_some(),
            EffStmt::Call(..) => true,
            _ => false,
        });
        let again = self.nodes[from].again || text.split(' ').any(|t| *t == ctx.fn_decl.name);
        self.nodes.push(Node { before: from, first, splits, again });
        let mut stay: Vec<At> = Vec::new();
        for mut a in at {
            let run = &runs[a.run];
            let Some(now) = run.get(a.next).filter(|m| m.pc == pc) else { continue };
            let world = World { ctx, start: &run[0], now };
            world.settle(&mut a, st);
            self.compared += 1;
            let so = world.holds(&a, st).map_err(|why| format!("before the instruction at {pc} (moment {} of run {}): {why}", a.next, a.run));
            if kept.is_some() {
                let place = self.placed.entry((first, a.run, a.next)).or_insert_with(|| so.clone());
                if so.is_ok() {
                    *place = Ok(());
                }
            }
            match so {
                Ok(()) => drop(self.good.insert((from, a.run, a.next))),
                Err(why) => {
                    if kept.is_none() {
                        self.wrong.entry((from, a.run, a.next)).or_insert(why);
                    }
                    continue;
                }
            }
            a.next += 1;
            if a.next < run.len() {
                self.awaited.push((node, a.run, a.next));
            }
            stay.push(a);
        }
        if !ctx.result_pass && ctx.fn_decl.trace_exprs.is_empty() {
            for a in stay.iter().filter(|a| a.run % 2 == 0) {
                let Some(b) = stay.iter().find(|b| b.run == a.run + 1 && b.next == a.next) else { continue };
                let world = |a: &At| World { ctx, start: &runs[a.run][0], now: &runs[a.run][a.next - 1] };
                let moment = a.next - 1;
                let Err(why) = world(a).same_as(a, &world(b), b, st) else { continue };
                let why = format!("before the instruction at {pc} (moment {moment} of runs {} and {}): {why}", a.run, b.run);
                if kept.is_none() {
                    self.apart.push((from, why));
                    continue;
                }
                for run in [a.run, b.run] {
                    self.good.remove(&(from, run, moment));
                    self.placed.insert((first, run, moment), Err(why.clone()));
                }
            }
            stay.retain(|a| kept.is_none() || self.placed[&(first, a.run, a.next - 1)].is_ok());
        }
        st.trail = Trail { node, at: stay, kept: None };
    }

    /// The first thing that is not as the states say. `all`: the verifier has gone every way to its end. Where it stopped, the other ways
    /// of a branch were still to come, and so were the check at a place that all who come there agree with it, and the function's own contract.
    fn fault(&self, all: bool) -> Option<String> {
        let mut open = HashSet::new();
        let mut node = self.nodes.len().saturating_sub(1);
        while !all && node != 0 {
            open.insert(node);
            node = self.nodes[node].before;
        }
        for link in self.awaited.iter().filter(|link| !self.good.contains(link) && (all || !self.nodes[link.0].again)) {
            let place = self.placed.get(&(self.nodes[link.0].first, link.1, link.2));
            if matches!(place, Some(Ok(()))) || open.contains(&link.0) && self.nodes[link.0].splits {
                continue;
            }
            match (self.wrong.get(link), place) {
                (Some(why), _) => return Some(why.clone()),
                (None, Some(Err(why))) if all => return Some(why.clone()),
                (None, _) if all => return Some(format!("after state {}, no state is there for moment {} of run {}", link.0, link.2, link.1)),
                _ => {}
            }
        }
        self.apart.iter().find(|(from, _)| all || !self.nodes[*from].again).map(|(_, why)| why.clone())
    }
}

/// A run comes to a place: the moments when it is there, until it leaves the loops around. At a join it is there once.
fn arrivals(ctx: &FnCtx<'_>, run: &[Moment], from: At, pc: u64, kept: usize, loops: &[LoopSeen]) -> Vec<At> {
    let join = ctx.proof.places[&pc].is_join;
    if !join && run.get(from.next).is_none_or(|m| m.pc != pc) {
        return Vec::new();
    }
    let known = At {
        unknowns: from.unknowns.into_iter().take(kept).collect(),
        ..from
    };
    let inside = run.iter().enumerate().skip(from.next).take_while(|(_, m)| m.pc == pc || !loops.iter().any(|l| l.pc == m.pc));
    inside.filter(|(_, m)| m.pc == pc).take(if join { 1 } else { usize::MAX }).map(|(next, _)| At { next, ..known.clone() }).collect()
}

// ---- What a contract says of the end of a run: `Contract.post` in `Contract.lean`

/// How the runs of a function ended: the machine then, and all that each has shown of itself (the instructions it took, the places it
/// read and wrote). Or that one of them could not go on.
#[derive(Default)]
struct Ends {
    runs: Vec<(Moment, String)>,
    fault: Option<String>,
}

/// A run of `f` that began in `s` has come back to its caller in `e`. (`names`: the registers, in their order.)
fn kept(defs: &HashMap<String, DefDecl>, names: &[&str], f: &FnDecl, s: &Moment, e: &Moment) -> Result<Val, String> {
    let arm = f.machine == "arm64";
    let of = |m: &Moment, r: &str| m.regs[names.iter().position(|n| *n == r).unwrap()];
    let given: HashMap<&str, u64> = f.args.iter().zip(callee_arg_regs(arm, f)).map(|(a, r)| (a.name.as_str(), of(s, &r))).collect();
    let (mut env, mut numbers, mut outs) = (Vec::new(), Vec::new(), HashMap::new());
    for a in &f.args {
        let list = |n: usize| list_of_bytes(bytes_at(&s.mem, &Int::from(given[a.name.as_str()]), n).unwrap());
        if let ArgKind::Out(n) | ArgKind::Inout(n) = &a.kind { outs.insert(a.name.as_str(), *n); }
        let value = match &a.kind {
            ArgKind::Number => number(given[a.name.as_str()]),
            ArgKind::Bytes(n) => list(given[n.as_str()] as usize),
            ArgKind::BytesConst(n) | ArgKind::Fixed(n) | ArgKind::Inout(n) => list(*n),
            ArgKind::Out(_) => continue,
        };
        if matches!(a.kind, ArgKind::Number) { numbers.push((a.name.clone(), value.clone())); }
        env.push((a.name.clone(), value));
    }
    let (sp, slot) = if arm { ("sp", 0) } else { ("rsp", 8) };
    claim!(of(e, sp) == of(s, sp) + slot, "the stack pointer is not back");
    for r in callee_keeps_set(arm, f) {
        claim!(of(e, &r) == of(s, &r), "{r} is not what it was");
    }
    for r in callee_keeps_vec_set(arm, f) {
        let most = if arm { 4 } else { 16 };
        claim!(e.vec[r][..most] == s.vec[r][..most], "vector register {r} is not what it was");
    }
    let result = of(e, &callee_ret_reg(arm, f));
    if let Some(x) = &f.returns {
        let said = meaning(defs, DEEP, &mut env.clone(), x);
        claim!(said == Some(number(result)), "it gives {result}, and the contract says {said:?}");
    }
    claim!(f.ret_range.lo <= result && f.ret_range.hi.is_none_or(|hi| result < hi), "it gives {result}, which is not in the range");
    let mut after = env.clone();
    after.extend(f.result.iter().map(|x| (x.clone(), number(result))));
    let int = |e: &SExpr| match meaning(defs, DEEP, &mut after.clone(), e) { Some(Val::Int(n)) => n.to_usize(), _ => None };
    for (x, lo, hi, value) in &f.ensures {
        let (a, b) = (int(lo).ok_or("no number")?, int(hi).ok_or("no number")?);
        let said = meaning(defs, DEEP, &mut after.clone(), value).and_then(|v| bytes_in(&v)).ok_or("`ensures` with no value")?;
        let is = bytes_at(&e.mem, &Int::from(given[x.as_str()] + a as u64), said.len());
        claim!(a + said.len() == b && b <= outs[x.as_str()] && is.as_ref() == Some(&said), "{x}[{a}..{b}] is {is:?}, and the contract says {said:?}");
    }
    for (x, part, value) in &f.ensuresw {
        let (a, n) = part.unwrap_or((0, outs[x.as_str()]));
        let said = meaning(defs, DEEP, &mut env.clone(), value).and_then(|v| bytes_in(&v)).ok_or("`ensures` with no value")?;
        let is = bytes_at(&e.mem, &Int::from(given[x.as_str()] + a as u64), n);
        claim!(said.len() == n && is.as_ref() == Some(&said), "{x} from {a} is {is:?}, and the contract says {said:?}");
    }
    for (x, o, n, most) in f.out_bounds.iter().filter(|(x, o, n, _)| o + n <= outs[x.as_str()]) {
        let is = load(&e.mem, &Int::from(given[x.as_str()] + *o as u64), *n).unwrap();
        claim!(is < *most, "{x} holds {is} at {o}, not below {most}");
    }
    if f.returns.is_some() || f.result.is_some() {
        numbers.push(("result".to_string(), number(result)));
        numbers.extend(f.result.iter().map(|x| (x.clone(), number(result))));
    }
    for fact in &f.post_facts {
        claim!(asserted(defs, &numbers, fact), "it gives {result}, and {fact:?} is not so");
    }
    as_it_was(s, e, of(s, sp), &outs.iter().map(|(x, n)| (given[x], *n)).collect::<Vec<_>>())?;
    Ok(number(result))
}

/// `Asserts` in `Contract.lean`.
fn asserted(defs: &HashMap<String, DefDecl>, env: &[(String, Val)], fact: &SExpr) -> bool {
    let Some([_, op, a, b]) = fact.as_list() else { return false };
    let value = |e: &SExpr| meaning(defs, DEEP, &mut env.to_vec(), e);
    match op.as_atom() {
        Some("&&") => asserted(defs, env, a) && asserted(defs, env, b),
        Some("||") => asserted(defs, env, a) || asserted(defs, env, b),
        Some("==") => value(a) == value(b),
        Some(op) => match (value(a), value(b)) {
            (Some(a @ Val::Int(_)), Some(b @ Val::Int(_))) => operation(op, a, b) == Some(Val::Bool(true)),
            _ => false,
        },
        None => false,
    }
}

/// Of the functions that are accepted: what is not so of the ends of their runs.
fn ended(stmt: &crate::parser::Statement, names: &[&str], runs: &HashMap<String, Rc<Vec<Vec<Moment>>>>, ends: &HashMap<String, Ends>) -> Option<String> {
    for f in &stmt.fns {
        let none = (Rc::default(), Ends::default());
        let (begun, e) = (runs.get(&f.name).unwrap_or(&none.0), ends.get(&f.name).unwrap_or(&none.1));
        if let Some(why) = &e.fault {
            return Some(format!("{} cannot go on: {why}", f.name));
        }
        assert_eq!(begun.len(), e.runs.len(), "a run of {} without an end", f.name);
        let mut results = Vec::new();
        for (k, (begun, (end, _))) in begun.iter().zip(&e.runs).enumerate() {
            match kept(&stmt.defs, names, f, &begun[0], end) {
                Ok(v) => results.push(v),
                Err(why) => return Some(format!("at the end of run {k} of {}: {why}", f.name)),
            }
        }
        for k in (0..results.len()).step_by(2).filter(|_| f.trace_exprs.is_empty()) {
            let same = !(f.result.is_some() && f.result_dep.is_none()) || results[k] == results[k + 1];
            if e.runs[k].1 != e.runs[k + 1].1 || !same {
                return Some(format!("runs {k} and {} of {} {}", k + 1, f.name, if same { "do not show the same" } else { "do not give the same" }));
            }
        }
    }
    None
}

// ---- What `test_claims.py` writes down

fn read_runs(text: &str) -> (HashMap<String, Rc<Vec<Vec<Moment>>>>, HashMap<String, Ends>) {
    let mut out: HashMap<String, Vec<Vec<Moment>>> = HashMap::new();
    let mut ends: HashMap<String, Ends> = HashMap::new();
    let mut name = "";
    let flag = |s: &str| match s { "0" => Some(false), "1" => Some(true), _ => None };
    let hex = |s: &str| u64::from_str_radix(s, 16).unwrap();
    for line in text.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        if let ["run", f] = words[..] {
            name = f;
            out.entry(f.to_string()).or_default().push(Vec::new());
            continue;
        }
        if let ["fault", f, ref why @ ..] = words[..] {
            ends.entry(f.to_string()).or_default().fault = Some(why.join(" "));
            continue;
        }
        let run = out.get_mut(name).unwrap().last_mut().unwrap();
        if let ["end", shown] = words[..] {
            ends.entry(name.to_string()).or_default().runs.push((run.pop().unwrap(), shown.to_string()));
            continue;
        }
        if let ["at", pc, zf, cf] = words[..] {
            let (regs, vec, mem) = run.last().map_or_else(Default::default, |m: &Moment| (m.regs.clone(), m.vec.clone(), m.mem.clone()));
            run.push(Moment { pc: pc.parse().unwrap(), zf: flag(zf), cf: flag(cf), regs, vec, mem });
            continue;
        }
        let now = run.last_mut().unwrap();
        match words[..] {
            ["r", k, v] => {
                let k: usize = k.parse().unwrap();
                now.regs.resize(now.regs.len().max(k + 1), 0);
                now.regs[k] = hex(v);
            }
            ["x", k, ref lanes @ ..] => {
                let (k, vec) = (k.parse::<usize>().unwrap(), Rc::make_mut(&mut now.vec));
                vec.resize(vec.len().max(k + 1), [None; 16]);
                for (lane, w) in vec[k].iter_mut().zip(lanes) {
                    *lane = u32::from_str_radix(w, 16).ok();
                }
            }
            ["m", at, bytes] => {
                let mem = Rc::make_mut(&mut now.mem);
                for (k, b) in bytes.as_bytes().chunks(2).enumerate() {
                    mem.insert(hex(at) + k as u64, hex(std::str::from_utf8(b).unwrap()) as u8);
                }
            }
            _ => panic!("cannot read {line}"),
        }
    }
    (out.into_iter().map(|(f, runs)| (f, Rc::new(runs))).collect(), ends)
}

/// With `ODE_CLAIMS=FOLDER`: for each N there `N.statement`, `N.proof` and `N.runs`. For each a line: what the verifier says, and the
/// first thing that its states claim and that is not so.
#[test]
fn what_the_states_claim_is_so_of_the_runs() {
    let Some(folder) = std::env::var_os("ODE_CLAIMS").map(std::path::PathBuf::from) else { return };
    // the cases are 0 to count - 1; a case that cannot be read stops the test (it once ended a thread, and the case had no answer)
    let count = (0..).take_while(|n| folder.join(format!("{n}.statement")).exists()).count();
    let one = |n: usize| -> Option<String> {
        if n >= count {
            return None;
        }
        let read = |what: &str| std::fs::read_to_string(folder.join(format!("{n}.{what}"))).unwrap_or_else(|e| panic!("case {n}: {what}: {e}"));
        let (stmt, proofs) = (crate::parser::parse_statement_str(&read("statement")), crate::parser::parse_proof_str(&read("proof")));
        let (stmt, proofs) = match (stmt, proofs) {
            (Ok(s), Ok(p)) => (s, p),
            (Err(why), _) | (_, Err(why)) => return Some(format!("so {n} 0 not read: {}", why.replace('\n', " "))),
        };
        let table = crate::table::Table::of_machine(stmt.fns.iter().any(|f| f.machine == "arm64")).unwrap();
        let (runs, ends) = read_runs(&read("runs"));
        USE_MEMO.with(|m| m.borrow_mut().clear());
        TEST.set(Some(Test { runs, ..Test::default() }));
        let said = crate::verify::verify_statement(&table, &stmt, &proofs);
        let test = TEST.take().unwrap();
        let verdict = match &said { Ok(_) => "shown".to_string(), Err(e) => format!("not shown: {e}") };
        let line = match test.fault(said.is_ok()).or_else(|| said.as_ref().ok().and_then(|_| ended(&stmt, table.registers, &test.runs, &ends))) {
            Some(why) => format!("FALSE {n} {why} ({verdict})"),
            None => format!("so {n} {} {verdict}", test.compared),
        };
        Some(line.replace('\n', " "))
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        while let Some(line) = one(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            println!("{line}");
        }
    };
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(32));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(scope, work).unwrap();
        }
    });
}
