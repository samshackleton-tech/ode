//! Does a restated contract promise all that a contract of Accord 1 promises, and ask for no more?
//!
//! An expression of the restated contract is called `s` here, and one of Accord 1 `e`; `Known` has what the names in `s` stand for. Two numbers
//! are compared form by form (`offset`). A test is taken apart into the cases in which it has a value, each with the facts that are so in it
//! (`cases`), and from those it is found whether `e` is true (`shows`). Where a form is not known, the answer is no. Of the same comparison in
//! `proof-core/Accord1Same.lean` it is proved that a yes is right.

use crate::accord1::{leaf, Chosen, Definition, Expr, Is::*, Kind};
use crate::accord_read::{s_bin, s_call, s_name, s_num, s_times};
use crate::arith::Int;
use crate::expr::is_native;
use crate::lists::parts;
use crate::parser::{ArgKind, DefDecl, Extent, FnDecl, Mode, SExpr};
use num_traits::ToPrimitive;
use std::collections::HashMap;

/// How many steps a comparison goes down. (As in `Accord1Same.lean`: what is refused there for its depth is refused here.)
const DEPTH: usize = 64;

/// How many cases a test may have.
const CASES: u128 = 64;

// --- Expressions of Accord ---

fn op(o: &'static str, a: &Expr, b: &Expr) -> Expr {
    Expr(Op(o), vec![a.clone(), b.clone()])
}

fn not(e: &Expr) -> Expr {
    Expr(Op("not"), vec![e.clone()])
}

fn len(a: &Expr) -> Expr {
    Expr(Len, vec![a.clone()])
}

/// The length of an array, as `settled` writes it.
fn length(a: &Expr) -> Expr {
    len(&if let Param(k) = a.0 { leaf(Old(k)) } else { a.clone() })
}

fn element(a: &Expr, v: usize) -> Expr {
    Expr(Index, vec![a.clone(), leaf(Var(v))])
}

fn number(n: usize) -> Expr {
    leaf(Num(Int::from(n)))
}

/// `word v in lo ..< hi has body`
fn through(word: &'static str, lo: &Expr, hi: &Expr, body: Expr) -> Expr {
    Expr(Through(word), vec![op("..<", lo, hi), body])
}

impl Expr {
    fn view(&self) -> (&crate::accord1::Is, &[Expr]) {
        (&self.0, &self.1)
    }

    /// The number that an expression of numbers alone is.
    fn constant(&self) -> Option<Int> {
        match self.view() {
            (Num(n), _) => Some(n.clone()),
            (Op(o), [a, b]) => {
                let (a, b) = (a.constant()?, b.constant()?);
                match *o {
                    "+" => Some(a + b),
                    "*" => Some(a * b),
                    "-" if b <= a => Some(a - b),
                    "div" if b > Int::from(0) => Some(a / b),
                    "mod" if b > Int::from(0) => Some(a % b),
                    "**" if b <= Int::from(256) => Some(a.pow(b.to_u32()?)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The same where it may be below 0.
    fn whole(&self) -> Option<Int> {
        match self.view() {
            (Op("-"), [a]) => Some(-a.whole()?),
            _ => self.constant(),
        }
    }

    /// A word of 32 bits that is turned, `x * 2**n mod 2**32 + x div 2**k` where n + k = 32: what `x` is, and 2**k.
    fn turned(&self) -> Option<(&Expr, Int)> {
        let (Op("+"), [Expr(Op("mod"), up), Expr(Op("div"), down)]) = self.view() else { return None };
        let ([Expr(Op("*"), from), all], [y, low]) = (&up[..], &down[..]) else { return None };
        let [x, high] = &from[..] else { return None };
        let (high, all, low) = (high.constant()?, all.constant()?, low.constant()?);
        (x == y && high * &low == power(32) && all == power(32)).then_some((x, low))
    }

    /// A definition's expression with these in the places of its parameters. Only forms that definitions of the words of a cipher need.
    fn put(&self, args: &[Expr]) -> Option<Expr> {
        match &self.0 {
            Param(k) => args.get(*k).cloned(),
            Num(_) | Truth(_) | Op(_) | If | Len | Index => Some(Expr(self.0.clone(), self.1.iter().map(|e| e.put(args)).collect::<Option<_>>()?)),
            _ => None,
        }
    }

    /// A parameter that is what it was: `p1` and `old p1` are one value, and it is written `old p1` here. An array that may be another (`changed`) is
    /// as long as it was.
    fn settled(&self, changed: &[usize]) -> Expr {
        match self.view() {
            (Param(k), _) if !changed.contains(k) => leaf(Old(*k)),
            (Len, [a @ Expr(Param(_), _)]) => length(a),
            _ => Expr(self.0.clone(), self.1.iter().map(|e| e.settled(changed)).collect()),
        }
    }

    /// Does it speak of no variable but the first `n`?
    fn fixed(&self, n: usize) -> bool {
        match self.view() {
            (Var(k), _) => *k < n,
            (Through(_), _) => false,
            (_, parts) => parts.iter().all(|e| e.fixed(n)),
        }
    }

    /// The same of the places in the array `a`, where it was of its elements: `a[v0]` for `v0`.
    fn at(&self, v: usize, a: &Expr) -> Expr {
        match self.0 {
            Var(k) if k == v => element(a, v),
            _ => Expr(self.0.clone(), self.1.iter().map(|e| e.at(v, a)).collect()),
        }
    }

    /// What is true where this has the value `yes`.
    fn known(&self, yes: bool) -> Vec<Expr> {
        match self.view() {
            (Op("not"), [a]) => a.known(!yes),
            (Op("and"), [a, b]) if yes => [a.known(true), b.known(true)].concat(),
            (Op("or"), [a, b]) if !yes => [a.known(false), b.known(false)].concat(),
            _ if yes => vec![self.clone()],
            (Op("<"), [a, b]) => vec![op("<=", b, a)],
            (Op("<="), [a, b]) => vec![op("<", b, a)],
            (Op("="), [a, b]) => vec![op("!=", a, b)],
            (Op("!="), [a, b]) => vec![op("=", a, b)],
            _ => vec![not(self)],
        }
    }

    /// The cases in which this has the value `yes`, and what is true in each of them.
    fn cases(&self, yes: bool) -> Vec<Vec<Expr>> {
        match self.view() {
            (Op("not"), [a]) => a.cases(!yes),
            (Op(o @ ("and" | "or")), [a, b]) => {
                let (a, b) = (a.cases(yes), b.cases(yes));
                if (*o == "and") == yes { joined(a, &b) } else { [a, b].concat() }
            }
            (If, [c, a, b]) => [(true, a), (false, b)].into_iter().flat_map(|(v, e)| joined(c.cases(v), &e.cases(yes))).collect(),
            _ => vec![self.known(yes)],
        }
    }

    /// May it be taken apart?
    fn few(&self) -> bool {
        fn ways(e: &Expr) -> u128 {
            match e.view() {
                (Op("not"), [a]) => ways(a),
                (Op("and" | "or"), [a, b]) => ways(a).saturating_mul(ways(b)).max(ways(a).saturating_add(ways(b))),
                (If, [c, a, b]) => ways(c).saturating_mul(ways(a).saturating_add(ways(b))),
                _ => 1,
            }
        }
        ways(self) <= CASES
    }

    /// Does this calculate with parameter `i` whatever the numbers are? Then it has a value only where that has one.
    fn calculates(&self, i: usize) -> bool {
        match self.view() {
            (Op("+" | "-" | "*" | "div" | "mod" | "xor" | "bitand" | "bitor"), two @ [_, _]) => two.iter().any(|e| e.0 == Param(i) || e.calculates(i)),
            _ => false,
        }
    }

    /// A comparison of two numbers that are written out, and true.
    fn is_met(&self) -> bool {
        let (Op(o), [a, b]) = self.view() else { return false };
        let (Some(a), Some(b)) = (a.constant(), b.constant()) else { return false };
        *o == "<" && a < b || *o == "<=" && a <= b
    }

    /// What this says that the result is.
    fn result(&self) -> Option<Expr> {
        match self.view() {
            (Op("="), [x, y]) if x.0 == Returned => Some(y.clone()),
            (Op("="), [x, y]) if y.0 == Returned => Some(x.clone()),
            (If, [c, a, b]) => Some(Expr(If, vec![c.clone(), a.result()?, b.result()?])),
            _ => None,
        }
    }
}

// --- Expressions of the restated contract ---

fn power(k: usize) -> Int {
    Int::from(1) << k
}

fn is(s: &SExpr, word: &str) -> bool {
    s.as_atom() == Some(word)
}

/// The number that is written out.
fn num(s: &SExpr) -> Option<Int> {
    match parts(s) {
        ("num", [n]) => n.as_atom()?.parse().ok(),
        _ => None,
    }
}

fn is_num(s: &SExpr, n: usize) -> bool {
    num(s) == Some(Int::from(n))
}

// --- Sums ---

/// A number as a sum: its parts, each with how many times it counts, and a number.
struct Sum<T> {
    parts: Vec<(Int, T)>,
    more: Int,
}

impl<T> Sum<T> {
    fn one(part: T) -> Self {
        Sum { parts: vec![(Int::from(1), part)], more: Int::from(0) }
    }

    fn known(more: Int) -> Self {
        Sum { parts: Vec::new(), more }
    }

    fn times(mut self, n: &Int) -> Self {
        self.parts.iter_mut().for_each(|(k, _)| *k *= n);
        self.more *= n;
        self
    }

    fn plus(mut self, other: Self) -> Self {
        self.parts.extend(other.parts);
        self.more += other.more;
        self
    }

    fn less(self, other: Self) -> Self {
        self.plus(other.times(&Int::from(-1)))
    }
}

/// A part of a number there: an expression, or what a name stands for here, or how long this array is.
enum Part<'a> {
    There(&'a SExpr),
    Here(&'a Expr),
    Length(&'a Expr),
}

/// The comparison that a test is, by `<`/// The comparison that a test is, by `<`, `<=`, `=` or `!=`, and the two that are compared; or where the test is false, the one that is true then.
fn comparison(s: &SExpr, holds: bool) -> Option<(&'static str, &SExpr, &SExpr)> {
    let ("bin", [o, a, b]) = parts(s) else { return None };
    Some(match (o.as_atom()?, holds) {
        ("<", true) | (">=", false) => ("<", a, b),
        ("<=", true) | (">", false) => ("<=", a, b),
        (">", true) | ("<=", false) => ("<", b, a),
        (">=", true) | ("<", false) => ("<=", b, a),
        ("==", true) | ("!=", false) => ("=", a, b),
        ("!=", true) | ("==", false) => ("!=", a, b),
        _ => return None,
    })
}

/// What a comparison of two numbers comes to.
fn compared(o: &str, a: &Int, b: &Int) -> Option<bool> {
    Some(match o {
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        ">=" => a >= b,
        "==" => a == b,
        "!=" => a != b,
        _ => return None,
    })
}

// --- The cases of a test ---

/// A test, and the value that it has.
type Fact = (SExpr, bool);

/// May it be taken apart? This counts more cases than there are, or as many.
fn few(s: &SExpr) -> bool {
    fn ways(s: &SExpr) -> u128 {
        match parts(s) {
            ("ifx", [c, a, b]) => ways(c).saturating_mul(ways(a).saturating_add(ways(b))),
            ("bin", [o, a, b]) if is(o, "||") => ways(a).saturating_add(ways(b)),
            ("bin", [_, a, b]) => ways(a).saturating_mul(ways(b)),
            _ => 1,
        }
    }
    ways(s) <= CASES
}

/// Each case of the one with each of the other.
fn joined<T: Clone>(one: Vec<Vec<T>>, other: &[Vec<T>]) -> Vec<Vec<T>> {
    one.iter().flat_map(|a| other.iter().map(move |b| [&a[..], b].concat())).collect()
}

/// The cases in which `s` has the value `t`, and what is so in each of them.
fn cases(s: &SExpr, t: bool) -> Vec<Vec<Fact>> {
    match parts(s) {
        ("ifx", [c, a, b]) => [(true, a), (false, b)].into_iter().flat_map(|(v, x)| joined(cases(c, v), &cases(x, t))).collect(),
        ("bin", [o, a, b]) if t && is(o, "||") => [cases(a, true), cases(b, true)].concat(),
        ("bin", [o, a, b]) if t && is(o, "&&") => joined(cases(a, true), &cases(b, true)),
        ("bin", [o, a, b]) => {
            let ends = ends(a);
            if ends.iter().any(|(_, end)| num(end).is_none()) {
                return vec![vec![(s.clone(), t)]];
            }
            // Each end is a number, and of two numbers it is known whether that can be.
            let of_end = |(mut facts, end): (Vec<Fact>, SExpr)| {
                let sides = num(&end).zip(num(b));
                if sides.is_some_and(|(x, y)| compared(o.as_atom().unwrap_or(""), &x, &y) == Some(!t)) {
                    return None;
                }
                facts.extend([(s.clone(), t), (SExpr::List(vec![SExpr::Atom("bin".into()), o.clone(), end, b.clone()]), t)]);
                Some(facts)
            };
            ends.into_iter().filter_map(of_end).collect()
        }
        _ => vec![vec![(s.clone(), t)]],
    }
}

/// What `s` comes to, and what is so where it comes to that.
fn ends(s: &SExpr) -> Vec<(Vec<Fact>, SExpr)> {
    let ("ifx", [c, a, b]) = parts(s) else { return vec![(Vec::new(), s.clone())] };
    let side = |(v, x)| cases(c, v).into_iter().flat_map(move |facts| ends(x).into_iter().map(move |(more, end)| ([&facts[..], &more].concat(), end)));
    [(true, a), (false, b)].into_iter().flat_map(side).collect()
}

// --- What is known ---

/// What a name of the restated contract stands for.
#[derive(Clone, Debug, PartialEq)]
enum Means {
    Array(Expr, usize),         // this array, as its bytes: so many for each element
    Words(Expr, usize, usize),  // this array, as its `n` elements (each `0 <= x < 256^w`)
    Value(Expr, Int),           // this number and so many more
    Low(Expr, usize),           // a number whose lowest bytes, so many, are this one
    Signed(Expr, usize),        // and one whose lowest bytes, read with a sign, are this one
    Flag(Expr),                 // a number whose lowest byte is 1 where this is true, and 0 where it is false
    Bit(Expr),                  // 1 where this is true, and 0 where it is false
    Other,                      // nothing that is known here
}
use Means::*;

impl Means {
    /// This number, as it is.
    fn number(e: Expr) -> Means {
        Value(e, Int::from(0))
    }

    /// Does it speak of no variable but the first `n`?
    fn fixed(&self, n: usize) -> bool {
        match self {
            Array(e, _) | Words(e, _, _) | Value(e, _) | Low(e, _) | Signed(e, _) | Flag(e) | Bit(e) => e.fixed(n),
            Other => true,
        }
    }
}

fn unsigned_kind(w: usize) -> Option<&'static Kind> {
    static U1: Kind = Kind::Unsigned(1);
    static U2: Kind = Kind::Unsigned(2);
    static U4: Kind = Kind::Unsigned(4);
    static U8: Kind = Kind::Unsigned(8);
    match w { 1 => Some(&U1), 2 => Some(&U2), 4 => Some(&U4), 8 => Some(&U8), _ => None }
}

/// What kind of value an expression surely has.
#[derive(Clone, Copy, PartialEq)]
enum Sure {
    Number,
    Truth,
}

/// What is known where two expressions are compared.
#[derive(Clone)]
struct Known<'a> {
    definitions: &'a [Definition],
    restated: &'a HashMap<String, DefDecl>, // those of the restated contract
    takes: &'a [Kind],
    returns: Option<&'a Kind>,
    here: &'a [Expr], // what `where` gives
    here_arr: Vec<(usize, usize, usize)>, // `(k, n, w)` where `here[k]` is an `[n]u{8w}` list
    names: HashMap<String, Means>,
    given: Vec<Expr>, // what is true
    vars: usize,      // how many variables there are
    old: bool,        // is there an `old`? (Inside of a definition there is none.)
    self_def: Option<(usize, String, usize, usize, HashMap<String, Means>)>,
}

/// A definition that goes through numbers one by one, where it has come to one of them.
struct Walk<'a> {
    one: Known<'a>,     // what is known here
    again: SExpr,       // the same definition of the number that comes next
    last: &'a SExpr,    // what it is where none is left,
    rest: &'a SExpr,    // and where one is
}

impl<'a> Known<'a> {
    /// The same where these are true too.
    fn and(&self, more: Vec<Expr>) -> Self {
        let mut known = self.clone();
        known.given.extend(more.into_iter().filter(|e| e.fixed(self.vars)));
        known
    }

    /// The same for an expression that `where` gives: it knows no variable.
    fn closed(&self) -> Self {
        let mut known = Known { vars: 0, ..self.clone() };
        known.given.retain(|e| e.fixed(0));
        for means in known.names.values_mut() {
            if !means.fixed(0) {
                *means = Other;
            }
        }
        known
    }

    /// The same where the name `x` stands for this, whatever it stood for.
    fn with(&self, x: &SExpr, means: Means) -> Self {
        let mut known = self.clone();
        known.names.insert(x.as_atom().unwrap_or("").to_string(), means);
        known
    }

    /// What `s` stands for, if it is a name.
    fn means(&self, s: &SExpr) -> Option<&Means> {
        match parts(s) {
            ("name", [x]) => self.names.get(x.as_atom()?),
            _ => None,
        }
    }

    /// What is `s` 1 for where that is true, and 0 where it is false? It is the lowest byte of what stands for a flag, or a number that does.
    fn flag(&self, s: &SExpr) -> Option<&Expr> {
        match (parts(s), self.means(s)) {
            (_, Some(Bit(e))) => Some(e),
            (("bin", [o, x, m]), _) if is(o, "%") && is_num(m, 256) => match self.means(x) {
                Some(Flag(e)) => Some(e),
                _ => None,
            },
            _ => None,
        }
    }

    /// Is `s` 1 where `e` is true, and 0 where it is false?
    fn is_bit(&self, depth: usize, e: &Expr, s: &SExpr) -> bool {
        let as_it_is = |(facts, end): &(Vec<Fact>, SExpr)| is_num(end, 1) && self.shows(depth, facts, true, e) || is_num(end, 0) && self.shows(depth, facts, false, e);
        self.flag(s) == Some(e) || few(s) && ends(s).iter().all(as_it_is)
    }

    /// If this is an array of numbers: how many, where its kind says that, and of what kind each.
    fn array(&self, e: &Expr) -> Option<(Option<usize>, &'a Kind)> {
        match e.0 {
            Param(k) | Old(k) => match self.takes.get(k)? {
                Kind::List(n, of) if (self.old || e.0 == Param(k)) && matches!(**of, Kind::Unsigned(_) | Kind::Signed(_)) => Some((*n, of)),
                _ => None,
            },
            Here(k) => self.here_arr.iter().find(|&&(j, _, _)| j == k).and_then(|&(_, n, w)| Some((Some(n), unsigned_kind(w)?))),
            _ => None,
        }
    }

    // --- Expressions that have a value, whatever is passed ---

    /// The bytes of a number without a sign, where this is one that is passed, returned, or in an array.
    fn bytes_of(&self, e: &Expr) -> Option<usize> {
        let kind = match e.view() {
            (Param(k) | Old(k), _) => self.takes.get(*k)?,
            (Returned, _) => self.returns?,
            (Index, [Expr(Param(k) | Old(k), _), _]) => match self.takes.get(*k)? {
                Kind::List(_, of) => of,
                _ => return None,
            },
            (Index, [Expr(Here(k), _), _]) => return self.here_arr.iter().find(|&&(j, _, _)| j == *k).map(|&(_, _, w)| w),
            _ => return None,
        };
        if let Kind::Unsigned(w) = kind { Some(*w) } else { None }
    }

    /// Is this, where it has a value, not below 0?
    fn natural(&self, e: &Expr) -> bool {
        match e.view() {
            (Num(_) | Len | Op("mod"), _) => true,
            (Op("+" | "*" | "div"), [a, b]) | (If, [_, a, b]) => self.natural(a) && self.natural(b),
            (Var(_), _) => self.given.iter().any(|g| matches!(g.view(), (Op("<="), [Expr(Num(_), _), x]) if x == e)),
            _ => self.bytes_of(e).is_some(),
        }
    }

    /// Is `i` a place in the array `a`, by what is given?
    fn is_place(&self, a: &Expr, i: &Expr) -> bool {
        let Some((n, _)) = self.array(a) else { return false };
        let below = |n: usize| {
            let end = |m: &Expr, past: usize| m.constant().is_some_and(|m| m < Int::from(n + past));
            let says = |g: &Expr| match g.view() {
                (Op("<"), [x, m]) => x == i && end(m, 1),
                (Op("<="), [x, m]) => x == i && end(m, 0),
                _ => false,
            };
            end(i, 0) || self.given.iter().any(says)
        };
        self.natural(i) && (self.given.contains(&op("<", i, &len(a))) || n.is_some_and(below))
    }

    /// Has this a value, where all that is given is true, and is it a number, or true or false?
    fn sure(&self, depth: usize, e: &Expr) -> Option<Sure> {
        let depth = depth.checked_sub(1)?;
        let kind = |k: Option<&Kind>| match k {
            Some(Kind::Unsigned(_) | Kind::Signed(_)) => Some(Sure::Number),
            Some(Kind::Bool) => Some(Sure::Truth),
            _ => None,
        };
        let number = |e: &Expr| self.sure(depth, e) == Some(Sure::Number);
        let truth = |e: &Expr| self.sure(depth, e) == Some(Sure::Truth);
        let where_ = |c: &Expr, yes: bool, e: &Expr| self.and(c.known(yes)).sure(depth, e);
        let if_so = |so: bool, what: Sure| so.then_some(what);
        match e.view() {
            (Num(_), _) => Some(Sure::Number),
            (Truth(_), _) => Some(Sure::Truth),
            (Param(k), _) => kind(self.takes.get(*k)),
            (Old(k), _) if self.old => kind(self.takes.get(*k)),
            (Returned, _) => kind(self.returns),
            (Here(k), _) => self.closed().sure(depth, self.here.get(*k)?),
            (Len, [a]) => if_so(self.array(a).is_some(), Sure::Number),
            (Index, [a, i]) => if_so(number(i) && self.is_place(a, i), Sure::Number),
            (Op("not"), [a]) => if_so(truth(a), Sure::Truth),
            (Op("-"), [a]) => if_so(number(a), Sure::Number),
            (If, [c, a, b]) => where_(c, true, a).filter(|a| truth(c) && where_(c, false, b) == Some(*a)),
            (Op(o @ ("and" | "or")), [a, b]) => if_so(truth(a) && where_(a, *o == "and", b) == Some(Sure::Truth), Sure::Truth),
            (Op(o), [a, b]) if number(a) && number(b) => match *o {
                "+" | "-" | "*" => Some(Sure::Number),
                "div" | "mod" => if_so(b.constant().is_some_and(|b| b > Int::from(0)) || self.given.contains(&op("<", &self::number(0), b)), Sure::Number),
                "**" => if_so(self.natural(b), Sure::Number),
                "xor" | "bitand" | "bitor" => if_so(self.natural(a) && self.natural(b), Sure::Number),
                "<" | "<=" | "=" | "!=" => Some(Sure::Truth),
                _ => None,
            },
            (Op("=" | "!="), [a, b]) => if_so(truth(a) && truth(b), Sure::Truth),
            _ => None,
        }
    }

    // --- Numbers ---
    //
    // No number is below 0 there. So a number that has a sign here is there so many more, and what is asked of two numbers is how much more the
    // one there is, if that is known and is the same whatever they are. They are the same number where that is 0.
    //
    // Each number is a sum, of parts that are compared one with one. So it does not matter in what order they are added, nor on which side of a
    // comparison they stand.

    /// `e` as a sum. What is not added, taken away, or multiplied by a number that is written out, is one part.
    fn sum<'s>(&'s self, depth: usize, e: &'s Expr) -> Sum<&'s Expr> {
        let Some(depth) = depth.checked_sub(1) else { return Sum::one(e) };
        let part = |e| self.sum(depth, e);
        match e.view() {
            _ if e.turned().is_some() => Sum::one(e),
            (Op("+"), [a, b]) => part(a).plus(part(b)),
            (Op("-"), [a, b]) => part(a).less(part(b)),
            (Op("-"), [a]) => part(a).times(&Int::from(-1)),
            (Op("*"), [a, b]) => match (a.whole(), b.whole()) {
                (_, Some(n)) => part(a).times(&n),
                (Some(n), _) => part(b).times(&n),
                _ => Sum::one(e),
            },
            (Len, [a]) => self.length(a).map_or_else(|| Sum::one(e), Sum::known),
            // what `where` gives, if it speaks of no variable of its own
            (Here(k), _) => self.here.get(*k).map(part).filter(|s| s.parts.iter().all(|(_, e)| e.fixed(0))).unwrap_or_else(|| Sum::one(e)),
            _ => e.constant().map_or_else(|| Sum::one(e), Sum::known),
        }
    }

    /// How long this array is, if its kind says that.
    fn length(&self, a: &Expr) -> Option<Int> {
        Some(Int::from(self.array(a)?.0?))
    }

    /// `s` as a sum. A name is what it stands for, and so is the length of an array that has one.
    fn sum_there<'s>(&'s self, depth: usize, s: &'s SExpr) -> Sum<Part<'s>> {
        let part = |s| self.sum_there(depth, s);
        let one = || Sum::one(Part::There(s));
        // how many elements an array has that has so many bytes for each
        let length = |x, each: &Int| match self.means(x) {
            Some(Array(a, w)) if *w > 0 && *each == Int::from(*w) => self.length(a).filter(|_| depth > 0).map_or_else(|| Sum::one(Part::Length(a)), Sum::known),
            _ => one(),
        };
        match parts(s) {
            ("num", _) => num(s).map_or_else(one, Sum::known),
            ("name", _) => match self.means(s) {
                Some(Value(e, c)) => {
                    let Sum { parts, more } = self.sum(depth, e);
                    Sum { parts: parts.into_iter().map(|(k, e)| (k, Part::Here(e))).collect(), more: more + c }
                }
                _ => one(),
            },
            ("call", [f, x]) if is(f, "len") => length(x, &Int::from(1)),
            ("bin", [o, a, b]) => match (o.as_atom().unwrap_or(""), num(a), num(b)) {
                ("+", ..) => part(a).plus(part(b)),
                ("-", ..) => part(a).less(part(b)),
                ("*", _, Some(n)) => part(a).times(&n),
                ("*", Some(n), _) => part(b).times(&n),
                ("/", _, Some(n)) => match parts(a) {
                    ("call", [f, x]) if is(f, "len") => length(x, &n),
                    _ => one(),
                },
                _ => one(),
            },
            _ => one(),
        }
    }

    /// How much more is the one sum than the other? Each part of the one has to be one of the other, as many times.
    fn over(s: Sum<Part>, e: Sum<&Expr>, off: impl Fn(&Expr, &SExpr) -> Option<Int>) -> Option<Int> {
        let (mut left, mut more) = (s.parts, s.more - e.more);
        for (k, e) in e.parts {
            let found = |(i, (j, part)): (usize, &(Int, Part))| {
                let same = |yes: bool| yes.then(|| Int::from(0));
                let c = if *j != k { None } else {
                    match part {
                        Part::There(s) => off(e, s),
                        Part::Here(x) => same(e == *x),
                        Part::Length(a) => same(e.0 == Len && e.1[0] == **a),
                    }
                };
                Some((i, c?))
            };
            let (i, c) = left.iter().enumerate().find_map(found)?;
            left.remove(i);
            more += k * c;
        }
        left.is_empty().then_some(more)
    }

    /// `s` is `.u16`/`.u32`/`.u64` on a `u8` array `x` at byte offset `i`, and `sum_e` is the little-endian sum of those `w` bytes.
    fn le_word(&self, depth: usize, sum_e: &Sum<&Expr>, s: &SExpr) -> Option<Int> {
        let ("call", [f, x, i]) = parts(s) else { return None };
        let w = match f { SExpr::Atom(v) if v == ".u16" => 2, SExpr::Atom(v) if v == ".u32" => 4, SExpr::Atom(v) if v == ".u64" => 8, _ => return None };
        if sum_e.more != Int::from(0) || sum_e.parts.len() != w { return None; }
        let Some(Array(a, 1)) = self.means(x) else { return None };
        if !self.array(a).is_some_and(|(_, k)| *k == Kind::Unsigned(1)) { return None; }
        let ok = (0..w).all(|k| {
            let coeff = power(8 * k);
            let at = if k == 0 {
                i.clone()
            } else {
                SExpr::List(vec![SExpr::Atom("bin".into()), SExpr::Atom("+".into()), i.clone(), s_num(k as u64)])
            };
            sum_e.parts.iter().any(|(c, p)| *c == coeff && matches!(p.view(), (Index, [a2, j]) if a2 == a && self.number(depth, j, &at)))
        });
        ok.then(|| Int::from(0))
    }

    /// **How much more is the value of `s`, where it has one, than the number that `e` is?**
    fn offset(&self, depth: usize, e: &Expr, s: &SExpr) -> Option<Int> {
        let depth = depth.checked_sub(1)?;
        let sum_e = self.sum(depth, e);
        self.le_word(depth, &sum_e, s).or_else(|| Self::over(self.sum_there(depth, s), sum_e, |e, s| self.part(depth, e, s)))
    }

    /// Is the value of `s`, where it has one, the number that `e` is?
    fn number(&self, depth: usize, e: &Expr, s: &SExpr) -> bool {
        self.offset(depth, e, s) == Some(Int::from(0))
    }

    /// Is it as far from `x` to `y` as from `a` to `b`? Then `x` and `y` compare as `a` and `b` do.
    fn level(&self, depth: usize, (x, y): (&Expr, &Expr), (a, b): (&SExpr, &SExpr)) -> bool {
        let far = self.sum(depth, y).less(self.sum(depth, x));
        Self::over(self.sum_there(depth, b).less(self.sum_there(depth, a)), far, |e, s| self.offset(depth, e, s)) == Some(Int::from(0))
    }

    /// What is asked of two numbers, for what is one part of a sum.
    fn part(&self, depth: usize, e: &Expr, s: &SExpr) -> Option<Int> {
        let inside = || match e.view() {
            (Here(k), _) => self.closed().offset(depth, self.here.get(*k)?, s),
            _ if matches!(parts(s), ("ifx", _)) => self.by_side(depth, e, s),
            (Use(k), args) => {
                let (inside, e, s) = self.inside(depth, *k, args, s)?;
                inside.offset(depth, e, s)
            }
            (Through("sum"), [Expr(Op("..<"), range), body]) => {
                let (f, args) = s.definition_use()?;
                self.added(depth, (&range[0], &range[1]), body, f, args).then(|| Int::from(0))
            }
            (Through("sum"), [a, body]) => {
                self.array(a)?;
                self.offset(depth, &through("sum", &number(0), &len(a), body.at(self.vars, a)), s)
            }
            _ => None,
        };
        let unfolded = || self.unfolded(depth, e, s).then(|| Int::from(0));
        self.by_form(depth, e, s).or_else(|| self.element_there(depth, e, s)).or_else(unfolded).or_else(inside)
    }

    /// The same of a choice there: it is so on each side of it. What is given may rule out some of the cases in which a side is taken, or all.
    fn by_side(&self, depth: usize, e: &Expr, s: &SExpr) -> Option<Int> {
        let ("ifx", [test, yes, no]) = parts(s) else { return None };
        let side = |(t, s)| {
            let mut may = cases(test, t);
            may.retain(|facts| !self.given.iter().any(|g| self.shows(depth, facts, false, g)));
            let is = |so: bool, c: &Expr| may.iter().all(|facts| self.shows(depth, facts, so, c));
            (!may.is_empty()).then(|| match e.view() {
                (If, [c, a, _]) if is(true, c) => self.offset(depth, a, s),
                (If, [c, _, b]) if is(false, c) => self.offset(depth, b, s),
                _ => self.offset(depth, e, s),
            })
        };
        let all: Vec<_> = if few(test) { [(true, yes), (false, no)].into_iter().filter_map(side).collect() } else { Vec::new() };
        all.first()?.clone().filter(|_| all.iter().all(|n| *n == all[0]))
    }

    /// The same where both are one operation, or this is the lowest bytes of what has a name.
    fn by_form(&self, depth: usize, e: &Expr, s: &SExpr) -> Option<Int> {
        let same = |yes: bool| yes.then(|| Int::from(0));
        match (parts(s), e.view()) {
            (("bin", [o, a, b]), made) => match (o.as_atom()?, made) {
                (">>>32", _) => {
                    let ((x, low), k, ("bin", [o, a, m])) = (e.turned()?, num(b)?.to_usize()?, parts(a)) else { return None };
                    let right = 0 < k && k < 32 && low == power(k) && is(o, "%") && num(m) == Some(power(32));
                    same(right && self.fits(depth, 4, x) && self.number(depth, x, a))
                }
                // `+32` adds modulo 2**32 (flattening nested `+32`).
                ("+32", (Op("mod"), [x, y])) => {
                    fn sum32(s: &SExpr) -> SExpr {
                        match parts(s) {
                            ("bin", [o, a, b]) if is(o, "+32") => {
                                SExpr::List(vec![SExpr::Atom("bin".into()), SExpr::Atom("+".into()), sum32(a), sum32(b)])
                            }
                            _ => s.clone(),
                        }
                    }
                    let flat = SExpr::List(vec![SExpr::Atom("bin".into()), SExpr::Atom("+".into()), sum32(a), sum32(b)]);
                    let m = s_num(1u64 << 32);
                    self.operation(depth, "mod", (x, y), (&flat, &m))
                }
                // What moves a number to the right by k divides it by 2**k.
                (">>32", (Op("div"), [x, y])) => {
                    let m = num(b)?.to_u64().filter(|k| *k < 32).map(|k| s_num(1 << k))?;
                    self.operation(depth, "div", (x, y), (a, &m))
                }
                (o, (Op(p), [x, y])) => {
                    let signs = [("*", "*"), ("div", "/"), ("mod", "%"), ("xor", "^"), ("bitand", "&"), ("bitor", "|")];
                    signs.contains(&(*p, o)).then(|| self.operation(depth, p, (x, y), (a, b)))?
                }
                // one in the lowest bytes of what has the name: with a sign, it is there as `x +% 2**63`, or where it has fewer bytes, as
                // `(x +% 2**31) % 2**32`
                ("%", _) => match (self.means(a), parts(a)) {
                    (Some(Low(x, w)), _) => same(x == e && num(b) == Some(power(8 * w))),
                    (_, ("bin", [plus, x, half])) if is(plus, "+64") => match self.means(x)? {
                        Signed(x, w) if x == e && num(b) == Some(power(8 * w)) => num(half).filter(|h| h * 2 == power(8 * w)),
                        _ => None,
                    },
                    _ => None,
                },
                ("+64", _) => match self.means(a)? {
                    Signed(x, 8) if x == e => num(b).filter(|h| *h == power(63)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// An operation that is the same on both sides. A remainder is the same too where so many more is a multiple of what it is divided by, and a
    /// quotient is that many more.
    fn operation(&self, depth: usize, o: &str, (x, y): (&Expr, &Expr), (a, b): (&SExpr, &SExpr)) -> Option<Int> {
        let zero = Int::from(0);
        let c = self.offset(depth, x, a).filter(|_| self.number(depth, y, b))?;
        if c == zero {
            return Some(zero);
        }
        let m = y.constant().filter(|m| *m > zero && &c % m == zero)?;
        match o {
            "div" => Some(c / m),
            "mod" => Some(zero),
            _ => None,
        }
    }

    /// An element of an array, which the restated contract has as its bytes. One without a sign is that number, and one with a sign is there as
    /// one that is passed: `x +% 2**63`, or where it has fewer bytes, `(x +% 2**31) % 2**32`.
    fn element_there(&self, depth: usize, e: &Expr, s: &SExpr) -> Option<Int> {
        let (Index, [a, _]) = e.view() else { return None };
        match *self.array(a)?.1 {
            Kind::Unsigned(w) => self.is_element(depth, w, e, s).then(|| Int::from(0)),
            Kind::Signed(w) => {
                let half = power(8 * w) / 2;
                let more = |s: &SExpr| matches!(parts(s), ("bin", [o, x, h]) if is(o, "+64") && num(h).as_ref() == Some(&half) && self.is_element(depth, w, e, x));
                let there = match parts(s) {
                    ("bin", [o, x, m]) if is(o, "%") => w <= 8 && num(m) == Some(power(8 * w)) && more(x),
                    _ => w == 8 && more(s),
                };
                there.then_some(half)
            }
            _ => None,
        }
    }

    /// Are the `w` bytes of this element of an array the number `s`, without a sign?
    fn is_element(&self, depth: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        let same = |e: &Expr, s: &SExpr| self.number(depth, e, s);
        match (parts(s), e.view()) {
            (("index", [x, i]), (Index, [a, j])) => w == 1 && self.means(x) == Some(&Array(a.clone(), 1)) && same(j, i),
            (("call", [f, x, i]), (Index, [a, j])) => [(2, ".u16"), (4, ".u32"), (8, ".u64")].iter().filter(|(u, _)| *u == w).any(|&(w, view)| {
                let first_byte = || match parts(i) {
                    ("num", _) => j.constant().is_some_and(|j| num(i) == Some(j * w)),
                    ("bin", [o, n, i]) => is(o, "*") && is_num(n, w) && same(j, i),
                    _ => false,
                };
                is(f, view) && self.means(x) == Some(&Array(a.clone(), w)) && first_byte()
            }),
            _ => false,
        }
    }

    /// Is this, where it has a value, a number of `w` bytes?
    fn fits(&self, depth: usize, w: usize, e: &Expr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let fits = |e: &Expr| self.fits(depth, w, e);
        let is_le = || {
            let sum_e = self.sum(depth, e);
            let n = sum_e.parts.len();
            n > 0 && n <= w && sum_e.more == Int::from(0) && (0..n).all(|k| {
                let coeff = power(8 * k);
                sum_e.parts.iter().any(|(c, p)| *c == coeff && matches!(p.view(), (Index, [a, _]) if self.array(a).is_some_and(|(_, el)| *el == Kind::Unsigned(1))))
            })
        };
        e.constant().is_some_and(|n| n < power(8 * w))
            || w == 4 && e.turned().is_some_and(|(x, _)| fits(x))
            || is_le()
            || self.bytes_of(e).is_some_and(|u| u <= w)
            || match e.view() {
                (Op("mod"), [_, m]) => m.constant().is_some_and(|m| Int::from(0) < m && m <= power(8 * w)),
                (Op("div"), [a, b]) => b.constant().is_some_and(|m| {
                    Int::from(0) < m && [1usize, 2, 4, 8].into_iter().any(|u| power(8 * u) <= &m * power(8 * w) && self.fits(depth, u, a))
                }),
                (Op("+"), [a, rhs]) => match rhs.view() {
                    (Op("div"), [x, b]) => {
                        self.natural(a)
                            && self.natural(x)
                            && b.constant().is_some_and(|m| {
                                Int::from(0) < m
                                    && self.given.iter().any(|g| match g.view() {
                                        (Op("<"), [lhs, top]) => match lhs.view() {
                                            (Op("+"), [a2, rhs2]) => match rhs2.view() {
                                                (Op("div"), [hi, b2]) => {
                                                    a2 == a
                                                        && b2 == b
                                                        && top.constant().is_some_and(|t| t <= power(8 * w))
                                                        && self.given.contains(&op("<", x, hi))
                                                }
                                                _ => false,
                                            },
                                            _ => false,
                                        },
                                        _ => false,
                                    })
                            })
                    }
                    _ => false,
                },
                (Op("xor" | "bitand" | "bitor"), [a, b]) | (If, [_, a, b]) => fits(a) && fits(b),
                (Here(k), _) => self.here.get(*k).is_some_and(|e| self.closed().fits(depth, w, e)),
                (Use(k), args) => self.definitions.get(*k).and_then(|d| d.body.put(args)).is_some_and(|e| fits(&e)),
                _ => false,
            }
    }

    /// Is this a number of `w` bytes, with a sign?
    fn within(&self, w: usize, e: &Expr) -> bool {
        let half = power(8 * w) / 2;
        let kind = match e.view() {
            (Param(k) | Old(k), _) => self.takes.get(*k),
            (Returned, _) => self.returns,
            (Index, [a, _]) => self.array(a).map(|(_, kind)| kind),
            _ => None,
        };
        kind == Some(&Kind::Signed(w)) || e.whole().is_some_and(|n| -&half <= n && n < half)
    }

    /// A definition is what its body is with the values in the places of its parameters. What it requires has to be of numbers alone, and it has
    /// to calculate with each argument that is no number written out: then it has a value only where they have one.
    fn unfolded(&self, depth: usize, e: &Expr, s: &SExpr) -> bool {
        let (Use(k), args) = e.view() else { return false };
        self.definitions.get(*k).is_some_and(|d| {
            d.params.len() == args.len()
                && d.names.is_empty()
                && d.requires.iter().all(|r| r.put(args).is_some_and(|r| r.is_met()))
                && d.params.iter().zip(args).enumerate().all(|(i, (kind, a))| match kind {
                    Kind::Int => a.constant().is_some(),
                    Kind::Unsigned(4) => self.fits(depth, 4, a) && d.body.calculates(i),
                    Kind::List(n, el) => self.array(a).is_some_and(|(m, k)| m == *n && k == el.as_ref()),
                    _ => false,
                })
                && d.body.put(args).is_some_and(|b| self.number(depth, &b, s))
        })
    }

    /// Where definition `k`, applied to `args`, is a definition `s` there too: what is known inside of the two, and their bodies.
    fn inside(&self, depth: usize, k: usize, args: &[Expr], s: &SExpr) -> Option<(Known<'a>, &'a Expr, &'a SExpr)> {
        self.inside_arr(depth, k, args, s, None)
    }

    /// Is `r` (a `requires` of a definition, with `args` put in) sure to hold where `self` holds and each `a` in `args` has a value?
    fn met_arg(&self, params: &[Kind], args: &[Expr], r: &Expr) -> bool {
        if r.is_met() { return true; }
        let is_num_arg = |e: &Expr| params.iter().zip(args).any(|(k, a)| a == e && matches!(k, Kind::Int | Kind::Unsigned(_) | Kind::Signed(_)));
        match r.view() {
            (Op("<="), [a, e]) if *a == number(0) => {
                is_num_arg(e)
                    && (self.natural(e)
                        || matches!(e.view(), (Op("-"), [x, one]) if *one == number(1)
                            && self.given.contains(&op("<=", &number(0), x))
                            && (self.given.contains(&op("!=", x, &number(0)))
                                || self.given.contains(&op("!=", &number(0), x))
                                || self.given.contains(&op("<", &number(0), x)))))
            }
            (Op("<="), [lhs, rhs]) => match lhs.view() {
                (Op("*"), [c, q]) => match q.view() {
                    (Op("div"), [x, c2]) => {
                        x == rhs
                            && c2 == c
                            && c.constant().is_some_and(|v| v > Int::from(0))
                            && self.natural(x)
                            && is_num_arg(q)
                    }
                    (Op("-"), [x, one]) if *one == number(1) => {
                        c.constant().is_some_and(|v| v > Int::from(0))
                            && is_num_arg(q)
                            && self.given.contains(&op("<=", &op("*", c, x), rhs))
                    }
                    _ => false,
                },
                _ => false,
            },
            (Op("<"), [e, b]) if is_num_arg(e) => {
                if self.given.contains(r) { return true; }
                let Some(d) = b.constant() else { return false };
                match e.view() {
                    (Op("mod"), [_, m]) => m.constant().is_some_and(|c| Int::from(0) < c && c <= d),
                    (Op("div"), [x, m]) => self.natural(x) && m.constant().is_some_and(|c| {
                        Int::from(0) < c && self.given.iter().any(|g| matches!(g.view(), (Op("<"), [x2, hi]) if x2 == x && hi.constant().is_some_and(|h| h <= &c * &d)))
                    }),
                    _ => self.given.iter().any(|g| matches!(g.view(), (Op("<"), [e2, hi]) if e2 == e && hi.constant().is_some_and(|h| h <= d))),
                }
            }
            _ => false,
        }
    }

    fn inside_arr(&self, depth: usize, k: usize, args: &[Expr], s: &SExpr, arr_depth: Option<usize>) -> Option<(Known<'a>, &'a Expr, &'a SExpr)> {
        let (f, given) = s.definition_use().filter(|(f, _)| !is_native(f))?;
        let (d, o) = (self.definitions.get(k)?, self.restated.get(f)?);
        if !(d.params.len() == args.len() && o.params.len() == args.len() && given.len() == args.len())
            || !d.requires.iter().all(|r| r.put(args).is_some_and(|r| self.met_arg(&d.params, args, &r)))
        {
            return None;
        }
        let mut names = HashMap::new();
        for (j, ((kind, a), (x, s))) in d.params.iter().zip(args).zip(o.params.iter().zip(given)).enumerate() {
            let there = leaf(Param(j));
            let means = match kind {
                Kind::Bool if self.is_bit(depth, a, s) => Bit(there),
                Kind::Int => Value(there, self.offset(depth, a, s)?),
                Kind::Unsigned(w) if self.fits(depth, *w, a) => Value(there, self.offset(depth, a, s)?),
                Kind::Signed(w) if self.within(*w, a) => Value(there, self.offset(depth, a, s)?),
                Kind::List(n, of) => {
                    let by_name = match parts(s) {
                        ("name", _) => match (self.means(s), self.array(a)) {
                            (Some(Array(b, w)), Some((m, kind))) if a == b && (n.is_none() || *n == m) && **of == *kind => Some(Array(there.clone(), *w)),
                            _ => None,
                        },
                        ("slice", [arr_s, lo_s, hi_s]) => match (a.view(), n, of.as_ref()) {
                            ((Index, [base, range]), Some(m), Kind::Unsigned(1)) => match range.view() {
                                (Op("..<"), [lo, hi]) => (*m > 0
                                    && self.means(arr_s) == Some(&Array(base.clone(), 1))
                                    && self.array(base).is_some_and(|(_, el)| *el == Kind::Unsigned(1))
                                    && self.offset(depth, lo, lo_s) == Some(Int::from(0))
                                    && self.offset(depth, hi, hi_s) == Some(Int::from(0))
                                    && self.offset(depth, lo, hi_s) == Some(Int::from(*m)))
                                .then_some(Array(there.clone(), 1)),
                                _ => None,
                            },
                            _ => None,
                        },
                        _ => None,
                    };
                    match by_name {
                        Some(m) => m,
                        None => match (n, of.as_ref(), arr_depth) {
                            (Some(m), Kind::Unsigned(w), Some(ad)) if *m > 0 && *w > 1 && self.bytes(ad, *m, *w, a, s) => Array(there, *w),
                            _ => return None,
                        },
                    }
                }
                _ => return None,
            };
            names.insert(x.clone(), means);
        }
        let given = d.requires.iter().filter(|r| r.fixed(0)).cloned().collect();
        let known = Known { takes: &d.params, returns: None, here: &d.names, here_arr: Vec::new(), names, given, vars: 0, old: false, self_def: None, ..*self };
        (known.names.len() == args.len()).then_some((known, &d.body, &o.body))
    }

    // --- Tests ---

    /// Has `e` the value `yes` where the test `s` has the value `t`?
    fn told(&self, depth: usize, yes: bool, e: &Expr, (s, t): &Fact) -> bool {
        let level = |two: (&Expr, &Expr), there: (&SExpr, &SExpr)| self.level(depth, two, there);
        let compared = match (e.view(), comparison(s, *t == yes)) {
            ((Op(o), [x, y]), Some((p, a, b))) => *o == p && (level((x, y), (a, b)) || ["=", "!="].contains(&p) && level((x, y), (b, a))),
            _ => false,
        };
        // what is below another is not equal to it
        let apart = match (e.view(), comparison(s, *t)) {
            ((Op("="), [x, y]), Some(("<", a, b))) => !yes && (level((x, y), (a, b)) || level((x, y), (b, a))),
            _ => false,
        };
        // a flag is 0 or 1
        let flagged = |o: &SExpr, flag: &SExpr, may: &dyn Fn(&str, Int) -> bool| {
            let may = |v: usize| may(o.as_atom().unwrap_or(""), Int::from(v));
            self.flag(flag) == Some(e) && (!may(0) || !yes) && (!may(1) || yes)
        };
        let is_flag = match parts(s) {
            ("bin", [o, a, b]) => match (num(a), num(b)) {
                (Some(n), _) => flagged(o, b, &|o, v| compared_to(o, &n, &v, *t)),
                (_, Some(n)) => flagged(o, a, &|o, v| compared_to(o, &v, &n, *t)),
                _ => false,
            },
            _ => false,
        };
        compared || apart || is_flag
    }

    /// **Do these facts show that `e` has the value `yes`?**
    fn shows(&self, depth: usize, facts: &[Fact], yes: bool, e: &Expr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let shows = |yes: bool, e: &Expr| self.shows(depth, facts, yes, e);
        let assuming = |c: &Expr, so: bool, e: &Expr| self.and(c.known(so)).shows(depth, facts, yes, e);
        facts.iter().any(|f| self.told(depth, yes, e, f))
            || yes && self.given.contains(e)
            || match e.view() {
                (Truth(b), _) => *b == yes,
                (Op("not"), [a]) => shows(!yes, a),
                // both, or else one of the two
                (Op(o @ ("and" | "or")), [a, b]) => if (*o == "and") == yes { shows(yes, a) && shows(yes, b) } else { shows(yes, a) || shows(yes, b) },
                (If, [c, a, b]) => {
                    shows(true, c) && shows(yes, a)
                        || shows(false, c) && shows(yes, b)
                        || self.sure(depth, c) == Some(Sure::Truth) && assuming(c, true, a) && assuming(c, false, b)
                }
                (Op("!="), [a, b]) => shows(!yes, &op("=", a, b)),
                (Op("="), [a, b]) => match (self.array(a), self.array(b)) {
                    (Some((n, _)), Some((m, _))) => {
                        // as long as each other, and each element the same
                        let all = through("every", &number(0), &len(a), op("=", &element(a, self.vars), &element(b, self.vars)));
                        shows(yes, &if n.is_some() && n == m { all } else { op("and", &op("=", &len(a), &len(b)), &all) })
                    }
                    _ => shows(yes, &Expr(If, vec![a.clone(), b.clone(), not(b)])), // two tests
                },
                (Here(k), _) => self.here.get(*k).is_some_and(|e| self.closed().shows(depth, facts, yes, e)),
                (Through(word @ ("every" | "some")), [Expr(Op("..<"), range), body]) => {
                    // it is not so of every one: of some it is not
                    let other = if *word == "every" { "some" } else { "every" };
                    !yes && shows(true, &through(other, &range[0], &range[1], not(body)))
                        || yes == (*word == "every") && shows(true, &op("<=", &range[1], &range[0])) // (of none it is so)
                        || facts.iter().any(|(s, t)| {
                            let ("bin", [o, f, n]) = parts(s) else { return false };
                            let ((Some(n), Some(o)), Some((f, args))) = ((num(n), o.as_atom()), f.definition_use()) else { return false };
                            !compared_to(o, &Int::from(usize::from(!yes)), &n, *t) && self.ranged(depth, yes, *word == "every", (&range[0], &range[1]), body, f, args)
                        })
                }
                (Through(word), [a, body]) if self.array(a).is_some() => shows(yes, &through(word, &number(0), &len(a), body.at(self.vars, a))),
                // a definition that is true or false is there one of 1 or 0
                (Use(k), args) => facts.iter().any(|(s, t)| {
                    let ("bin", [o, f, n]) = parts(s) else { return false };
                    let (Some(n), Some(o), Some((inside, e, body))) = (num(n), o.as_atom(), self.inside(depth, *k, args, f)) else { return false };
                    few(body) && ends(body).iter().all(|(facts, end)| num(end).is_some_and(|v| !compared_to(o, &v, &n, *t) || inside.shows(depth, facts, yes, e)))
                }),
                _ => false,
            }
    }

    // --- Words that go through a list ---

    /// What each parameter of a definition stands for, by what it is applied to: what has that name, or one of a few numbers, or true or false
    /// where one of those is.
    fn bindings(&self, depth: usize, params: &[String], args: &[SExpr]) -> Option<HashMap<String, Means>> {
        let places = || (0..self.takes.len()).map(|k| leaf(Old(k)));
        let simple: Vec<Expr> = [leaf(Returned)].into_iter().chain(places()).chain(places().map(|e| len(&e))).chain((0..self.vars).map(|v| leaf(Var(v)))).collect();
        let mut names = HashMap::new();
        for (p, s) in params.iter().zip(args) {
            let means = match parts(s) {
                ("name", _) => self.means(s)?.clone(),
                _ => match simple.iter().find_map(|e| Some(Value(e.clone(), self.offset(depth, e, s)?))) {
                    Some(value) => value,
                    None => Bit(simple.iter().find(|e| self.is_bit(depth, e, s))?.clone()),
                },
            };
            names.insert(p.clone(), means);
        }
        (params.len() == args.len() && names.len() == params.len()).then_some(names)
    }

    /// The definition `f`, applied to these, as one that goes through the numbers from `lo` up to `hi`: from the last one down, or from the first
    /// one up. Each way in which it can be read so.
    fn walks(&self, depth: usize, (lo, hi): (&Expr, &Expr), f: &str, args: &[SExpr]) -> Vec<Walk<'a>> {
        let Some(d) = self.restated.get(f).filter(|_| !is_native(f)) else { return vec![] };
        let (Some((n, params)), Some((start, args))) = (d.params.split_last(), args.split_last()) else { return vec![] };
        let (Some(names), ("ifx", [end, last, rest])) = (self.bindings(depth, params, args), parts(&d.body)) else { return vec![] };
        let ("bin", [o, x, y]) = parts(end) else { return vec![] };
        if names.contains_key(n) || !is(o, "<=") || !lo.fixed(self.vars) || !hi.fixed(self.vars) {
            return vec![];
        }

        let read = |down: bool| {
            // It is `n`, or where the definition goes down, what is below `n`. The test says that it has come to the other end.
            let (this, above) = (leaf(Var(self.vars)), op("+", &leaf(Var(self.vars)), &number(1)));
            let (first, at_the_end) = if down { (hi, (&above, lo)) } else { (lo, (hi, &this)) };
            let mut inside = Known { names: names.clone(), vars: self.vars + 1, ..self.clone() };
            inside.names.insert(n.clone(), Value(this.clone(), Int::from(u8::from(down))));
            let next = s_bin(if down { "-" } else { "+" }, s_name(n), s_num(1));
            (self.number(depth, first, start) && inside.level(depth, at_the_end, (x, y))).then(|| Walk {
                one: inside.and(vec![op("<=", lo, &this), op("<", &this, hi)]),
                again: s_call(f, params.iter().map(|p| s_name(p)).chain([next]).collect()),
                last,
                rest,
            })
        };
        [true, false].into_iter().filter_map(read).collect()
    }

    /// `every` one of these numbers has `body` (`all`), or `some` one has it, against such a definition: it is 1 where that holds, and 0 where it
    /// does not or where there is no such place in an array. With `yes`, that holds where the definition is 1; else it does not hold where the
    /// definition is 0.
    fn ranged(&self, depth: usize, yes: bool, all: bool, range: (&Expr, &Expr), body: &Expr, f: &str, args: &[SExpr]) -> bool {
        self.walks(depth, range, f, args).iter().any(|walk| {
            // Each end is 0, 1, or what it is of the others. Where that settles it, it is known of this one.
            let settled = |(facts, end): &(Vec<Fact>, SExpr)| {
                let here = || walk.one.shows(depth, facts, yes, body);
                if *end == walk.again {
                    yes != all || here()
                } else if is_num(end, usize::from(yes)) {
                    yes != all && here() || walk.one.given.iter().any(|g| walk.one.shows(depth, facts, false, g))
                } else {
                    is_num(end, usize::from(!yes))
                }
            };
            is_num(walk.last, usize::from(all)) && few(walk.rest) && ends(walk.rest).iter().all(settled)
        })
    }

    /// The `sum` of `body` for each of these numbers, against such a definition: it is what it is of the others, and the number that `body` is.
    fn added(&self, depth: usize, range: (&Expr, &Expr), body: &Expr, f: &str, args: &[SExpr]) -> bool {
        self.walks(depth, range, f, args).iter().any(|walk| {
            let mut there = walk.one.sum_there(depth, walk.rest);
            let others = |(k, part): &(Int, Part)| *k == Int::from(1) && matches!(part, Part::There(s) if **s == walk.again);
            let Some(i) = there.parts.iter().position(others) else { return false };
            there.parts.remove(i);
            let here = Self::over(there, walk.one.sum(depth, body), |e, s| walk.one.offset(depth, e, s));
            is_num(walk.last, 0) && here == Some(Int::from(0))
        })
    }

    /// Is `s` the number `e`, or does a definition of the restated contract come to it?
    fn gives(&self, e: &Expr, s: &SExpr) -> bool {
        let opened = || {
            let (f, args) = s.definition_use().filter(|(f, _)| !is_native(f))?;
            let d = self.restated.get(f)?;
            Some(Known { names: self.bindings(DEPTH, &d.params, args)?, ..self.clone() }.number(DEPTH, e, &d.body))
        };
        self.number(DEPTH, e, s) || opened() == Some(true)
    }

    /// Does `s` give the element `e` of `w` bytes: directly via `gives`, or as a `w`-byte little-endian read of a byte-packed list `bytes`?
    fn gives_word(&self, w: usize, e: &Expr, s: &SExpr) -> bool {
        self.gives(e, s)
            || match (e.view(), parts(s)) {
                ((Index, [a, j]), ("call", [f, arr_s, idx])) => {
                    let u = match f {
                        SExpr::Atom(v) if v == ".u16" => 2,
                        SExpr::Atom(v) if v == ".u32" => 4,
                        SExpr::Atom(v) if v == ".u64" => 8,
                        _ => 0,
                    };
                    let first_byte = match parts(idx) {
                        ("num", _) => j.constant().is_some_and(|j| num(idx) == Some(j * u)),
                        ("bin", [o, k, i]) => is(o, "*") && is_num(k, u) && self.number(DEPTH, j, i),
                        _ => false,
                    };
                    u > 1
                        && u == w
                        && first_byte
                        && self.shape_of(32, arr_s).is_some_and(|(m, u2)| m > 0 && u2 == u && self.bytes(DEPTH, m, u, a, arr_s))
                }
                _ => false,
            }
    }

    /// Is this true wherever all these assertions hold? It is found in each case of one of them, with what is so by those that have one case.
    fn promised(&self, e: &Expr, assertions: &[SExpr]) -> bool {
        let taken_apart: Vec<_> = assertions.iter().filter(|s| few(s)).map(|s| cases(s, true)).collect();
        let together: Vec<Fact> = taken_apart.iter().filter(|cases| cases.len() == 1).flat_map(|cases| cases[0].clone()).collect();
        taken_apart.iter().any(|cases| cases.iter().all(|facts| self.shows(DEPTH, &[&facts[..], &together].concat(), true, e)))
    }

    /// Is `s` the number `e`, or one that is equal to it by what is given?
    fn equals(&self, e: &Expr, s: &SExpr) -> bool {
        let other = |g: &Expr| match g.view() {
            (Op("="), [x, y]) => x == e && self.number(DEPTH, y, s) || y == e && self.number(DEPTH, x, s),
            _ => false,
        };
        self.number(DEPTH, e, s) || self.given.iter().any(other)
    }

    /// Is `t` one of the numbers from `lo` on and before `hi`, by what is given?
    fn between(&self, t: &Expr, lo: &SExpr, hi: &SExpr) -> bool {
        let from = |g: &Expr| matches!(g.view(), (Op("<="), [x, m]) if m == t && self.equals(x, lo));
        let before = |g: &Expr| matches!(g.view(), (Op("<"), [m, x]) if m == t && self.equals(x, hi));
        (is_num(lo, 0) && self.natural(t) || self.given.iter().any(from)) && self.given.iter().any(before)
    }

    // --- Arrays ---

    /// Is `s` element `v0` of the list `e`, of `n` numbers of `w` bytes each?
    fn element(&self, depth: usize, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        match (e.view(), parts(s)) {
            ((If, [c, a, b]), ("ifx", [test, x, y])) => {
                let side = |(v, x): (bool, &SExpr)| {
                    cases(test, v).iter().all(|facts| {
                        self.shows(DEPTH, facts, true, c) && self.element(depth, n, w, a, x) || self.shows(DEPTH, facts, false, c) && self.element(depth, n, w, b, x)
                    })
                };
                c.fixed(0) && few(test) && [(true, x), (false, y)].into_iter().all(side)
            }
            ((Through("list"), [Expr(Op("..<"), range), body]), _) => {
                range[0] == number(0) && range[1].constant() == Some(Int::from(n)) && (self.number(DEPTH, body, s) || match (body.view(), parts(s)) {
                    ((Index, [a, j]), ("call", [f, arr_s, idx])) => {
                        let u = match f { SExpr::Atom(v) if v == ".u16" => 2, SExpr::Atom(v) if v == ".u32" => 4, SExpr::Atom(v) if v == ".u64" => 8, _ => 0 };
                        let first_byte = match parts(idx) {
                            ("num", _) => j.constant().is_some_and(|j| num(idx) == Some(j * u)),
                            ("bin", [o, k, i]) => is(o, "*") && is_num(k, u) && self.number(DEPTH, j, i),
                            _ => false,
                        };
                        u > 1 && u == w && first_byte && self.shape_of(32, arr_s).is_some_and(|(m, u2)| m > 0 && u2 == u && self.bytes(depth, m, u, a, arr_s))
                    }
                    _ => false,
                })
            }
            ((Param(_) | Old(_), _), _) => self.array(e) == Some((Some(n), &Kind::Unsigned(w))) && self.number(DEPTH, &element(e, 0), s),
            _ => false,
        }
    }

    /// Is `s` the list `e` of `n` numbers, made one by one, written out, or a `where`-bound list?
    fn items(&self, depth: usize, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        match (e.view(), parts(s)) {
            (_, ("name", _)) => self.means(s) == Some(&Words(e.clone(), n, w)),
            (_, ("each", [x, v, lo, hi])) => {
                let v0 = leaf(Var(0));
                let inside = Known { vars: 1, ..self.with(v, Means::number(v0.clone())) }.and(vec![op("<=", &number(0), &v0), op("<", &v0, &number(n))]);
                is_num(lo, 0) && is_num(hi, n) && self.vars == 0 && self.names.values().all(|m| m.fixed(0)) && inside.element(depth, n, w, e, x)
            }
            ((List, es), ("list", ss)) => es.len() == n && ss.len() == n && es.iter().zip(ss).all(|(e, s)| self.number(DEPTH, e, s)),
            _ => false,
        }
    }

    /// Hint for `(length, width)` of a byte-packed list returned by `s` (checked by `bytes`).
    fn shape_of(&self, fuel: usize, s: &SExpr) -> Option<(usize, usize)> {
        let fuel = fuel.checked_sub(1)?;
        match parts(s) {
            ("let", [_, _, rest]) => self.shape_of(fuel, rest),
            ("ifx", [_, a, b]) => self.shape_of(fuel, a).or_else(|| self.shape_of(fuel, b)),
            ("call", [f, w, l]) if is(f, "le_bytes") => {
                let w = num(w)?.to_usize()?;
                if !matches!(w, 2 | 4 | 8) { return None; }
                match parts(l) {
                    ("list", xs) => Some((xs.len(), w)),
                    ("each", [_, _, lo, hi]) if is_num(lo, 0) => num(hi)?.to_usize().filter(|&n| n > 0).map(|n| (n, w)),
                    _ => None,
                }
            }
            ("call", [f, ..]) => {
                let f = f.as_atom()?;
                if is_native(f) { return None; }
                self.shape_of(fuel, &self.restated.get(f)?.body)
            }
            _ => None,
        }
    }

    /// Are the bytes that `s` is those of the `n` elements of the list `e`, `w` for each?
    fn bytes(&self, depth: usize, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let direct = match parts(s) {
            ("name", _) => self.means(s) == Some(&Array(e.clone(), w)) && self.array(e) == Some((Some(n), unsigned_kind(w).unwrap_or(&Kind::Int))),
            ("call", [f, m, x]) if is(f, "le_bytes") && is_num(m, w) => self.means(x) == Some(&Words(e.clone(), n, w)),
            _ => false,
        };
        if direct { return true; }
        match (e.view(), parts(s)) {
            ((Here(k), _), _) => self.here.get(*k).is_some_and(|e| self.closed().bytes(depth, n, w, e, s)),
            // a name that a `let` gives is one that `where` gives
            (_, ("let", [x, d, rest])) => {
                if let Some(k) = (0..self.here.len()).find(|k| self.closed().number(DEPTH, &self.here[*k], d)) {
                    return self.with(x, Means::number(leaf(Here(k)))).bytes(depth, n, w, e, rest);
                }
                if let ("list", xs) = parts(d) {
                    let m = xs.len();
                    if m > 0 {
                        let found = (0..self.here.len()).find_map(|k| {
                            let (List, es) = self.here[k].view() else { return None };
                            if es.len() != m { return None; }
                            let cl = self.closed();
                            [1usize, 2, 4, 8].into_iter().find(|&u| es.iter().all(|el| cl.fits(DEPTH, u, el)) && cl.items(depth, m, u, &self.here[k], d)).map(|u| (k, u))
                        });
                        if let Some((k, u)) = found {
                            let mut next = self.with(x, Words(leaf(Here(k)), m, u));
                            next.here_arr.insert(0, (k, m, u));
                            if next.bytes(depth, n, w, e, rest) { return true; }
                        }
                    }
                }
                if let ("each", [_, _, lo, hi]) = parts(d) {
                    if is_num(lo, 0) {
                        if let Some(m) = num(hi).and_then(|v| v.to_usize()).filter(|&m| m > 0) {
                            let found = (0..self.here.len()).find_map(|k| {
                                let (Through("list"), [Expr(Op("..<"), range), body]) = self.here[k].view() else { return None };
                                if range[0] != number(0) || range[1].constant() != Some(Int::from(m)) { return None; }
                                let cl = self.closed();
                                let cl1 = Known { vars: 1, ..cl.clone() };
                                [1usize, 2, 4, 8].into_iter().find(|&u| cl1.fits(DEPTH, u, body) && cl.items(depth, m, u, &self.here[k], d)).map(|u| (k, u))
                            });
                            if let Some((k, u)) = found {
                                let mut next = self.with(x, Words(leaf(Here(k)), m, u));
                                next.here_arr.insert(0, (k, m, u));
                                if next.bytes(depth, n, w, e, rest) { return true; }
                            }
                        }
                    }
                }
                if let Some((m, u)) = self.shape_of(32, d) {
                    if m > 0 && u > 1 {
                        let cl = self.closed();
                        if let Some(k) = (0..self.here.len()).find(|&k| cl.bytes(depth, m, u, &self.here[k], d)) {
                            let mut next = self.with(x, Array(leaf(Here(k)), u));
                            next.here_arr.insert(0, (k, m, u));
                            return next.bytes(depth, n, w, e, rest);
                        }
                    }
                }
                false
            }
            ((If, [c, a, b]), ("ifx", [test, x, y])) => {
                let side = |(v, side): (bool, &SExpr)| {
                    cases(test, v).into_iter().all(|facts| {
                        self.shows(DEPTH, &facts, true, c) && self.and(c.known(true)).bytes(depth, n, w, a, side)
                            || self.shows(DEPTH, &facts, false, c) && self.and(c.known(false)).bytes(depth, n, w, b, side)
                    })
                };
                c.fixed(0) && few(test) && [(true, x), (false, y)].into_iter().all(side)
            }
            ((Use(k), args), ("call", _)) => {
                let Some((f, _)) = s.definition_use() else { return false };
                let Some((mut inside, e, s)) = self.inside_arr(DEPTH, *k, args, s, Some(depth)) else { return false };
                let tag = (*k, f.to_string(), n, w, inside.names.clone());
                if self.self_def.as_ref() == Some(&tag) {
                    true
                } else {
                    inside.self_def = Some(tag);
                    inside.bytes(depth, n, w, e, s)
                }
            }
            _ if w == 1 => self.items(depth, n, w, e, s),
            (_, ("call", [f, m, l])) => is(f, "le_bytes") && is_num(m, w) && self.items(depth, n, w, e, l),
            _ => false,
        }
    }
}

/// Has `a o b` the value `t`?
fn compared_to(o: &str, a: &Int, b: &Int, t: bool) -> bool {
    compared(o, a, b) == Some(t)
}

// --- The whole contract ---

impl Chosen {
    /// What the names of the restated contract's arguments stand for, if each parameter is given there as C passes it.
    fn arguments(&self, f: &FnDecl) -> Option<HashMap<String, Means>> {
        let (mut names, mut args) = (HashMap::new(), f.args.iter());
        for (k, kind) in self.contract.takes.iter().enumerate() {
            let (a, old) = (args.next()?, leaf(Old(k)));
            let does = if self.contract.may_change.contains(&k) { Mode::Inout } else { Mode::Read };
            // How many bytes each of these has, if they are numbers. (An array whose numbers have a sign is only read, so far.)
            let bytes = |of: &Kind| match *of {
                Kind::Unsigned(w) => Some(w),
                Kind::Signed(w) if does == Mode::Read => Some(w),
                _ => None,
            };
            let means = match (kind, &a.kind) {
                (Kind::List(None, of), ArgKind::Array(mode, Extent::Given(length, each))) if bytes(of) == Some(*each) && *each > 0 && *mode == does => {
                    args.next().filter(|l| l.name == *length && l.kind == ArgKind::Number)?;
                    names.insert(length.clone(), Means::number(len(&old)));
                    Array(old, *each)
                }
                (Kind::List(Some(n), of), ArgKind::Array(mode, Extent::Const(size))) if *mode == does => match bytes(of) {
                    Some(w) if *n > 0 && w > 0 && n.checked_mul(w) == Some(*size) => Array(old, w),
                    _ => return None,
                },
                (Kind::Unsigned(8), ArgKind::Number) => Means::number(old),
                (Kind::Unsigned(w), ArgKind::Number) => Low(old, *w),
                (Kind::Signed(w), ArgKind::Number) => Signed(old, *w),
                (Kind::Bool, ArgKind::Number) => Flag(old),
                _ => return None,
            };
            names.insert(a.name.clone(), means);
        }
        // every argument has a name of its own
        (args.next().is_none() && names.len() == f.args.len() && !names.contains_key("result")).then_some(names)
    }

    /// Does this hold of whatever a caller passes who keeps to what the contract requires? It may say that a flag is 0 or 1, which C sees to, and
    /// that an array has at most 2^63 - 1 bytes.
    fn asked(&self, known: &Known, f: &FnDecl, s: &SExpr) -> bool {
        let flag = matches!(parts(s), ("bin", [o, low, one]) if is(o, "<=") && is_num(one, 1) && known.flag(low).is_some());
        let of = |x: &SExpr| match known.means(x)? {
            Value(Expr(Len, a), _) => match a.first()? {
                Expr(Old(k), _) => self.contract.takes.get(*k),
                _ => None,
            },
            _ => None,
        };
        let most = |x: &SExpr, n: &SExpr| match (of(x), num(n)) {
            (Some(Kind::List(None, element)), Some(n)) => match **element {
                Kind::Unsigned(w) | Kind::Signed(w) => n * Int::from(w) >= Int::from(1u64 << 63),
                _ => false,
            },
            _ => false,
        };
        let short = matches!(parts(s), ("bin", [o, x, n]) if is(o, "<") && most(x, n));
        flag || short || known.given.iter().any(|e| e.few() && e.cases(true).iter().all(|facts| owed(known, f, facts, s)))
    }

    /// May the trace depend on no more there than here? What is not named there is named here, and each value that is named there is that of
    /// something named here.
    fn reveals(&self, known: &Known, f: &FnDecl) -> bool {
        let Some(shown) = &self.contract.may_reveal else { return true };
        let named = known.names.iter().all(|(x, means)| {
            f.hidden.contains(x)
                || match means {
                    Array(Expr(Old(k), _), _) | Value(Expr(Old(k), _), _) => shown.contains(&leaf(Param(*k))),
                    Value(Expr(Len, _), _) => true, // (the length of an array may show)
                    _ => false,
                }
        });
        let is_shown = |s: &SExpr| {
            let same = |e: &Expr| known.offset(DEPTH, e, s).is_some() || known.flag(s) == Some(e);
            has_value(f, s) && shown.iter().any(|e| same(&e.settled(&[])))
        };
        named && f.trace_exprs.iter().all(is_shown)
    }

    /// Does this promise follow from those that are there, where this is known? `result`: the name of the result there, and what it stands for.
    fn follows(&self, known: &Known, result: &Option<(String, Means)>, f: &FnDecl, depth: usize, e: &Expr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let follows = |known: &Known, e: &Expr| self.follows(known, result, f, depth, e);
        let truth = |t: &Expr| known.sure(DEPTH, t) == Some(Sure::Truth);
        let equation = |y: Expr| self.contract.returns == Some(Kind::Unsigned(8)) && f.returns.as_ref().is_some_and(|s| known.gives(&y, s));
        let mut named = known.clone();
        named.names.extend(result.clone());
        named.promised(e, &f.post_facts)
            || e.result().is_some_and(equation)
            || known.given.contains(e)
            || match e.view() {
                (Truth(b), _) => *b,
                (If, [t, a, b]) => {
                    let (yes, part) = (leaf(Truth(true)), |a: &Expr, b: &Expr| Expr(If, vec![t.clone(), a.clone(), b.clone()]));
                    *a != yes && *b != yes && follows(known, &part(a, &yes)) && follows(known, &part(&yes, b))
                        || truth(t) && follows(&known.and(t.known(true)), a) && follows(&known.and(t.known(false)), b)
                }
                (Op("and"), [a, b]) => follows(known, a) && follows(known, b),
                (Op("or"), [a, b]) => truth(a) && follows(&known.and(a.known(false)), b) || truth(b) && follows(&known.and(b.known(false)), a),
                (Here(k), _) => known.here.get(*k).is_some_and(|e| follows(&known.closed(), e)),
                (Op("="), [x, y]) => {
                    self.equal(known, f, &follows, x, y) || self.equal(known, f, &follows, y, x) || x == y && known.sure(DEPTH, x).is_some()
                }
                (Through("every"), [Expr(Op("..<"), range), body]) => {
                    let (lo, hi, v) = (&range[0], &range[1], leaf(Var(known.vars)));
                    let inside = Known { vars: known.vars + 1, ..known.clone() }.and(vec![op("<=", lo, &v), op("<", &v, hi)]);
                    range.iter().all(|e| e.fixed(known.vars) && known.sure(DEPTH, e) == Some(Sure::Number))
                        && known.names.values().all(|means| means.fixed(known.vars))
                        && follows(&inside, body)
                }
                (Through("every"), [a, body]) => {
                    known.array(a).is_some() && follows(known, &through("every", &number(0), &length(a), body.at(known.vars, a)))
                }
                _ => false,
            }
    }

    /// Are these equal? Two arrays are if they are as long as each other, and each element is the same.
    fn equal(&self, known: &Known, f: &FnDecl, follows: &dyn Fn(&Known, &Expr) -> bool, x: &Expr, y: &Expr) -> bool {
        let long = |n: &Expr| follows(known, &op("=", &length(x), n));
        let each = |n: &Expr, y: &Expr| follows(known, &through("every", &number(0), n, op("=", &element(x, known.vars), y)));
        self.written(known, f, x, y)
            || self.stands(known, f, x, y)
            || match y.view() {
                (If, [c, a, b]) => follows(known, &Expr(If, vec![c.clone(), op("=", x, a), op("=", x, b)])),
                _ if known.array(x).is_none() => false,
                (Through("list"), [Expr(Op("..<"), range), body]) => range[0] == number(0) && long(&range[1]) && each(&range[1], body),
                _ => known.array(y).is_some() && long(&length(y)) && each(&length(x), &element(y, known.vars)),
            }
    }

    /// Is `x` an array that may change, and are its bytes there those of `y`?
    fn written(&self, known: &Known, f: &FnDecl, x: &Expr, y: &Expr) -> bool {
        let Param(k) = x.0 else { return false };
        let Some((Some(n), &Kind::Unsigned(w))) = known.array(&leaf(Old(k))) else { return false };
        f.ensures.iter().any(|(run, lo, hi, value)| {
            known.names.get(run) == Some(&Array(leaf(Old(k)), w)) && is_num(lo, 0) && is_num(hi, n * w) && known.bytes(DEPTH, n, w, y, value)
        })
    }

    /// Is `x` an element of an array that may change, and is `y` what it is there?
    fn stands(&self, known: &Known, f: &FnDecl, x: &Expr, y: &Expr) -> bool {
        let (Index, [Expr(Param(k), _), t]) = x.view() else { return false };
        let Some((_, &Kind::Unsigned(w))) = known.array(&leaf(Old(*k))) else { return false };
        f.ensures.iter().any(|(run, from, _, value)| {
            let said = things(w, from, value).filter(|_| known.names.get(run) == Some(&Array(leaf(Old(*k)), w)));
            said.is_some_and(|(v, b, lo, hi)| known.between(t, lo, hi) && known.with(v, Means::number(t.clone())).gives_word(w, y, b))
        })
    }

    /// **Does the contract `f`, whose definitions are `restated`, promise all that this one promises, and ask for no more?** If a promise is
    /// missing there, the error is the number of the first one.
    pub fn is_restated(&self, arm: bool, f: &FnDecl, restated: &HashMap<String, DefDecl>) -> Result<(), Option<usize>> {
        let p = &self.contract;
        let names = self.arguments(f).ok_or(None)?;
        // When it is called, a parameter and its `old` are one value, and what is required is true.
        let settled = |es: &[Expr], changed: &[usize]| es.iter().map(|e| e.settled(changed)).collect::<Vec<_>>();
        // When it returns, other than it was may be what it may change, and an array that may have bytes in common with another.
        let changed: Vec<usize> = p.may_change.iter().copied().chain(p.shared.iter().flat_map(|(k, j, _)| [*k, *j])).collect();
        let (before, after) = (settled(&p.names, &[]), settled(&p.names, &changed));
        let mut given = settled(&p.requires, &[]);
        given.retain(|e| e.fixed(0));
        let known = Known { definitions: &self.definitions, restated, takes: &p.takes, returns: None, here: &before, here_arr: Vec::new(), names, given, vars: 0, old: true, self_def: None };
        let array = |x: &String| match known.names.get(x) {
            Some(Array(Expr(Old(k), _), w)) => Some((*k, *w)),
            _ => None,
        };

        // It is called as C calls, with its arguments in registers, and with no more stack than is allowed.
        let c_calls = f.argregs.is_none() && f.retreg.is_none() && f.keeps.is_none() && f.keeps_vec.is_none();
        let in_registers = f.args.len() <= if arm { 8 } else { 6 };
        let stack = f.scale.is_none() && p.stack.constant().is_some_and(|n| Int::from(f.stack) <= n);
        // It asks for nothing of the caller but what C and Accord ask for, and the contract requires. An array begins at a multiple of the size
        // of its elements, and has no byte in common with one that may change, unless the two may have.
        let may_share = |j: usize, k: usize| p.shared.iter().any(|&(a, b, _)| (a, b) == (j, k) || (b, a) == (j, k));
        let asks = f.asks.iter().all(|s| self.asked(&known, f, s))
            && f.aligns.iter().all(|(x, a)| array(x).is_some_and(|(_, w)| *a == Int::from(w)))
            && f.disjoint.iter().all(|(x, y, g)| match (array(x), array(y)) {
                (Some((j, _)), Some((k, _))) => j != k && *g == Int::from(1) && (p.may_change.contains(&j) || p.may_change.contains(&k)) && !may_share(j, k),
                _ => false,
            })
            // And it lets two arrays have bytes in common where the contract does: one that may change, and one that is only read.
            && p.shared.iter().all(|(j, k, any)| f.shared.iter().any(|(x, y, how)| match (array(x), array(y)) {
                (Some((a, _)), Some((b, _))) => any == how && p.may_change.contains(&a) && !p.may_change.contains(&b) && ((a, b) == (*j, *k) || (b, a) == (*j, *k)),
                _ => false,
            }));
        let asks_no_more = c_calls && in_registers && stack && asks && f.places.is_empty() && self.reveals(&known, f);

        // What was required is still so when it has returned, if `where` gives nothing that may have changed.
        let given = if before == after { known.given.clone() } else { Vec::new() };
        let known = Known { returns: p.returns.as_ref(), here: &after, given, ..known.clone() };
        // The result has a name of its own, and is there as a number of at least 32 bits. Of fewer, it has to be promised that it fits.
        let name = f.result.clone().or_else(|| f.returns.as_ref().map(|_| "result".to_string()));
        let means = match p.returns {
            Some(Kind::Unsigned(8)) => Some(Means::number(leaf(Returned))),
            Some(Kind::Unsigned(w)) => Some(Low(leaf(Returned), w.max(4))),
            Some(Kind::Signed(w)) => Some(Signed(leaf(Returned), w.max(4))),
            Some(Kind::Bool) => Some(Flag(leaf(Returned))),
            _ => None,
        };
        let own = name.as_ref().is_none_or(|x| !known.names.contains_key(x));
        let result = name.zip(means);
        let is_result = |s: &SExpr| result.as_ref().is_some_and(|(x, _)| *s == s_name(x));
        let more = |s: &SExpr, up: usize| match parts(s) {
            ("bin", [o, x, m]) => is(o, "+64") && is_num(m, up) && is_result(x),
            _ => up == 0 && is_result(s),
        };
        // Is it promised that `up` more than the result is less than `n`, in 32 bits?
        let low = |s: &SExpr, up: usize| matches!(parts(s), ("bin", [o, x, m]) if is(o, "%") && is_num(m, 1 << 32) && more(x, up));
        let below = |up: usize, n: usize| f.post_facts.iter().any(|s| matches!(parts(s), ("bin", [o, x, m]) if is(o, "<") && is_num(m, n) && low(x, up)));
        let there = match p.returns {
            None => true,
            Some(Kind::Unsigned(w) | Kind::Signed(w)) if w >= 4 => true,
            Some(Kind::Unsigned(w)) => below(0, 1 << (8 * w)),
            Some(Kind::Signed(w)) => w > 0 && below(1 << (8 * w - 1), 1 << (8 * w)),
            Some(Kind::Bool) => below(0, 2),
            _ => false,
        };
        match p.ensures.iter().position(|e| !self.follows(&known, &result, f, 8, &e.settled(&changed))) {
            None if asks_no_more && own && there => Ok(()),
            missing => Err(missing),
        }
    }
}

/// What an `ensures` says of an array of numbers of `w` bytes, from byte `from` on, where it does so one by one: number `v` of them is `b`, for each
/// `v` from `lo` on and before `hi`.
fn things<'s>(w: usize, from: &SExpr, value: &'s SExpr) -> Option<(&'s SExpr, &'s SExpr, &'s SExpr, &'s SExpr)> {
    let list = match parts(value) {
        ("call", [f, m, list]) if is(f, "le_bytes") && is_num(m, w) => list,
        _ if w == 1 => value,
        _ => return None,
    };
    match parts(list) {
        ("each", [b, v, lo, hi]) if *from == s_times(w, lo.clone()) => Some((v, b, lo, hi)),
        _ => None,
    }
}

/// Is `s` true where all of these are, and has each side of it a value?
fn owed(known: &Known, f: &FnDecl, facts: &[Expr], s: &SExpr) -> bool {
    let ("bin", [o, a, b]) = parts(s) else { return false };
    let owed = |s| owed(known, f, facts, s);
    facts.iter().any(|e| owes(known, f, e, s)) || is(o, "&&") && owed(a) && owed(b) || is(o, "||") && (owed(a) || owed(b))
}

/// The same where this one is true.
fn owes(known: &Known, f: &FnDecl, e: &Expr, s: &SExpr) -> bool {
    let ("bin", [o, a, b]) = parts(s) else { return false };
    // `a != b` is there as `a < b || b < a`
    let unequal = match (parts(a), parts(b)) {
        (("bin", [p, x, y]), ("bin", [q, v, w])) if is(o, "||") && is(p, "<") && is(q, "<") && x == w && y == v => Some(("!=", x, y)),
        _ => None,
    };
    let compared = match (e.view(), unequal.or_else(|| comparison(s, true))) {
        ((Op(o), [x, y]), Some((p, a, b))) => *o == p && has_value(f, a) && has_value(f, b) && known.level(DEPTH, (x, y), (a, b)),
        _ => false,
    };
    // a flag is 1 where that is true
    let flag = |e: &Expr, v: usize| {
        let passes = |n: Int| compared_to(o.as_atom().unwrap_or(""), &Int::from(v), &n, true);
        known.flag(a) == Some(e) && has_value(f, a) && num(b).is_some_and(passes)
    };
    compared || flag(e, 1) || matches!(e.view(), (Op("not"), [e]) if flag(e, 0))
}

/// Has this a value whatever the numbers are that are passed?
fn has_value(f: &FnDecl, s: &SExpr) -> bool {
    match parts(s) {
        ("num", _) => true,
        ("name", [x]) => f.args.iter().any(|a| is(x, &a.name) && a.kind == ArgKind::Number),
        ("bin", [o, a, b]) => {
            let any = |signs: &[&str]| signs.iter().any(|sign| is(o, sign));
            has_value(f, a) && (any(&["+", "*", "+64"]) && has_value(f, b) || any(&["%", "/"]) && num(b).is_some_and(|m| m > Int::from(0)))
        }
        _ => false,
    }
}
