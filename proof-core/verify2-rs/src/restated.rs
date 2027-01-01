//! Does a restated contract promise all that a contract of Accord 1 promises, and ask for no more?
//!
//! An expression of the restated contract is called `s` here, and one of Accord 1 `e`; `Known` has what the names in `s` stand for. Two numbers
//! are compared form by form (`number`). A test is taken apart into the cases in which it has a value, each with the facts that are so in it
//! (`cases`), and from those it is found whether `e` is true (`shows`). Where a form is not known, the answer is no. Of the same comparison in
//! `proof-core/Accord1Same.lean` it is proved that a yes is right.

use crate::accord1::{leaf, Chosen, Definition, Expr, Is::*, Kind};
use crate::accord_read::{s_bin, s_call, s_name, s_num};
use crate::arith::Int;
use crate::expr::is_native;
use crate::lists::parts;
use crate::parser::{ArgKind, DefDecl, FnDecl, SExpr};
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

    /// A definition's expression with these in the places of its parameters. Only forms that definitions of the words of a cipher need.
    fn put(&self, args: &[Expr]) -> Option<Expr> {
        match &self.0 {
            Param(k) => args.get(*k).cloned(),
            Num(_) | Truth(_) | Op(_) | If | Len | Index => Some(Expr(self.0.clone(), self.1.iter().map(|e| e.put(args)).collect::<Option<_>>()?)),
            _ => None,
        }
    }

    /// A parameter that may not change is what it was: `p1` and `old p1` are one value, and it is written `old p1` here.
    fn settled(&self, may_change: &[usize]) -> Expr {
        match self.0 {
            Param(k) if !may_change.contains(&k) => leaf(Old(k)),
            _ => Expr(self.0.clone(), self.1.iter().map(|e| e.settled(may_change)).collect()),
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

/// The comparison that a test is, by `<`, `<=`, `=` or `!=`, and the two that are compared; or where the test is false, the one that is true then.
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
fn joined(one: Vec<Vec<Fact>>, other: &[Vec<Fact>]) -> Vec<Vec<Fact>> {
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
    Array(Expr, usize), // this array, as its bytes: so many for each element
    Value(Expr),        // this number
    Low(Expr, usize),   // a number whose lowest bytes, so many, are this one
    Flag(Expr),         // a number whose lowest byte is 1 where this is true, and 0 where it is false
    Bit(Expr),          // 1 where this is true, and 0 where it is false
    Above(Expr),        // the number above this one
    Other,              // nothing that is known here
}
use Means::*;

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
    names: HashMap<String, Means>,
    given: Vec<Expr>, // what is true
    vars: usize,      // how many variables there are
    old: bool,        // is there an `old`? (Inside of a definition there is none.)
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
            if let Array(e, _) | Value(e) | Low(e, _) | Flag(e) | Bit(e) | Above(e) = means {
                if !e.fixed(0) {
                    *means = Other;
                }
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

    /// If this is an array of numbers without a sign: how many, where its kind says that, and of how many bytes each.
    fn array(&self, e: &Expr) -> Option<(Option<usize>, usize)> {
        let (Param(k) | Old(k)) = e.0 else { return None };
        match self.takes.get(k) {
            Some(Kind::List(n, of)) if self.old || e.0 == Param(k) => match **of {
                Kind::Unsigned(w) => Some((*n, w)),
                _ => None,
            },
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
            Some(Kind::Unsigned(_)) => Some(Sure::Number),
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

    /// **Is the value of `s`, where it has one, the number that `e` is?**
    fn number(&self, depth: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let same = |e: &Expr, s: &SExpr| self.number(depth, e, s);
        let found = match (parts(s), e.view()) {
            (("num", _), (Len, [a])) => matches!(self.array(a), Some((Some(n), _)) if is_num(s, n)),
            (("num", _), _) => e.constant().is_some_and(|n| num(s) == Some(n)),
            (("name", _), _) => self.means(s) == Some(&Value(e.clone())),
            (("bin", [o, a, b]), made) => match (o.as_atom().unwrap_or(""), self.means(a), made) {
                ("%", Some(Low(low, w)), _) if low == e => num(b) == Some(power(8 * w)),
                ("-", Some(Above(less)), _) if less == e => is_num(b, 1),
                (">>>32", _, (Op("+"), [Expr(Op("mod"), up), Expr(Op("div"), down)])) => self.turned(depth, up, down, a, b),
                // a word divided by 2**k is there as that word moved to the right
                (">>32", _, (Op("div"), [x, p])) => {
                    num(b).and_then(|k| k.to_usize()).is_some_and(|k| k < 32 && p.constant() == Some(power(k))) && same(x, a)
                }
                (o, _, (Op(p), [x, y])) => {
                    let signs = [("+", "+"), ("-", "-"), ("*", "*"), ("div", "/"), ("mod", "%"), ("xor", "^"), ("bitand", "&"), ("bitor", "|")];
                    signs.contains(&(*p, o)) && same(x, a) && same(y, b)
                }
                _ => false,
            },
            // a choice: each case of the test shows which of the two it is
            (("ifx", [test, x, y]), (If, [c, a, b])) => {
                few(test)
                    && [(true, x), (false, y)].into_iter().all(|(v, x)| {
                        cases(test, v).iter().all(|facts| self.shows(depth, facts, true, c) && same(a, x) || self.shows(depth, facts, false, c) && same(b, x))
                    })
            }
            // an element of an array, which the restated contract has as its bytes
            (("index", [x, i]), (Index, [a, j])) => self.means(x) == Some(&Array(a.clone(), 1)) && same(j, i),
            (("call", [f, x, i]), (Index, [a, j])) => [(2, ".u16"), (4, ".u32"), (8, ".u64")].iter().any(|&(w, view)| {
                let first_byte = match parts(i) {
                    ("num", _) => j.constant().is_some_and(|j| num(i) == Some(j * w)),
                    ("bin", [o, n, i]) => is(o, "*") && is_num(n, w) && same(j, i),
                    _ => false,
                };
                is(f, view) && self.means(x) == Some(&Array(a.clone(), w)) && first_byte
            }),
            // and how many there are of one byte each
            (("call", [f, x]), (Len, [a])) => is(f, "len") && self.means(x) == Some(&Array(a.clone(), 1)),
            _ => false,
        };
        found
            || self.unfolded(depth, e, s)
            || match e.view() {
                (Here(k), _) => self.here.get(*k).is_some_and(|e| self.closed().number(depth, e, s)),
                (Use(k), args) => self.inside(depth, *k, args, s).is_some_and(|(inside, e, s)| inside.number(depth, e, s)),
                _ => false,
            }
    }

    /// A 32-bit word turned right by `k`: `up` is `(x * 2**(32 - k)) mod 2**32`, and `down` is `x div 2**k`.
    fn turned(&self, depth: usize, up: &[Expr], down: &[Expr], word: &SExpr, k: &SExpr) -> bool {
        let ([Expr(Op("*"), from), all], [y, low], ("bin", [o, a, m]), Some(k)) = (up, down, parts(word), num(k).and_then(|k| k.to_usize())) else { return false };
        let [x, high] = &from[..] else { return false };
        0 < k && k < 32
            && is(o, "%")
            && num(m) == Some(power(32))
            && (all.constant(), high.constant(), low.constant()) == (Some(power(32)), Some(power(32 - k)), Some(power(k)))
            && x == y
            && self.fits(depth, 4, x)
            && self.number(depth, x, a)
    }

    /// Is this, where it has a value, a number of `w` bytes?
    fn fits(&self, depth: usize, w: usize, e: &Expr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let fits = |e: &Expr| self.fits(depth, w, e);
        e.constant().is_some_and(|n| n < power(8 * w))
            || self.bytes_of(e).is_some_and(|u| u <= w)
            || match e.view() {
                (Op("mod"), [_, m]) => m.constant().is_some_and(|m| Int::from(0) < m && m <= power(8 * w)),
                (Op("xor" | "bitand" | "bitor"), [a, b]) | (If, [_, a, b]) => fits(a) && fits(b),
                // a word of 32 bits that is turned: `(x * 2**n) mod 2**32 + x div 2**(32 - n)`
                (Op("+"), [Expr(Op("mod"), up), Expr(Op("div"), down)]) => {
                    let ([Expr(Op("*"), from), all], [y, low]) = (&up[..], &down[..]) else { return false };
                    let ([x, high], Some(low)) = (&from[..], low.constant()) else { return false };
                    w == 4 && x == y && fits(x) && all.constant() == Some(power(32)) && high.constant().is_some_and(|high| high * low == power(32))
                }
                (Here(k), _) => self.here.get(*k).is_some_and(|e| self.closed().fits(depth, w, e)),
                (Use(k), args) => self.definitions.get(*k).and_then(|d| d.body.put(args)).is_some_and(|e| fits(&e)),
                _ => false,
            }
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
                    _ => false,
                })
                && d.body.put(args).is_some_and(|b| self.number(depth, &b, s))
        })
    }

    /// Where definition `k`, applied to `args`, is a definition `s` there too: what is known inside of the two, and their bodies.
    fn inside(&self, depth: usize, k: usize, args: &[Expr], s: &SExpr) -> Option<(Known<'a>, &'a Expr, &'a SExpr)> {
        let (f, given) = s.definition_use().filter(|(f, _)| !is_native(f))?;
        let (d, o) = (self.definitions.get(k)?, self.restated.get(f)?);
        if !(d.params.len() == args.len() && o.params.len() == args.len() && given.len() == args.len()) || !d.requires.iter().all(|r| r.put(args).is_some_and(|r| r.is_met())) {
            return None;
        }
        let mut names = HashMap::new();
        for (j, ((kind, a), (x, s))) in d.params.iter().zip(args).zip(o.params.iter().zip(given)).enumerate() {
            let there = leaf(Param(j));
            let means = match kind {
                Kind::Bool if self.is_bit(depth, a, s) => Bit(there),
                Kind::Int if self.number(depth, a, s) => Value(there),
                Kind::Unsigned(w) if self.number(depth, a, s) && self.fits(depth, *w, a) => Value(there),
                Kind::List(n, of) => match (self.means(s)?, self.array(a)?) {
                    (Array(b, w), (m, u)) if a == b && (n.is_none() || *n == m) && **of == Kind::Unsigned(u) => Array(there, *w),
                    _ => return None,
                },
                _ => return None,
            };
            names.insert(x.clone(), means);
        }
        let known = Known { takes: &d.params, returns: None, here: &d.names, names, given: Vec::new(), vars: 0, old: false, ..*self };
        (known.names.len() == args.len()).then_some((known, &d.body, &o.body))
    }

    // --- Tests ---

    /// Has `e` the value `yes` where the test `s` has the value `t`?
    fn told(&self, depth: usize, yes: bool, e: &Expr, (s, t): &Fact) -> bool {
        let same = |x: &Expr, a: &SExpr| self.number(depth, x, a);
        let compared = match (e.view(), comparison(s, *t == yes)) {
            ((Op(o), [x, y]), Some((p, a, b))) => *o == p && (same(x, a) && same(y, b) || ["=", "!="].contains(&p) && same(x, b) && same(y, a)),
            _ => false,
        };
        // what is below another is not equal to it
        let apart = match (e.view(), comparison(s, *t)) {
            ((Op("="), [x, y]), Some(("<", a, b))) => !yes && (same(x, a) && same(y, b) || same(x, b) && same(y, a)),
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
                _ => match simple.iter().find(|e| self.number(depth, e, s)) {
                    Some(e) => Value(e.clone()),
                    None => Bit(simple.iter().find(|e| self.is_bit(depth, e, s))?.clone()),
                },
            };
            names.insert(p.clone(), means);
        }
        (params.len() == args.len() && names.len() == params.len()).then_some(names)
    }

    /// `every v in lo ..< hi has body` (`all`), or `some v …`, against a definition `f` that goes through the numbers from the last one down, or
    /// from the first one up: it is 1 where that holds, and 0 where it does not or where there is no such place in an array. With `yes`, that
    /// holds where the definition is 1; else it does not hold where the definition is 0.
    fn ranged(&self, depth: usize, yes: bool, all: bool, (lo, hi): (&Expr, &Expr), body: &Expr, f: &str, args: &[SExpr]) -> bool {
        let Some(d) = self.restated.get(f).filter(|_| !is_native(f)) else { return false };
        let (Some((n, params)), Some((start, args))) = (d.params.split_last(), args.split_last()) else { return false };
        let Some(names) = self.bindings(depth, params, args) else { return false };
        let ("ifx", [end, first, rest]) = parts(&d.body) else { return false };
        let ("bin", [o, x, y]) = parts(end) else { return false };
        let down = *x == s_name(n);
        let (count, bound) = if down { (x, y) } else { (y, x) };
        let (from, to) = if down { (hi, lo) } else { (lo, hi) };
        let mut one = Known { names, ..self.clone() };
        let as_said = is(o, "<=") && *count == s_name(n) && is_num(first, usize::from(all)) && few(rest);
        if one.names.contains_key(n) || !as_said || !self.number(depth, from, start) || !one.number(depth, to, bound) {
            return false;
        }

        let this = leaf(Var(self.vars));
        one.names.insert(n.clone(), if down { Above(this.clone()) } else { Value(this.clone()) });
        one.vars += 1;
        let within = [(lo, op("<=", lo, &this)), (hi, op("<", &this, hi))];
        let one = one.and(within.into_iter().filter(|(bound, _)| bound.fixed(self.vars)).map(|(_, e)| e).collect());
        let next = s_bin(if down { "-" } else { "+" }, s_name(n), s_num(1));
        let again = s_call(f, params.iter().map(|p| s_name(p)).chain([next]).collect());
        // Each end is 0, 1, or what it is of the others. Where that settles it, it is known of this one.
        ends(rest).iter().all(|(facts, end)| {
            let here = || one.shows(depth, facts, yes, body);
            if *end == again {
                yes != all || here()
            } else if is_num(end, usize::from(yes)) {
                yes != all && here() || one.given.iter().any(|g| one.shows(depth, facts, false, g))
            } else {
                is_num(end, usize::from(!yes))
            }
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

    /// Is this true wherever all these assertions hold? It is found in each case of one of them, with what is so by those that have one case.
    fn promised(&self, e: &Expr, assertions: &[SExpr]) -> bool {
        let taken_apart: Vec<_> = assertions.iter().filter(|s| few(s)).map(|s| cases(s, true)).collect();
        let together: Vec<Fact> = taken_apart.iter().filter(|cases| cases.len() == 1).flat_map(|cases| cases[0].clone()).collect();
        taken_apart.iter().any(|cases| cases.iter().all(|facts| self.shows(DEPTH, &[&facts[..], &together].concat(), true, e)))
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
                range[0] == number(0) && range[1].constant() == Some(Int::from(n)) && self.number(DEPTH, body, s)
            }
            ((Param(_) | Old(_), _), _) => self.array(e) == Some((Some(n), w)) && self.number(DEPTH, &element(e, 0), s),
            _ => false,
        }
    }

    /// Is `s` the list `e` of `n` numbers, made one by one, or written out?
    fn items(&self, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        match (e.view(), parts(s)) {
            (_, ("each", [x, v, lo, hi])) => {
                let means_this = |m: &Means| !matches!(m, Array(e, _) | Value(e) | Low(e, _) | Flag(e) | Bit(e) | Above(e) if !e.fixed(0));
                let inside = Known { vars: 1, ..self.with(v, Value(leaf(Var(0)))) };
                is_num(lo, 0) && is_num(hi, n) && self.vars == 0 && self.names.values().all(means_this) && inside.element(8, n, w, e, x)
            }
            ((List, es), ("list", ss)) => es.len() == n && ss.len() == n && es.iter().zip(ss).all(|(e, s)| self.number(DEPTH, e, s)),
            _ => false,
        }
    }

    /// Are the bytes that `s` is those of the `n` elements of the list `e`, `w` for each?
    fn bytes(&self, depth: usize, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        match (e.view(), parts(s)) {
            ((Here(k), _), _) => self.here.get(*k).is_some_and(|e| self.closed().bytes(depth, n, w, e, s)),
            // a name that a `let` gives is one that `where` gives
            (_, ("let", [x, d, rest])) => match (0..self.here.len()).find(|k| self.closed().number(DEPTH, &self.here[*k], d)) {
                Some(k) => self.with(x, Value(leaf(Here(k)))).bytes(depth, n, w, e, rest),
                None => false,
            },
            ((Use(k), args), ("call", _)) => self.inside(DEPTH, *k, args, s).is_some_and(|(inside, e, s)| inside.bytes(depth, n, w, e, s)),
            (_, ("name", _)) => self.means(s) == Some(&Array(e.clone(), w)) && self.array(e) == Some((Some(n), w)),
            _ if w == 1 => self.items(n, w, e, s),
            (_, ("call", [f, m, l])) => is(f, "le_bytes") && is_num(m, w) && self.items(n, w, e, l),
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
            let (a, changes, old) = (args.next()?, self.contract.may_change.contains(&k), leaf(Old(k)));
            let means = match (kind, &a.kind) {
                (Kind::List(None, of), ArgKind::Bytes(length)) if **of == Kind::Unsigned(1) && !changes => {
                    args.next().filter(|l| l.name == *length && l.kind == ArgKind::Number)?;
                    names.insert(length.clone(), Value(len(&old)));
                    Array(old, 1)
                }
                (Kind::List(Some(n), of), ArgKind::BytesConst(m) | ArgKind::Inout(m)) => match **of {
                    Kind::Unsigned(w) if *n > 0 && n.checked_mul(w) == Some(*m) && changes == matches!(a.kind, ArgKind::Inout(_)) => Array(old, w),
                    _ => return None,
                },
                (Kind::Unsigned(8), ArgKind::Number) => Value(old),
                (Kind::Unsigned(w), ArgKind::Number) => Low(old, *w),
                (Kind::Bool, ArgKind::Number) => Flag(old),
                _ => return None,
            };
            names.insert(a.name.clone(), means);
        }
        // every argument has a name of its own
        (args.next().is_none() && names.len() == f.args.len() && !names.contains_key("result")).then_some(names)
    }

    /// Does this hold of whatever a caller passes who keeps to what the contract requires? It may say that a flag is 0 or 1, which C sees to.
    fn asked(&self, known: &Known, f: &FnDecl, s: &SExpr) -> bool {
        let flag = matches!(parts(s), ("bin", [o, low, one]) if is(o, "<=") && is_num(one, 1) && known.flag(low).is_some());
        let same = |x: &Expr, a: &SExpr| has_value(f, a) && known.number(DEPTH, x, a);
        flag || known.given.iter().any(|e| match (e.view(), comparison(s, true)) {
            ((Op(o), [x, y]), Some((p, a, b))) => {
                // (what is above a number is not below 0)
                let less = match (y.view(), parts(b)) {
                    ((Op("-"), [y, z]), ("bin", [minus, b, d])) => is(minus, "-") && (p == "<" || p == "<=") && same(y, b) && same(z, d),
                    _ => false,
                };
                *o == p && same(x, a) && (less || same(y, b))
            }
            _ => false,
        })
    }

    /// May the trace depend on no more there than here? What is not named there is named here, and each value that is named there is that of
    /// something named here.
    fn reveals(&self, known: &Known, f: &FnDecl) -> bool {
        let Some(shown) = &self.contract.may_reveal else { return true };
        let named = known.names.iter().all(|(x, means)| {
            f.hidden.contains(x)
                || match means {
                    Array(Expr(Old(k), _), _) | Value(Expr(Old(k), _)) => shown.contains(&leaf(Param(*k))),
                    Value(Expr(Len, _)) => true, // (the length of an array may show)
                    _ => false,
                }
        });
        let is_shown = |s: &SExpr| {
            let same = |e: &Expr| known.number(DEPTH, e, s) || known.flag(s) == Some(e);
            has_value(f, s) && shown.iter().any(|e| same(&e.settled(&[])))
        };
        named && f.trace_exprs.iter().all(is_shown)
    }

    /// Does this promise follow from those that are there? `result`: the same as is known, and the name of the result.
    fn follows(&self, known: &Known, result: &Known, f: &FnDecl, depth: usize, e: &Expr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let follows = |e: &Expr| self.follows(known, result, f, depth, e);
        let truth = || leaf(Truth(true));
        let equation = |y: Expr| self.contract.returns == Some(Kind::Unsigned(8)) && f.returns.as_ref().is_some_and(|s| known.gives(&y, s));
        result.promised(e, &f.post_facts)
            || e.result().is_some_and(equation)
            || match e.view() {
                (If, [c, a, b]) if *a != truth() && *b != truth() => {
                    follows(&Expr(If, vec![c.clone(), a.clone(), truth()])) && follows(&Expr(If, vec![c.clone(), truth(), b.clone()]))
                }
                (Op("and"), [a, b]) => follows(a) && follows(b),
                (Here(k), _) => result.here.get(*k).is_some_and(follows),
                (Op("="), [x, y]) => self.written(known, f, x, y) || self.written(known, f, y, x),
                (Through("every"), [a @ Expr(Param(_), _), body]) => follows(&through("every", &number(0), &len(a), body.at(0, a))),
                // of each element of an array that may change
                (Through("every"), [Expr(Op("..<"), range), Expr(Op("="), two)]) if range[0] == number(0) => match two[0].view() {
                    (Index, [a @ Expr(Param(k), _), i]) if *i == leaf(Var(0)) => match known.array(&leaf(Old(*k))) {
                        Some((Some(n), _)) => {
                            let whole = range[1] == len(a) || range[1].constant() == Some(Int::from(n));
                            whole && self.written(known, f, a, &through("list", &number(0), &number(n), two[1].clone()))
                        }
                        _ => false,
                    },
                    _ => false,
                },
                _ => false,
            }
    }

    /// Is `x` an array that may change, and are its bytes there those of `y`?
    fn written(&self, known: &Known, f: &FnDecl, x: &Expr, y: &Expr) -> bool {
        let Param(k) = x.0 else { return false };
        let array = known.names.iter().find(|(_, m)| matches!(m, Array(Expr(Old(j), _), _) if *j == k));
        match (known.array(&leaf(Old(k))), array) {
            (Some((Some(n), w)), Some((array, _))) if self.contract.may_change.contains(&k) => {
                f.ensures.iter().any(|(run, lo, hi, value)| run == array && is_num(lo, 0) && is_num(hi, n * w) && known.bytes(DEPTH, n, w, y, value))
            }
            _ => false,
        }
    }

    /// **Does the contract `f`, whose definitions are `restated`, promise all that this one promises, and ask for no more?** If a promise is
    /// missing there, the error is the number of the first one.
    pub fn is_restated(&self, arm: bool, f: &FnDecl, restated: &HashMap<String, DefDecl>) -> Result<(), Option<usize>> {
        let p = &self.contract;
        let names = self.arguments(f).ok_or(None)?;
        // When it is called, a parameter and its `old` are one value, and what is required is true.
        let settled = |es: &[Expr], may_change: &[usize]| es.iter().map(|e| e.settled(may_change)).collect::<Vec<_>>();
        let (before, after) = (settled(&p.names, &[]), settled(&p.names, &p.may_change));
        let mut given = settled(&p.requires, &[]);
        given.retain(|e| e.fixed(0));
        let known = Known { definitions: &self.definitions, restated, takes: &p.takes, returns: None, here: &before, names, given, vars: 0, old: true };
        let array = |x: &String| match known.names.get(x) {
            Some(Array(Expr(Old(k), _), w)) => Some((*k, *w)),
            _ => None,
        };

        // It is called as C calls, with its arguments in registers, and with no more stack than is allowed.
        let c_calls = f.argregs.is_none() && f.retreg.is_none() && f.keeps.is_none() && f.keeps_vec.is_none();
        let in_registers = f.args.len() <= if arm { 8 } else { 6 };
        let stack = f.scale.is_none() && p.stack.constant().is_some_and(|n| Int::from(f.stack) <= n);
        // It asks for nothing of the caller but what C and Accord ask for, and the contract requires. An array begins at a multiple of the size
        // of its elements, and has no byte in common with one that may change.
        let asks = f.asks.iter().all(|s| self.asked(&known, f, s))
            && f.aligns.iter().all(|(x, a)| array(x).is_some_and(|(_, w)| *a == Int::from(w)))
            && f.disjoint.iter().all(|(x, y, g)| match (array(x), array(y)) {
                (Some((j, _)), Some((k, _))) => j != k && *g == Int::from(1) && (p.may_change.contains(&j) || p.may_change.contains(&k)),
                _ => false,
            });
        let asks_no_more = c_calls && in_registers && stack && asks && f.places.is_empty() && self.reveals(&known, f);

        // What was required is still so when it has returned, if `where` gives nothing that may have changed.
        let given = if before == after { known.given.clone() } else { Vec::new() };
        let known = Known { returns: p.returns.as_ref(), here: &after, given, ..known.clone() };
        // The result has a name of its own. A flag has to be 0 or 1.
        let mut result = known.clone();
        let name = f.result.clone().or_else(|| f.returns.as_ref().map(|_| "result".to_string()));
        let means = match p.returns {
            Some(Kind::Unsigned(8)) => Some(Value(leaf(Returned))),
            Some(Kind::Unsigned(w)) => Some(Low(leaf(Returned), w)),
            Some(Kind::Bool) => Some(Flag(leaf(Returned))),
            _ => None,
        };
        let own = name.as_ref().is_none_or(|x| !known.names.contains_key(x));
        result.names.extend(name.zip(means));
        let is_truth = |s: &SExpr| matches!(parts(s), ("bin", [o, low, one]) if is(o, "<=") && is_num(one, 1) && result.flag(low) == Some(&leaf(Returned)));
        let there = match p.returns {
            None | Some(Kind::Unsigned(_) | Kind::Signed(_)) => true,
            Some(Kind::Bool) => f.post_facts.iter().any(is_truth),
            _ => false,
        };
        match p.ensures.iter().position(|e| !self.follows(&known, &result, f, 8, &e.settled(&p.may_change))) {
            None if asks_no_more && own && there => Ok(()),
            missing => Err(missing),
        }
    }
}

/// Has this a value whatever the numbers are that are passed?
fn has_value(f: &FnDecl, s: &SExpr) -> bool {
    match parts(s) {
        ("num", _) => true,
        ("name", [x]) => f.args.iter().any(|a| is(x, &a.name) && a.kind == ArgKind::Number),
        ("bin", [o, a, b]) => has_value(f, a) && ((is(o, "+") || is(o, "*")) && has_value(f, b) || is(o, "%") && num(b).is_some_and(|m| m > Int::from(0))),
        _ => false,
    }
}
