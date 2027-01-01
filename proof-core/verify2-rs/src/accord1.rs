//! Contracts of Accord 1, the language of `paper/ACCORD-LANGUAGE.pdf`.
//!
//! A file has the canonical text of its contract, and after it, each behind an empty line, the texts of the definitions that it uses. A
//! contract names a definition by the hash of its text, and a text is read only under its own hash. So it does not matter who put it there.
//!
//! The proof in the file is about a contract in the terms of this verifier, the restated contract, which the proof brings with it.
//! `Chosen::is_restated` finds whether that one promises all that the chosen contract promises, and asks for no more. Where it does not know a
//! form, the answer is no. Of the same comparison in `proof-core/Accord1Same.lean` it is proved that a yes is right.

use crate::accord_read::{s_bin, s_call, s_name, s_num};
use crate::arith::Int;
use crate::blake3::contract_id;
use crate::expr::is_native;
use crate::lists::parts;
use crate::parser::{ArgKind, DefDecl, FnDecl, SExpr};
use num_traits::ToPrimitive;
use std::collections::HashMap;

type Res<T> = Result<T, String>;

fn no<T>(why: impl std::fmt::Display) -> Res<T> {
    Err(format!("contract: {why}"))
}

/// What an expression is. Its parts stand beside it.
#[derive(Clone, Debug, PartialEq)]
enum Is {
    Num(Int),
    Truth(bool),
    Param(usize),          // `p0`
    Old(usize),            // `old p0`
    Returned,              // `r`
    Var(usize),            // `v0`, of a word that goes through a list
    Here(usize),           // a name that `where` gives
    Op(&'static str),      // of two parts; `not` and `-` of one
    If,
    Through(&'static str), // a list, and what is said of each element
    Len,
    Index,
    Part(String),
    List,
    Record(Vec<String>),
    Use(usize),            // a definition, and what it is applied to
}
use Is::*;

#[derive(Clone, Debug, PartialEq)]
struct Expr(Is, Vec<Expr>);

const OPERATORS: [&str; 17] = ["+", "-", "*", "div", "mod", "**", "xor", "bitand", "bitor", "++", "..<", "=", "!=", "<", "<=", "and", "or"];

#[derive(Clone, Debug, PartialEq)]
enum Kind {
    Int,
    Bool,
    Unsigned(usize), // so many bytes
    Signed(usize),
    List(Option<usize>, Box<Kind>),
}

struct Definition {
    params: Vec<Kind>,
    body: Expr,
    names: Vec<Expr>, // what `where` gives
    requires: Vec<Expr>,
}

struct Procedure {
    takes: Vec<Kind>,
    returns: Option<Kind>,
    requires: Vec<Expr>,
    may_change: Vec<usize>,
    may_reveal: Option<Vec<Expr>>, // None: everything
    stack: Expr,
    needs: Vec<String>,
    ensures: Vec<Expr>,
    names: Vec<Expr>,
}

// --- Reading ---

fn leaf(is: Is) -> Expr {
    Expr(is, Vec::new())
}

fn number(w: &str) -> Option<Int> {
    let digits = !w.is_empty() && w.bytes().all(|b| b.is_ascii_digit());
    if digits && (w == "0" || !w.starts_with('0')) { w.parse().ok() } else { None }
}

/// `p3`, `v0`: the number after the letter.
fn after(letter: char, w: &str) -> Option<usize> {
    number(w.strip_prefix(letter)?)?.to_usize()
}

/// The words of a line that are not read yet, and what they may name.
#[derive(Clone, Copy)]
struct Words<'a> {
    left: &'a [&'a str],
    definitions: &'a [String], // the hashes of the texts that came with the contract
    here: &'a [&'a str],       // those of the `where` lines
    own: Option<usize>,        // in a definition: its place among them
}

impl<'a> Words<'a> {
    fn next(&mut self) -> Res<&'a str> {
        let Some((&w, left)) = self.left.split_first() else { return no("a line that ends too early") };
        self.left = left;
        Ok(w)
    }

    fn opt(&mut self, w: &str) -> bool {
        let there = self.left.first() == Some(&w);
        self.left = &self.left[usize::from(there)..];
        there
    }

    fn eat(&mut self, w: &str) -> Res<()> {
        if self.opt(w) { Ok(()) } else { no(format!("`{w}` expected, and `{}` found", self.left.first().unwrap_or(&""))) }
    }

    /// All of `line`, as `read` reads it.
    fn whole<T>(self, line: &'a [&'a str], read: impl Fn(&mut Self) -> Res<T>) -> Res<T> {
        let mut words = Words { left: line, ..self };
        let out = read(&mut words)?;
        match words.left.first() {
            None => Ok(out),
            Some(w) => no(format!("`{w}` after the end of a clause")),
        }
    }

    fn value(self, line: &'a [&'a str]) -> Res<Expr> {
        self.whole(line, |w| w.expr(0))
    }

    /// An expression inside of `depth` words that go through a list.
    fn expr(&mut self, depth: usize) -> Res<Expr> {
        let w = self.next()?;
        let mut e = match w {
            "(" => {
                let e = self.bracketed(depth)?;
                self.eat(")")?;
                e
            }
            "[" => Expr(List, self.items(depth, "]")?),
            "{" => {
                let (mut names, mut values) = (Vec::new(), Vec::new());
                loop {
                    names.push(self.next()?.to_string());
                    self.eat("=")?;
                    values.push(self.expr(depth)?);
                    if !self.opt(",") {
                        break;
                    }
                }
                self.eat("}")?;
                Expr(Record(names), values)
            }
            "true" | "false" => leaf(Truth(w == "true")),
            "r" => leaf(Returned),
            "len" => {
                self.eat("(")?;
                let a = self.expr(depth)?;
                self.eat(")")?;
                Expr(Len, vec![a])
            }
            "old" => match after('p', self.next()?) {
                Some(k) => leaf(Old(k)),
                None => return no("`old` before what is no parameter"),
            },
            _ => self.named(w, depth)?,
        };
        loop {
            if self.opt("[") {
                let i = self.expr(depth)?;
                self.eat("]")?;
                e = Expr(Index, vec![e, i]);
            } else if self.opt(".") {
                e = Expr(Part(self.next()?.to_string()), vec![e]);
            } else {
                return Ok(e);
            }
        }
    }

    /// What stands between `(` and `)`.
    fn bracketed(&mut self, depth: usize) -> Res<Expr> {
        if self.opt("if") {
            let c = self.expr(depth)?;
            self.eat("then")?;
            let a = self.expr(depth)?;
            self.eat("else")?;
            return Ok(Expr(If, vec![c, a, self.expr(depth)?]));
        }
        for one in ["not", "-"] {
            if self.opt(one) {
                return Ok(Expr(Op(one), vec![self.expr(depth)?]));
            }
        }
        for (word, then) in [("every", "has"), ("some", "has"), ("sum", "of"), ("list", "of")] {
            if self.opt(word) {
                let v = self.next()?;
                if after('v', v) != Some(depth) {
                    return no(format!("the variable `{v}` out of order"));
                }
                self.eat("in")?;
                let list = self.expr(depth)?;
                self.eat(then)?;
                return Ok(Expr(Through(word), vec![list, self.expr(depth + 1)?]));
            }
        }
        let a = self.expr(depth)?;
        let w = self.next()?;
        let Some(o) = OPERATORS.into_iter().find(|o| *o == w) else { return no(format!("`{w}` is no operator")) };
        Ok(Expr(Op(o), vec![a, self.expr(depth)?]))
    }

    /// Expressions with commas between them, and the word that closes them.
    fn items(&mut self, depth: usize, close: &str) -> Res<Vec<Expr>> {
        let mut out = Vec::new();
        if self.opt(close) {
            return Ok(out);
        }
        loop {
            out.push(self.expr(depth)?);
            if !self.opt(",") {
                self.eat(close)?;
                return Ok(out);
            }
        }
    }

    /// A number, or what this word names.
    fn named(&mut self, w: &str, depth: usize) -> Res<Expr> {
        if let Some(n) = number(w) {
            return Ok(leaf(Num(n)));
        }
        if let Some(k) = after('p', w) {
            return Ok(leaf(Param(k)));
        }
        if let Some(k) = after('v', w) {
            return if k < depth { Ok(leaf(Var(k))) } else { no(format!("`{w}` outside its expression")) };
        }
        if let Some(k) = self.here.iter().position(|h| *h == w) {
            return Ok(leaf(Here(k)));
        }
        let place = if w == "self" { self.own } else { self.definitions.iter().position(|d| d == w) };
        let Some(k) = place else { return no(format!("`{w}` names nothing that came with the contract")) };
        let args = if self.opt("(") { self.items(depth, ")")? } else { Vec::new() };
        Ok(Expr(Use(k), args))
    }

    fn kind(&mut self) -> Res<Kind> {
        let w = self.next()?;
        Ok(match w {
            "u8" => Kind::Unsigned(1),
            "u16" => Kind::Unsigned(2),
            "u32" => Kind::Unsigned(4),
            "u64" => Kind::Unsigned(8),
            "i8" => Kind::Signed(1),
            "i16" => Kind::Signed(2),
            "i32" => Kind::Signed(4),
            "i64" => Kind::Signed(8),
            "int" => Kind::Int,
            "bool" => Kind::Bool,
            "[" if self.opt("]") => Kind::List(None, Box::new(self.kind()?)),
            "[" => {
                let Some(n) = number(self.next()?).and_then(|n| n.to_usize()) else { return no("a length that is not read") };
                self.eat("]")?;
                Kind::List(Some(n), Box::new(self.kind()?))
            }
            _ => return no(format!("the kind `{w}` is not read")),
        })
    }

    fn kinds(&mut self) -> Res<Vec<Kind>> {
        let mut out = vec![self.kind()?];
        while self.opt(",") {
            out.push(self.kind()?);
        }
        Ok(out)
    }
}

/// The lines of a text behind `accord 1`, each in words, which have one space between them.
fn lines(text: &str) -> Res<Vec<Vec<&str>>> {
    match text.strip_prefix("accord 1\n").and_then(|t| t.strip_suffix('\n')) {
        Some(t) => Ok(t.split('\n').map(|l| l.split(' ').collect()).collect()),
        None => no("a text that does not begin with `accord 1`, or does not end with a line feed"),
    }
}

/// The `where` lines: the hash by which each is named, and its expression.
fn wheres<'a>(lines: &'a [Vec<&'a str>]) -> Res<(Vec<&'a str>, Vec<&'a [&'a str]>)> {
    let (mut names, mut given) = (Vec::new(), Vec::new());
    for l in lines.iter().filter(|l| l[0] == "where") {
        let [_, name, "=", e @ ..] = &l[..] else { return no("a `where` that is not read") };
        if contract_id(e.join(" ").as_bytes()) != *name {
            return no("a `where` under another hash");
        }
        names.push(*name);
        given.push(e);
    }
    Ok((names, given))
}

/// The definition with the place `own` among those with these hashes.
fn definition(definitions: &[String], own: usize, text: &str) -> Res<Definition> {
    let lines = lines(text)?;
    let [head, body, rest @ ..] = &lines[..] else { return no("a definition that is not read") };
    let (here, given) = wheres(rest)?;
    let words = Words { left: &[], definitions, here: &here, own: Some(own) };
    let params = match &head[..] {
        ["definition"] => Vec::new(),
        ["definition", "(", kinds @ .., ")"] => words.whole(kinds, Words::kinds)?,
        _ => return no("a definition that is not read"),
    };
    let ["=", body @ ..] = &body[..] else { return no("a definition that is not read") };
    let mut requires = Vec::new();
    for l in rest {
        match &l[..] {
            ["requires", e @ ..] => requires.push(words.value(e)?),
            ["where" | "decreases", ..] => {}
            _ => return no(format!("a line of a definition that is not read: `{}`", l.join(" "))),
        }
    }
    Ok(Definition { params, body: words.value(body)?, names: given.into_iter().map(|e| words.value(e)).collect::<Res<_>>()?, requires })
}

/// A place that a clause names: a parameter, whole.
fn place(words: &[&str]) -> Res<usize> {
    match words {
        [w] => after('p', w),
        _ => None,
    }
    .ok_or_else(|| format!("contract: the place `{}` is not read", words.join(" ")))
}

fn procedure(definitions: &[String], text: &str) -> Res<Procedure> {
    let lines = lines(text)?;
    let [head, clauses @ ..] = &lines[..] else { return no("only the contract of a procedure is read yet") };
    if head[..] != ["procedure"] {
        return no("only the contract of a procedure is read yet");
    }
    let (here, given) = wheres(clauses)?;
    let words = Words { left: &[], definitions, here: &here, own: None };
    let mut p = Procedure {
        takes: Vec::new(),
        returns: None,
        requires: Vec::new(),
        may_change: Vec::new(),
        may_reveal: Some(Vec::new()),
        stack: leaf(Num(Int::from(0))),
        needs: Vec::new(),
        ensures: Vec::new(),
        names: given.into_iter().map(|e| words.value(e)).collect::<Res<_>>()?,
    };
    for l in clauses {
        match &l[..] {
            ["takes", kinds @ ..] => p.takes = words.whole(kinds, Words::kinds)?,
            ["returns", kind @ ..] => p.returns = Some(words.whole(kind, Words::kind)?),
            ["requires", e @ ..] => p.requires.push(words.value(e)?),
            ["ensures", e @ ..] => p.ensures.push(words.value(e)?),
            ["may", "change", w @ ..] => p.may_change.push(place(w)?),
            ["may", "reveal", "everything"] => p.may_reveal = None,
            ["may", "reveal", e @ ..] => {
                let e = words.value(e)?;
                p.may_reveal.iter_mut().for_each(|all| all.push(e.clone()));
            }
            ["leaves", "open", w @ ..] => drop(place(w)?), // (a claim about the contract itself)
            ["where", ..] => {}
            ["may", "use", e @ .., "bytes", "of", "stack"] => p.stack = Expr(Op("+"), vec![p.stack, words.value(e)?]),
            ["may", "use", feature] => p.needs.push(feature.to_string()),
            _ => return no(format!("a clause that is not read: `{}`", l.join(" "))),
        }
    }
    Ok(p)
}

/// The contract that a file has: its ID, what it says, and the definitions that it uses.
pub struct Chosen {
    pub id: String,
    contract: Procedure,
    definitions: Vec<Definition>,
}

/// Is this a text in the language of Accord 1?
pub fn is_accord1(text: &[u8]) -> bool {
    text.starts_with(b"accord 1\n")
}

pub fn read(carried: &[u8]) -> Res<Chosen> {
    let Ok(text) = std::str::from_utf8(carried) else { return no("the bytes are not UTF-8") };
    // a text ends where an empty line follows
    let count = text.matches("\n\n").count();
    let texts: Vec<String> = text.split("\n\n").enumerate().map(|(k, t)| format!("{t}{}", if k < count { "\n" } else { "" })).collect();
    let ids: Vec<String> = texts.iter().map(|t| contract_id(t.as_bytes())).collect();
    let (id, ids) = (ids[0].clone(), &ids[1..]);
    let definitions = texts[1..].iter().enumerate().map(|(k, t)| definition(ids, k, t)).collect::<Res<_>>()?;
    Ok(Chosen { id, contract: procedure(ids, &texts[0])?, definitions })
}

/// The two parts of a proof: a line `restated N` and the N lines of the contract that it is about; and the lines after them.
pub fn proof_parts(proof: &str) -> Res<(&str, &str)> {
    let first = proof.split_once('\n').and_then(|(first, rest)| Some((first.strip_prefix("restated ")?, rest)));
    let Some((n, rest)) = first else { return Err("a proof that does not begin with the contract that it is about".into()) };
    let Some(n) = number(n).and_then(|n| n.to_usize()) else { return Err("a proof that does not say how long its contract is".into()) };
    if rest.matches('\n').count() < n {
        return Err("a proof that ends in its contract".into());
    }
    Ok(rest.split_at(rest.split_inclusive('\n').take(n).map(str::len).sum()))
}

// --- Comparing ---
//
// An expression of the restated contract is called `s` here, and one of Accord 1 `e`.

/// How many steps a comparison goes down. (As in `Accord1Same.lean`: what is refused there for its depth is refused here.)
const DEPTH: usize = 64;

impl Expr {
    fn view(&self) -> (&Is, &[Expr]) {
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
}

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

/// What a name of the restated contract stands for.
#[derive(Clone, Debug, PartialEq)]
enum Means {
    Array(Expr, usize), // this array, whose elements have so many bytes each
    Length(usize),      // how many elements the slice has that is this parameter
    Register(usize),    // all of the register in which this parameter is passed
    Value(Expr),        // this number: the result, a variable, or what a `let` gives
    Above(Expr),        // the number above this one
}
use Means::*;

/// What is known where two expressions are compared.
#[derive(Clone)]
struct Known<'a> {
    definitions: &'a [Definition],
    restated: &'a HashMap<String, DefDecl>, // those of the restated contract
    takes: &'a [Kind],
    here: &'a [Expr], // what `where` gives
    names: HashMap<String, Means>,
}

impl Known<'_> {
    /// What `s` stands for, if it is a name.
    fn means(&self, s: &SExpr) -> Option<&Means> {
        match parts(s) {
            ("name", [x]) => self.names.get(x.as_atom()?),
            _ => None,
        }
    }

    /// The same where the name `x` stands for this, whatever it stood for.
    fn with(&self, x: &SExpr, means: Means) -> Self {
        let mut inner = self.clone();
        inner.names.insert(x.as_atom().unwrap_or("").to_string(), means);
        inner
    }

    /// **Is the value of `s`, where it has one, the number that `e` is?**
    fn number(&self, depth: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let same = |e: &Expr, s: &SExpr| self.number(depth, e, s);
        let found = match (parts(s), e.view()) {
            (("num", _), _) => e.constant().is_some_and(|n| num(s) == Some(n)),
            (("name", _), _) => match (self.means(s), e.view()) {
                (Some(Value(v)), _) => e == v,
                (Some(Length(k)), (Len, [Expr(Param(j) | Old(j), _)])) => j == k,
                (Some(Register(k)), (Param(j) | Old(j), _)) => j == k && self.takes.get(*k) == Some(&Kind::Unsigned(8)),
                _ => false,
            },
            (("bin", [o, a, b]), made) => match (o.as_atom().unwrap_or(""), made) {
                // a narrow number is what the lowest bytes of its register say
                ("%", (Param(k) | Old(k), _)) => {
                    matches!(self.takes.get(*k), Some(Kind::Unsigned(w)) if num(b) == Some(power(8 * w))) && self.means(a) == Some(&Register(*k))
                }
                ("-", (Var(_), _)) => self.means(a) == Some(&Above(e.clone())) && is_num(b, 1),
                (">>>32", (Op("+"), [Expr(Op("mod"), up), Expr(Op("div"), down)])) => self.turned(depth, up, down, a, b),
                (o, (Op(p), [x, y])) => {
                    [("+", "+"), ("-", "-"), ("*", "*"), ("mod", "%"), ("xor", "^"), ("bitand", "&"), ("bitor", "|")].contains(&(*p, o)) && same(x, a) && same(y, b)
                }
                _ => false,
            },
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
            _ => false,
        };
        found || self.unfolded(depth, e, s)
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
            && self.word(depth, x)
            && self.number(depth, x, a)
    }

    /// Is this, where it has a value, a number below 2**32?
    fn word(&self, depth: usize, e: &Expr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        match e.view() {
            (Op("mod"), [_, m]) => m.constant().is_some_and(|m| Int::from(0) < m && m <= power(32)),
            (Op("xor"), [a, b]) => self.word(depth, a) && self.word(depth, b),
            (Index, [Expr(Param(k) | Old(k), _), _]) => matches!(self.takes.get(*k), Some(Kind::List(_, of)) if matches!(**of, Kind::Unsigned(w) if w <= 4)),
            (Here(k), _) => self.here.get(*k).is_some_and(|e| self.word(depth, e)),
            // a word that is turned: `(x * 2**n) mod 2**32 + x div 2**(32 - n)`
            (Use(k), args) => {
                let Some(Expr(Op("+"), sum)) = self.definitions.get(*k).and_then(|d| d.body.put(args)) else { return false };
                let [Expr(Op("mod"), up), Expr(Op("div"), down)] = &sum[..] else { return false };
                let ([Expr(Op("*"), from), all], [y, low]) = (&up[..], &down[..]) else { return false };
                let ([x, high], Some(low)) = (&from[..], low.constant()) else { return false };
                x == y && self.word(depth, x) && all.constant() == Some(power(32)) && high.constant().is_some_and(|high| high * low == power(32))
            }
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
                    Kind::Unsigned(4) => self.word(depth, a) && d.body.calculates(i),
                    _ => false,
                })
                && d.body.put(args).is_some_and(|b| self.number(depth, &b, s))
        })
    }

    /// Is the test `s` true only where `e` is true (`yes`), or only where `e` is false?
    fn condition(&self, yes: bool, e: &Expr, s: &SExpr) -> bool {
        let (("bin", [o, a, b]), (Op(p), [x, y])) = (parts(s), e.view()) else { return false };
        let same = |e: &Expr, s: &SExpr| self.number(DEPTH, e, s);
        match (o.as_atom().unwrap_or(""), *p, yes) {
            ("<=", "<=", true) | ("<", "<", true) | ("==", "=", true) | ("!=", "!=", true) | ("==", "!=", false) | ("!=", "=", false) => same(x, a) && same(y, b),
            (">=", "<=", true) | (">", "<", true) | ("<", "<=", false) | ("<=", "<", false) => same(x, b) && same(y, a),
            _ => false,
        }
    }

    /// The flag among the parameters whose lowest byte `s` compares with 1. (It is 1 where the flag is true, and 0 where it is false.)
    fn flag(&self, how: &str, s: &SExpr) -> Option<usize> {
        let ("bin", [o, low, one]) = parts(s) else { return None };
        let ("bin", [rest, x, m]) = parts(low) else { return None };
        match self.means(x) {
            Some(Register(k)) if is(o, how) && is_num(one, 1) && is(rest, "%") && is_num(m, 256) && self.takes.get(*k) == Some(&Kind::Bool) => Some(*k),
            _ => None,
        }
    }

    /// Has this a number whatever is passed?
    fn always(&self, returned: bool, e: &Expr) -> bool {
        match e.view() {
            (Num(_), _) => true,
            (Param(k) | Old(k), _) => matches!(self.takes.get(*k), Some(Kind::Unsigned(_))),
            (Returned, _) => returned,
            (Len, [Expr(Param(k) | Old(k), _)]) => matches!(self.takes.get(*k), Some(Kind::List(..))),
            _ => false,
        }
    }

    /// Is `e` true wherever the assertion `s` holds? `returned`: is there a result?
    fn promise(&self, returned: bool, depth: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        let ("bin", [o, a, b]) = parts(s) else { return false };
        let both = |x, y| self.promise(returned, depth, x, a) && self.promise(returned, depth, y, b);
        self.condition(true, e, s)
            || match (o.as_atom().unwrap_or(""), e.view()) {
                ("||", (If, [c, x, Expr(Truth(true), _)])) => {
                    let (Op(_), [l, r]) = c.view() else { return false };
                    self.always(returned, l) && self.always(returned, r) && self.condition(false, c, a) && self.promise(returned, depth, x, b)
                }
                ("||", (Op("or"), [x, y])) | ("&&", (Op("and"), [x, y])) => both(x, y),
                ("==", (Through("every"), [Expr(Op("..<"), range), body])) if is_num(b, 1) => {
                    a.definition_use().is_some_and(|(f, args)| self.every_last(&range[0], &range[1], body, f, args))
                }
                _ => false,
            }
    }

    /// `every v in lo ..< hi has body`, against a definition `f` that takes the last number off: it is 1 where that holds, and 0 where it does not
    /// or where there is no such place in an array.
    fn every_last(&self, lo: &Expr, hi: &Expr, body: &Expr, f: &str, args: &[SExpr]) -> bool {
        let Some(d) = self.restated.get(f).filter(|_| !is_native(f)) else { return false };
        let (Some((n, params)), Some((top, args))) = (d.params.split_last(), args.split_last()) else { return false };
        // each parameter stands for what it is given: an array, or the number that a parameter of the contract is
        let mut inside = Known { names: HashMap::new(), ..*self };
        for (p, s) in params.iter().zip(args) {
            let array = self.means(s).filter(|m| matches!(m, Array(..))).cloned();
            let number = || (0..self.takes.len()).map(|k| leaf(Old(k))).find(|e| self.number(DEPTH, e, s)).map(Value);
            let Some(means) = array.or_else(number) else { return false };
            inside.names.insert(p.clone(), means);
        }
        if params.len() != args.len() || inside.names.len() != params.len() || inside.names.contains_key(n) || !self.number(DEPTH, hi, top) {
            return false;
        }

        let ("ifx", [end, one, rest]) = parts(&d.body) else { return false };
        let ("bin", [o, m, low]) = parts(end) else { return false };
        if !(is(o, "<=") && *m == s_name(n) && inside.number(DEPTH, lo, low) && is_num(one, 1)) {
            return false;
        }
        let less = s_bin("-", s_name(n), s_num(1));
        let again = s_call(f, params.iter().map(|p| s_name(p)).chain([less]).collect());
        inside.names.insert(n.clone(), Above(leaf(Var(0))));
        let mut rest = rest;
        for _ in 0..8 {
            let ("ifx", [test, a, b]) = parts(rest) else { return false };
            if *a == again {
                return is_num(b, 0) && inside.condition(true, body, test);
            }
            if !is_num(a, 0) {
                return false;
            }
            rest = b; // a case in which it does not hold: nothing has to be shown of that
        }
        false
    }

    /// Is `s` element `v0` of the list `e`, of `n` numbers of `w` bytes each?
    fn element(&self, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        match (e.view(), parts(s)) {
            ((If, [Expr(Param(k) | Old(k), _), a, b]), ("ifx", [test, x, y])) => self.flag("==", test) == Some(*k) && self.element(n, w, a, x) && self.element(n, w, b, y),
            ((Through("list"), [Expr(Op("..<"), range), body]), _) => {
                range[0] == leaf(Num(Int::from(0))) && range[1] == leaf(Num(Int::from(n))) && self.number(DEPTH, body, s)
            }
            ((Param(k) | Old(k), _), _) => {
                self.takes.get(*k) == Some(&Kind::List(Some(n), Box::new(Kind::Unsigned(w)))) && self.number(DEPTH, &Expr(Index, vec![e.clone(), leaf(Var(0))]), s)
            }
            _ => false,
        }
    }

    /// Is `s` the list `e` of `n` numbers, made one by one?
    fn made(&self, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        match parts(s) {
            ("each", [x, v, lo, hi]) => is_num(lo, 0) && is_num(hi, n) && self.with(v, Value(leaf(Var(0)))).element(n, w, e, x),
            _ => false,
        }
    }

    /// Are the bytes that `s` is those of the `n` elements of the list `e`, `w` for each?
    fn bytes(&self, depth: usize, n: usize, w: usize, e: &Expr, s: &SExpr) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        match (parts(s), e.view()) {
            (("call", [f, m, l]), _) => {
                let listed = match (e.view(), parts(l)) {
                    ((List, es), ("list", ss)) => es.len() == n && ss.len() == n && es.iter().zip(ss).all(|(e, s)| self.number(DEPTH, e, s)),
                    _ => false,
                };
                is(f, "le_bytes") && is_num(m, w) && w != 1 && (listed || self.made(n, w, e, l))
            }
            // a name that a `let` gives is one that `where` gives
            (("let", [x, d, rest]), _) => match (0..self.here.len()).find(|k| self.number(DEPTH, &self.here[*k], d)) {
                Some(k) => self.with(x, Value(leaf(Here(k)))).bytes(depth, n, w, e, rest),
                None => false,
            },
            // a definition of one array, restated
            (("call", [f, x]), (Use(k), [a])) => {
                let f = f.as_atom().filter(|f| !is_native(f)).and_then(|f| self.restated.get(f));
                let (Some(d), Some(o), Some(Array(there, u))) = (self.definitions.get(*k), f, self.means(x)) else { return false };
                let (Param(j) | Old(j), [kind], [p]) = (&a.0, &d.params[..], &o.params[..]) else { return false };
                let names = HashMap::from([(p.clone(), Array(leaf(Param(0)), *u))]);
                there == a
                    && matches!(kind, Kind::List(Some(_), _))
                    && self.takes.get(*j) == Some(kind)
                    && d.requires.is_empty()
                    && Known { takes: &d.params, here: &d.names, names, ..*self }.bytes(depth, n, w, &d.body, &o.body)
            }
            _ => w == 1 && self.made(n, w, e, s),
        }
    }
}

impl Chosen {
    /// Is this feature of a processor one that the contract allows?
    pub fn allows(&self, feature: &str) -> bool {
        self.contract.needs.iter().any(|w| w == feature)
    }

    /// What the names of the restated contract's arguments stand for, if each parameter is given there as C passes it.
    fn arguments(&self, f: &FnDecl) -> Option<HashMap<String, Means>> {
        let (mut names, mut args) = (HashMap::new(), f.args.iter());
        for (k, kind) in self.contract.takes.iter().enumerate() {
            let (a, changes) = (args.next()?, self.contract.may_change.contains(&k));
            let means = match (kind, &a.kind) {
                (Kind::List(None, of), ArgKind::Bytes(len)) if **of == Kind::Unsigned(1) && !changes => {
                    args.next().filter(|l| l.name == *len && l.kind == ArgKind::Number)?;
                    names.insert(len.clone(), Length(k));
                    Array(leaf(Old(k)), 1)
                }
                (Kind::List(Some(n), of), ArgKind::BytesConst(m) | ArgKind::Inout(m)) => match **of {
                    Kind::Unsigned(w) if *n > 0 && n.checked_mul(w) == Some(*m) && changes == matches!(a.kind, ArgKind::Inout(_)) => Array(leaf(Old(k)), w),
                    _ => return None,
                },
                (Kind::Unsigned(_) | Kind::Bool, ArgKind::Number) => Register(k),
                _ => return None,
            };
            names.insert(a.name.clone(), means);
        }
        // every argument has a name of its own
        (args.next().is_none() && names.len() == f.args.len() && !names.contains_key("result")).then_some(names)
    }

    /// May the trace depend on no more there than here? What is not named there is named here, and each value that is named there is that of
    /// something named here.
    fn reveals(&self, known: &Known, f: &FnDecl) -> bool {
        let p = &self.contract;
        let Some(shown) = &p.may_reveal else { return true };
        let named = |k: &usize| shown.contains(&leaf(Param(*k)));
        known.names.iter().all(|(x, means)| match means {
            Array(Expr(Old(k), _), _) => f.hidden.contains(x) || named(k),
            Register(k) => f.hidden.contains(x) || named(k) && p.takes.get(*k) == Some(&Kind::Unsigned(8)),
            _ => true, // (a length may show)
        }) && f.trace_exprs.iter().all(|s| has_value(f, s) && shown.iter().any(|e| known.number(DEPTH, &e.settled(&p.may_change), s)))
    }

    /// Does this promise follow from one of the promises there?
    fn follows(&self, known: &Known, f: &FnDecl, e: &Expr) -> bool {
        let p = &self.contract;
        let asserted = f.post_facts.iter().any(|s| known.promise(p.returns.is_some(), 8, &e.settled(&p.may_change), s));
        asserted
            || match e.view() {
                (Op("="), [Expr(Param(k), _), x]) if p.may_change.contains(k) => match (p.takes.get(*k), known.names.iter().find(|(_, m)| matches!(m, Array(Expr(Old(j), _), _) if j == k))) {
                    (Some(Kind::List(Some(n), _)), Some((array, Array(_, w)))) => f.ensures.iter().any(|(run, lo, hi, value)| {
                        run == array && is_num(lo, 0) && is_num(hi, n * w) && known.bytes(DEPTH, *n, *w, &x.settled(&p.may_change), value)
                    }),
                    _ => false,
                },
                _ => false,
            }
    }

    /// **Does the contract `f`, whose definitions are `restated`, promise all that this one promises, and ask for no more?**
    pub fn is_restated(&self, arm: bool, f: &FnDecl, restated: &HashMap<String, DefDecl>) -> bool {
        let p = &self.contract;
        let Some(names) = self.arguments(f) else { return false };
        let mut known = Known { definitions: &self.definitions, restated, takes: &p.takes, here: &[], names };
        let array = |x: &String| match known.names.get(x) {
            Some(Array(Expr(Old(k), _), w)) => Some((*k, *w)),
            _ => None,
        };

        // It is called as C calls, with its arguments in registers, and with no more stack than is allowed.
        let c_calls = f.argregs.is_none() && f.retreg.is_none() && f.keeps.is_none() && f.keeps_vec.is_none();
        let in_registers = f.args.len() <= if arm { 8 } else { 6 };
        let stack = f.scale.is_none() && p.stack.constant().is_some_and(|n| Int::from(f.stack) <= n);
        // It asks for nothing of the caller but what C and Accord ask for: that a flag is 0 or 1, and that an array begins at a multiple of the
        // size of its elements and has no byte in common with one that may change.
        let asks = f.asks.iter().all(|s| known.flag("<=", s).is_some())
            && f.aligns.iter().all(|(x, a)| array(x).is_some_and(|(_, w)| *a == Int::from(w)))
            && f.disjoint.iter().all(|(x, y, g)| match (array(x), array(y)) {
                (Some((j, _)), Some((k, _))) => j != k && *g == Int::from(1) && (p.may_change.contains(&j) || p.may_change.contains(&k)),
                _ => false,
            });
        if !(c_calls && in_registers && stack && asks && p.requires.is_empty() && p.names.is_empty() && f.places.is_empty() && self.reveals(&known, f)) {
            return false;
        }

        let returns = match (&p.returns, &f.result) {
            (None, None) => true,
            (Some(Kind::Unsigned(8)), Some(x)) => f.returns.is_none() && known.names.insert(x.clone(), Value(leaf(Returned))).is_none(),
            _ => false,
        };
        returns && p.ensures.iter().all(|e| self.follows(&known, f, e))
    }
}

/// Has this a value whatever the numbers are that are passed? A number that is passed, and what is left of such a one by a number above zero.
fn has_value(f: &FnDecl, s: &SExpr) -> bool {
    match parts(s) {
        ("name", [x]) => f.args.iter().any(|a| is(x, &a.name) && a.kind == ArgKind::Number),
        ("bin", [o, a, m]) => is(o, "%") && num(m).is_some_and(|m| m > Int::from(0)) && has_value(f, a),
        _ => false,
    }
}
