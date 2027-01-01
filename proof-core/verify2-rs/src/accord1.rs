//! Contracts of Accord 1, the language of `paper/ACCORD-LANGUAGE.pdf`.
//!
//! A file has the canonical text of its contract, and after it, each behind an empty line, the texts of the definitions that it uses. A
//! contract names a definition by the hash of its text, and a text is read only under its own hash. So it does not matter who put it there.
//!
//! The proof in the file is about a contract in the terms of this verifier, the restated contract, which the proof brings with it. Whether that
//! one promises all that the chosen contract promises is for `restated.rs` to find.

use crate::arith::Int;
use crate::blake3::contract_id;
use num_traits::ToPrimitive;

type Res<T> = Result<T, String>;

fn no<T>(why: impl std::fmt::Display) -> Res<T> {
    Err(format!("contract: {why}"))
}

/// What an expression is. Its parts stand beside it.
#[derive(Clone, Debug, PartialEq)]
pub enum Is {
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
pub struct Expr(pub Is, pub Vec<Expr>);

const OPERATORS: [&str; 17] = ["+", "-", "*", "div", "mod", "**", "xor", "bitand", "bitor", "++", "..<", "=", "!=", "<", "<=", "and", "or"];

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Int,
    Bool,
    Unsigned(usize), // so many bytes
    Signed(usize),
    List(Option<usize>, Box<Kind>),
}

pub struct Definition {
    pub params: Vec<Kind>,
    pub body: Expr,
    pub names: Vec<Expr>, // what `where` gives
    pub requires: Vec<Expr>,
}

pub struct Procedure {
    pub takes: Vec<Kind>,
    pub returns: Option<Kind>,
    pub requires: Vec<Expr>,
    pub may_change: Vec<usize>,
    /// Two arrays that may have bytes in common: in any way (`may overlap`: `true`), or only as one array (`may be the same`).
    pub shared: Vec<(usize, usize, bool)>,
    pub may_reveal: Option<Vec<Expr>>, // None: everything
    pub stack: Expr,
    pub needs: Vec<String>,
    pub ensures: Vec<Expr>,
    pub names: Vec<Expr>,
}

// --- Reading ---

pub fn leaf(is: Is) -> Expr {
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
        shared: Vec::new(),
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
            [a, ",", b, "may", "be", "the", "same"] => p.shared.push((place(&[a])?, place(&[b])?, false)),
            [a, ",", b, "may", "overlap"] => p.shared.push((place(&[a])?, place(&[b])?, true)),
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
    pub contract: Procedure,
    pub definitions: Vec<Definition>,
}

impl Chosen {
    /// Is this feature of a processor one that the contract allows?
    pub fn allows(&self, feature: &str) -> bool {
        self.contract.needs.iter().any(|w| w == feature)
    }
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
