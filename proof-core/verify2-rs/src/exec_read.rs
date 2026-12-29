//! Independent direct parser and lowerer for canonical Ode 2.0 `executable { ... }` `.acc` bytes
//! in `ode-verify2` (cross-checking Lean's `proof-core/ExecRead.lean`).

use std::collections::{HashMap, HashSet};

use num_bigint::BigUint;
use num_traits::{Num, ToPrimitive};

use crate::parser::{DefDecl, SExpr};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecSpec {
    pub arm64: bool,
    pub stack: i64,
    pub max_stdin: Option<u64>,
    pub out_expr: SExpr,
    pub needs: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Tok {
    Ident(String),
    Int(BigUint),
    Sym(String),
    LBrackNl, // `[` and `(` that begin a line: they do not continue the expression before them
    LParenNl,
    Const(BigUint, Ty), // the name of a constant, read as what it is
    Eof,
}

pub(crate) fn tokenize(src: &str) -> Result<Vec<Tok>, String> {
    let bs = src.as_bytes();
    let n = bs.len();
    let mut i = 0;
    let mut out = Vec::new();
    let mut saw_nl = false;
    while i < n {
        let b = bs[i];
        if b == b'\n' {
            saw_nl = true;
            i += 1;
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < n && bs[i + 1] == b'/' {
            while i < n && bs[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let nl = saw_nl;
        saw_nl = false;
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < n && (bs[i].is_ascii_alphanumeric() || bs[i] == b'_') {
                i += 1;
            }
            out.push(Tok::Ident(src[start..i].to_string()));
        } else if b.is_ascii_digit() {
            if b == b'0' && i + 1 < n && (bs[i + 1] == b'x' || bs[i + 1] == b'X') {
                i += 2;
                let start = i;
                while i < n && bs[i].is_ascii_hexdigit() {
                    i += 1;
                }
                if i == start {
                    return Err("exec-read: empty hex literal".to_string());
                }
                let v = BigUint::from_str_radix(&src[start..i], 16)
                    .map_err(|_| format!("exec-read: malformed hex literal: 0x{}", &src[start..i]))?;
                out.push(Tok::Int(v));
            } else {
                let start = i;
                while i < n && bs[i].is_ascii_digit() {
                    i += 1;
                }
                let v = BigUint::from_str_radix(&src[start..i], 10)
                    .map_err(|_| format!("exec-read: malformed decimal literal: {}", &src[start..i]))?;
                out.push(Tok::Int(v));
            }
        } else if let Some(three) = [">>>", "..="].iter().find(|w| src[i..].starts_with(**w)) {
            out.push(Tok::Sym(three.to_string()));
            i += 3;
        } else if i + 1 < n {
            let two = &src[i..i + 2];
            if matches!(
                two,
                "==" | "!=" | "<=" | ">=" | "<<" | ">>" | ".." | "->" | "+%" | "-%" | "*%" | "&&" | "||"
            ) {
                out.push(Tok::Sym(two.to_string()));
                i += 2;
                continue;
            }
            if b == b'[' && nl {
                out.push(Tok::LBrackNl);
            } else if b == b'(' && nl {
                out.push(Tok::LParenNl);
            } else {
                out.push(Tok::Sym((b as char).to_string()));
            }
            i += 1;
        } else {
            if b == b'[' && nl {
                out.push(Tok::LBrackNl);
            } else if b == b'(' && nl {
                out.push(Tok::LParenNl);
            } else {
                out.push(Tok::Sym((b as char).to_string()));
            }
            i += 1;
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

#[derive(Clone, Debug)]
pub(crate) struct SpecFnRaw {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret_ty: Ty,
    pub body: Ast,
}

#[derive(Clone, Debug)]
pub(crate) enum Ast {
    Num(BigUint),
    Const(BigUint, Ty),
    Bool(bool),
    Var(String),
    Un(String, Box<Ast>),
    Bin(String, Box<Ast>, Box<Ast>),
    If(Box<Ast>, Box<Ast>, Box<Ast>),
    Index(Box<Ast>, Box<Ast>),
    Slice(Box<Ast>, Box<Ast>, Box<Ast>),
    Field(Box<Ast>, String),
    Call(String, Vec<Ast>),
    List(Vec<Ast>),
    Each(Box<Ast>, String, Box<Ast>, Box<Ast>),
    With(Box<Ast>, Vec<(Ast, Ast)>),
    Let(String, Option<Ty>, Box<Ast>, Box<Ast>),
}

pub(crate) struct Parser {
    pub toks: Vec<Tok>,
    pub pos: usize,
}

impl Parser {
    pub(crate) fn peek(&self) -> &Tok {
        self.toks.get(self.pos).unwrap_or(&Tok::Eof)
    }
    pub(crate) fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }
    pub(crate) fn eat_kw(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), Tok::Ident(s) if s == kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    pub(crate) fn eat_sym(&mut self, sym: &str) -> bool {
        if matches!(self.peek(), Tok::Sym(s) if s == sym)
            || (sym == "[" && matches!(self.peek(), Tok::LBrackNl))
        {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    pub(crate) fn expect_sym(&mut self, sym: &str) -> Result<(), String> {
        if self.eat_sym(sym) {
            Ok(())
        } else {
            Err(format!("exec-read: expected `{sym}`, got {:?}", self.peek()))
        }
    }
    pub(crate) fn expect_kw(&mut self, kw: &str) -> Result<(), String> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            Err(format!("exec-read: expected `{kw}`, got {:?}", self.peek()))
        }
    }
    pub(crate) fn expect_ident(&mut self) -> Result<String, String> {
        match self.bump() {
            Tok::Ident(s) => Ok(s),
            other => Err(format!("exec-read: expected identifier, got {other:?}")),
        }
    }
    pub(crate) fn expect_int(&mut self) -> Result<u64, String> {
        match self.bump() {
            Tok::Int(k) | Tok::Const(k, _) => k
                .to_u64()
                .ok_or_else(|| format!("exec-read: integer exceeds u64: {k}")),
            other => Err(format!("exec-read: expected integer, got {other:?}")),
        }
    }

    fn parse_ty(&mut self) -> Result<Ty, String> {
        if self.eat_kw("vartime") {
            return Err("exec-read: `vartime` is not allowed inside mode-neutral `spec fn`".to_string());
        }
        if self.eat_kw("trace") {
            return Err("exec-read: legacy `trace` syntax is not accepted; use `vartime`".to_string());
        }
        if self.eat_sym("&") {
            return Err("exec-read: legacy `&` syntax is not accepted in mode syntax".to_string());
        }
        if self.eat_sym("[") {
            let n = if matches!(self.peek(), Tok::Sym(s) if s == "]") { None } else { Some(self.expect_int()?) };
            self.expect_sym("]")?;
            return Ok(Ty::arr(self.parse_ty()?, n));
        }
        Ok(Ty::named(&self.expect_ident()?))
    }

    /// `LO..HI` or `LO..=HI`, where either end may be left out: the ends, if given, and whether `HI` is among the
    /// numbers. An end is a number, a name, or an expression in brackets.
    pub(crate) fn parse_range(&mut self) -> Result<(Option<Ast>, Option<Ast>, bool), String> {
        let lo = self.parse_bound()?;
        let among = self.eat_sym("..=");
        if !among {
            self.expect_sym("..")?;
        }
        let hi = self.parse_bound()?;
        if among && hi.is_none() {
            return Err("exec-read: `..=` without a last number".to_string());
        }
        Ok((lo, hi, among))
    }

    fn parse_bound(&mut self) -> Result<Option<Ast>, String> {
        let one = match self.peek() {
            Tok::Int(_) | Tok::Const(_, _) => true,
            Tok::Sym(s) => s == "(",
            _ => false,
        };
        Ok(if one { Some(self.parse_atom()?) } else { None })
    }

    fn parse_block_expr(&mut self) -> Result<Ast, String> {
        self.expect_sym("{")?;
        let e = self.parse_stmt_expr()?;
        self.expect_sym("}")?;
        Ok(e)
    }

    fn parse_stmt_expr(&mut self) -> Result<Ast, String> {
        if self.eat_kw("let") {
            let x = self.expect_ident()?;
            let ty_opt = if self.eat_sym(":") {
                Some(self.parse_ty()?)
            } else {
                None
            };
            self.expect_sym("=")?;
            let rhs = self.parse_expr()?;
            let _ = self.eat_sym(";");
            let rest = self.parse_stmt_expr()?;
            Ok(Ast::Let(x, ty_opt, Box::new(rhs), Box::new(rest)))
        } else {
            self.parse_expr()
        }
    }

    pub(crate) fn parse_expr(&mut self) -> Result<Ast, String> {
        if self.eat_kw("if") {
            let c = self.parse_expr()?;
            let a = self.parse_block_expr()?;
            self.expect_kw("else")?;
            let b = if matches!(self.peek(), Tok::Ident(s) if s == "if") {
                self.parse_expr()?
            } else {
                self.parse_block_expr()?
            };
            return Ok(Ast::If(Box::new(c), Box::new(a), Box::new(b)));
        }
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_and()?;
        while self.eat_sym("||") {
            let rhs = self.parse_and()?;
            lhs = Ast::Bin("||".to_string(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_cmp()?;
        while self.eat_sym("&&") {
            let rhs = self.parse_cmp()?;
            lhs = Ast::Bin("&&".to_string(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_bitor()?;
        while let Tok::Sym(op) = self.peek().clone() {
            if matches!(op.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") {
                self.bump();
                let rhs = self.parse_bitor()?;
                lhs = Ast::Bin(op, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_bitxor()?;
        while self.eat_sym("|") {
            let rhs = self.parse_bitxor()?;
            lhs = Ast::Bin("|".to_string(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_bitand()?;
        while self.eat_sym("^") {
            let rhs = self.parse_bitand()?;
            lhs = Ast::Bin("^".to_string(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_shift()?;
        while self.eat_sym("&") {
            let rhs = self.parse_shift()?;
            lhs = Ast::Bin("&".to_string(), Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_add()?;
        while let Tok::Sym(op) = self.peek().clone() {
            if matches!(op.as_str(), ">>>" | ">>" | "<<") {
                self.bump();
                let rhs = self.parse_add()?;
                lhs = Ast::Bin(op, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_mul()?;
        while let Tok::Sym(op) = self.peek().clone() {
            if matches!(op.as_str(), "+" | "-" | "+%" | "-%") {
                self.bump();
                let rhs = self.parse_mul()?;
                lhs = Ast::Bin(op, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Ast, String> {
        let mut lhs = self.parse_unary()?;
        while let Tok::Sym(op) = self.peek().clone() {
            if matches!(op.as_str(), "*" | "*%" | "/" | "%") {
                self.bump();
                let rhs = self.parse_unary()?;
                lhs = Ast::Bin(op, Box::new(lhs), Box::new(rhs));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Ast, String> {
        if self.eat_sym("-") {
            return Ok(Ast::Un("-".to_string(), Box::new(self.parse_unary()?)));
        }
        if self.eat_sym("!") {
            return Ok(Ast::Un("!".to_string(), Box::new(self.parse_unary()?)));
        }
        if self.eat_sym("~") {
            return Ok(Ast::Un("~".to_string(), Box::new(self.parse_unary()?)));
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<Ast, String> {
        let mut e = self.parse_atom()?;
        loop {
            if matches!(self.peek(), Tok::Sym(s) if s == "[") {
                self.bump();
                let idx = self.parse_expr()?;
                if self.eat_sym("..") {
                    let hi = self.parse_expr()?;
                    self.expect_sym("]")?;
                    e = Ast::Slice(Box::new(e), Box::new(idx), Box::new(hi));
                } else {
                    self.expect_sym("]")?;
                    e = Ast::Index(Box::new(e), Box::new(idx));
                }
            } else if self.eat_sym(".") {
                let fld = self.expect_ident()?;
                e = if self.eat_sym("(") {
                    // `a.u64(8)`: the number that so many bytes are
                    let mut args = vec![e];
                    args.append(&mut self.parse_args()?);
                    Ast::Call(format!(".{fld}"), args)
                } else {
                    Ast::Field(Box::new(e), fld)
                };
            } else if self.eat_kw("with") {
                self.expect_sym("[")?;
                let mut puts = Vec::new();
                if !self.eat_sym("]") {
                    loop {
                        let k = self.parse_expr()?;
                        self.expect_sym(":")?;
                        let v = self.parse_expr()?;
                        puts.push((k, v));
                        if self.eat_sym(",") {
                            if self.eat_sym("]") {
                                break;
                            }
                        } else {
                            self.expect_sym("]")?;
                            break;
                        }
                    }
                }
                e = Ast::With(Box::new(e), puts);
            } else {
                break;
            }
        }
        Ok(e)
    }

    fn parse_atom(&mut self) -> Result<Ast, String> {
        match self.peek().clone() {
            Tok::Int(k) => {
                self.bump();
                Ok(Ast::Num(k))
            }
            Tok::Const(k, t) => {
                self.bump();
                Ok(Ast::Const(k, t))
            }
            Tok::Sym(s) if s == "(" => self.parse_in_brackets(),
            Tok::LParenNl => self.parse_in_brackets(),
            Tok::Sym(s) if s == "[" => self.parse_list_or_each(),
            Tok::LBrackNl => self.parse_list_or_each(),
            Tok::Ident(nm) => {
                self.bump();
                if nm == "true" {
                    Ok(Ast::Bool(true))
                } else if nm == "false" {
                    Ok(Ast::Bool(false))
                } else if self.eat_sym("(") {
                    Ok(Ast::Call(nm, self.parse_args()?))
                } else {
                    Ok(Ast::Var(nm))
                }
            }
            other => Err(format!("exec-read: unexpected token in expression: {other:?}")),
        }
    }

    /// The rest of `f(a, b)`, after its first bracket.
    fn parse_args(&mut self) -> Result<Vec<Ast>, String> {
        let mut args = Vec::new();
        while !self.eat_sym(")") {
            args.push(self.parse_expr()?);
            if !self.eat_sym(",") {
                self.expect_sym(")")?;
                break;
            }
        }
        Ok(args)
    }

    fn parse_in_brackets(&mut self) -> Result<Ast, String> {
        self.bump();
        let e = self.parse_expr()?;
        self.expect_sym(")")?;
        Ok(e)
    }

    fn parse_list_or_each(&mut self) -> Result<Ast, String> {
        self.bump();
        if self.eat_sym("]") {
            return Ok(Ast::List(Vec::new()));
        }
        let first = self.parse_expr()?;
        if self.eat_kw("for") {
            let x = self.expect_ident()?;
            self.expect_kw("in")?;
            let lo = self.parse_expr()?;
            self.expect_sym("..")?;
            let hi = self.parse_expr()?;
            self.expect_sym("]")?;
            Ok(Ast::Each(Box::new(first), x, Box::new(lo), Box::new(hi)))
        } else {
            let mut items = vec![first];
            while self.eat_sym(",") {
                if matches!(self.peek(), Tok::Sym(s) if s == "]") {
                    break;
                }
                items.push(self.parse_expr()?);
            }
            self.expect_sym("]")?;
            Ok(Ast::List(items))
        }
    }

    fn parse_spec_fn(&mut self) -> Result<SpecFnRaw, String> {
        self.expect_kw("spec")?;
        self.expect_kw("fn")?;
        let name = self.expect_ident()?;
        self.expect_sym("(")?;
        let mut params = Vec::new();
        if !self.eat_sym(")") {
            loop {
                let pn = self.expect_ident()?;
                self.expect_sym(":")?;
                let pt = self.parse_ty()?;
                if params.iter().any(|(n, _)| *n == pn) {
                    return Err(format!("exec-read: two parameters of `{name}` have one name"));
                }
                params.push((pn, pt));
                if self.eat_sym(",") {
                    if self.eat_sym(")") {
                        break;
                    }
                } else {
                    self.expect_sym(")")?;
                    break;
                }
            }
        }
        self.expect_sym("->")?;
        let ret_ty = self.parse_ty()?;
        // The measure of a recursion is for its readers: where the recursion does not end there is no value.
        if self.eat_kw("decreases") {
            self.parse_expr()?;
        }
        let body = self.parse_block_expr()?;
        Ok(SpecFnRaw { name, params, ret_ty, body })
    }

    fn parse_exec_block(&mut self) -> Result<(Option<u64>, i64, Vec<String>, Ast), String> {
        self.expect_kw("executable")?;
        self.expect_sym("{")?;
        let mut max_stdin: Option<u64> = None;
        let mut stack: Option<i64> = None;
        let mut needs: Vec<String> = Vec::new();
        let mut out_expr: Option<Ast> = None;
        while !self.eat_sym("}") {
            if self.eat_kw("requires") {
                let s = self.expect_ident()?;
                if s != "stdin" {
                    return Err(format!("exec-read: executable `requires` must bound `stdin.len`, got `{s}`"));
                }
                self.expect_sym(".")?;
                self.expect_kw("len")?;
                let op = match self.bump() {
                    Tok::Sym(op) if op == "<=" || op == "<" => op,
                    other => return Err(format!("exec-read: expected `<=` or `<` in `requires stdin.len`, got {other:?}")),
                };
                let k = self.expect_int()?;
                let bound = if op == "<=" {
                    k
                } else {
                    k.checked_sub(1).ok_or_else(|| "exec-read: `stdin.len < 0` impossible".to_string())?
                };
                if max_stdin.is_some() {
                    return Err("exec-read: duplicate `requires stdin.len` clause".to_string());
                }
                max_stdin = Some(bound);
            } else if self.eat_kw("ensures") {
                let s = self.expect_ident()?;
                if s != "stdout" {
                    return Err(format!("exec-read: executable `ensures` must start with `stdout == ...`, got `{s}`"));
                }
                self.expect_sym("==")?;
                let e = self.parse_expr()?;
                if out_expr.is_some() {
                    return Err("exec-read: duplicate `ensures stdout == ...` clause".to_string());
                }
                out_expr = Some(e);
            } else if self.eat_kw("stack") {
                self.expect_sym("(")?;
                let n = self.expect_int()?;
                self.expect_sym(")")?;
                if stack.is_some() {
                    return Err("exec-read: duplicate `stack(...)` clause".to_string());
                }
                stack = Some(n as i64);
            } else if self.eat_kw("needs") {
                self.expect_sym("(")?;
                if !self.eat_sym(")") {
                    loop {
                        needs.push(self.expect_ident()?);
                        if self.eat_sym(",") {
                            if self.eat_sym(")") {
                                break;
                            }
                        } else {
                            self.expect_sym(")")?;
                            break;
                        }
                    }
                }
            } else {
                return Err(format!("exec-read: unexpected token in `executable {{ ... }}`: {:?}", self.peek()));
            }
        }
        let out = out_expr.ok_or_else(|| "exec-read: missing `ensures stdout == ...`".to_string())?;
        let stk = stack.ok_or_else(|| "exec-read: missing `stack(N)`".to_string())?;
        Ok((max_stdin, stk, needs, out))
    }
}

pub(crate) fn atom(s: &str) -> SExpr {
    SExpr::Atom(s.to_string())
}
pub(crate) fn slist(items: Vec<SExpr>) -> SExpr {
    SExpr::List(items)
}

pub(crate) fn s_num(k: u64) -> SExpr {
    slist(vec![atom("num"), atom(&k.to_string())])
}
fn s_num_big(k: &BigUint) -> SExpr {
    slist(vec![atom("num"), atom(&k.to_string())])
}
pub(crate) fn s_name(x: &str) -> SExpr {
    slist(vec![atom("name"), atom(x)])
}
pub(crate) fn s_call(f: &str, mut args: Vec<SExpr>) -> SExpr {
    let mut v = Vec::with_capacity(args.len() + 2);
    v.push(atom("call"));
    v.push(atom(f));
    v.append(&mut args);
    slist(v)
}
pub(crate) fn s_bin(op: &str, a: SExpr, b: SExpr) -> SExpr {
    slist(vec![atom("bin"), atom(op), a, b])
}

// What an expression is, and the form in which the verifier holds it (as in `ExecRead.lean` and `lang/ode2_acc.py`;
// `lang/test_meaning.py` compares all three with `lang/meaning.py`). A value has a type and a form. The type says what
// it is. The form says how it is held: a number as an integer, a word (32 bits) or a counter (64 bits); an array as the
// numbers, the words, the counters or the arrays that its elements are, or as the bytes of wider elements. `to_form`
// changes the form and never the value. The width of an operation comes from the types of its operands.

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Ty {
    Lit,
    Nat,
    Bool,
    Other,
    Int(u32),
    Arr(Box<Ty>, Option<u64>),
}

impl Ty {
    pub(crate) fn named(nm: &str) -> Ty {
        match nm {
            "u8" => Ty::Int(8),
            "u16" => Ty::Int(16),
            "u32" => Ty::Int(32),
            "u64" | "usize" => Ty::Int(64),
            "bool" => Ty::Bool,
            "nat" => Ty::Nat,
            _ => Ty::Other,
        }
    }
    pub(crate) fn arr(elem: Ty, n: Option<u64>) -> Ty {
        Ty::Arr(Box::new(elem), n)
    }
    pub(crate) fn bytes() -> Ty {
        Ty::arr(Ty::Int(8), None)
    }
    pub(crate) fn is_arr(&self) -> bool {
        matches!(self, Ty::Arr(_, _))
    }
    pub(crate) fn elem(&self) -> &Ty {
        match self {
            Ty::Arr(e, _) => e,
            t => t,
        }
    }
    pub(crate) fn is_word_array(&self) -> bool {
        matches!(self, Ty::Arr(e, _) if **e == Ty::Int(32))
    }
    /// Byte width when elements of an array type are packed as flat little-endian bytes (`[N]u16` = 2, `[N]u64` = 8).
    /// `[N]u8` and `[N]u32` (and nested arrays) stay as lists of elements (`None`).
    fn pack_width(&self) -> Option<u64> {
        match self {
            Ty::Arr(e, _) => match &**e {
                Ty::Int(16) => Some(2),
                Ty::Int(64) => Some(8),
                _ => None,
            },
            _ => None,
        }
    }
    /// The type of an operation on two values: a literal or a `nat` takes the other's width.
    fn wider(&self, o: &Ty) -> Ty {
        match (self, o) {
            (Ty::Int(a), Ty::Int(b)) => Ty::Int(*a.max(b)),
            (Ty::Arr(a, n), Ty::Arr(b, m)) => Ty::arr(a.wider(b), if n == m { *n } else { None }),
            (Ty::Int(_), _) => self.clone(),
            (Ty::Other, _) => o.clone(),
            (_, Ty::Other | Ty::Lit) | (Ty::Arr(_, _), _) => self.clone(),
            _ => o.clone(),
        }
    }
}

fn two_to(w: u32) -> BigUint {
    BigUint::from(1u32) << w
}

fn le_bytes(n: u64, x: SExpr) -> SExpr {
    s_call("le_bytes", vec![s_num(n), x])
}

fn tagged(tag: &str, mut rest: Vec<SExpr>) -> SExpr {
    rest.insert(0, atom(tag));
    slist(rest)
}

/// The parts of a list written out (`list`) or of an `each`, if `x` is one.
pub(crate) fn parts<'a>(x: &'a SExpr, tag: &str) -> Option<&'a [SExpr]> {
    match x {
        SExpr::List(xs) if xs.first().and_then(|a| a.as_atom()) == Some(tag) => Some(&xs[1..]),
        _ => None,
    }
}

pub(crate) fn number_of(x: &SExpr) -> Option<BigUint> {
    parts(x, "num").and_then(|p| p[0].as_atom()).and_then(|s| BigUint::from_str_radix(s, 10).ok())
}

pub(crate) fn const_of(e: &Ast) -> Option<BigUint> {
    match e {
        Ast::Num(k) | Ast::Const(k, _) => Some(k.clone()),
        Ast::Bin(op, a, b) => {
            let (x, y) = (const_of(a)?, const_of(b)?);
            let zero = BigUint::from(0u32);
            match op.as_str() {
                "+" => Some(x + y),
                "-" => if y <= x { Some(x - y) } else { None },
                "*" => Some(x * y),
                "<<" => y.to_u32().filter(|k| *k <= 64).map(|k| x << k),
                "/" => if y == zero { None } else { Some(x / y) },
                "%" => if y == zero { None } else { Some(x % y) },
                _ => None,
            }
        }
        _ => None,
    }
}

fn length_of(lo: &Ast, hi: &Ast) -> Option<u64> {
    let (a, b) = (const_of(lo)?, const_of(hi)?);
    if b >= a { (b - a).to_u64() } else { Some(0) }
}

fn is_test(op: &str) -> bool {
    matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||")
}

/// A name stands for a value of a type.
pub(crate) type Scope = HashMap<String, Ty>;

fn with_name(sc: &Scope, x: &str, t: Ty) -> Scope {
    let mut inner = sc.clone();
    inner.remove(&format!("{x}.len"));
    inner.insert(x.to_string(), t);
    inner
}

/// A name that no name in scope has.
fn fresh(sc: &Scope, k: usize) -> String {
    let names = sc.keys().filter(|x| !x.contains('.')).count();
    let mut nm = format!("v_{}", names + k);
    while sc.contains_key(&nm) {
        nm.push('_');
    }
    nm
}

/// Read an `n`-byte little-endian element at index `i` from a byte-packed array expression `x`.
fn element_of(sc: &Scope, x: SExpr, n: u64, i: SExpr) -> SExpr {
    let named = parts(&x, "name").is_some();
    let nm = fresh(sc, 0);
    let base = if named { x.clone() } else { s_name(&nm) };
    let place = |j: u64| match number_of(&i) {
        Some(k) => s_num_big(&(k * n + j)),
        None => {
            let first = s_bin("*", s_num(n), i.clone());
            if j == 0 { first } else { s_bin("+", first, s_num(j)) }
        }
    };
    let byte = |j: u64| slist(vec![atom("index"), base.clone(), place(j)]);
    let mut sum = byte(0);
    for j in 1..n {
        sum = s_bin("+", sum, s_bin("*", s_num_big(&two_to(8 * j as u32)), byte(j)));
    }
    if named { sum } else { slist(vec![atom("let"), atom(&nm), x, sum]) }
}

/// Update elements of a byte-packed array (`n` bytes per element) in place via `with`.
fn with_bytes(sc: &Scope, x: SExpr, n: u64, puts: Vec<(SExpr, SExpr)>) -> SExpr {
    let mut lets: Vec<(String, SExpr)> = Vec::new();
    let mut out = vec![x];
    for (k, v) in puts {
        let v = if parts(&v, "num").is_some() || parts(&v, "name").is_some() {
            v
        } else {
            let nm = fresh(sc, lets.len());
            lets.push((nm.clone(), v));
            s_name(&nm)
        };
        for j in 0..n {
            out.push(match number_of(&k) {
                Some(m) => s_num_big(&(m * n + j)),
                None => s_bin("+", s_bin("*", s_num(n), k.clone()), s_num(j)),
            });
            out.push(s_bin("%", s_bin("/", v.clone(), s_num_big(&two_to(8 * j as u32))), s_num(256)));
        }
    }
    let mut x = tagged("with", out);
    for (nm, v) in lets.into_iter().rev() {
        x = slist(vec![atom("let"), atom(&nm), v, x]);
    }
    x
}

fn packed_in(sc: &Scope) -> HashSet<String> {
    sc.iter().filter_map(|(k, t)| t.pack_width().map(|_| k.clone())).collect()
}

fn adapt_arr(want: Option<&Ty>, have: &Ty, have_packed: bool, x: SExpr) -> Result<SExpr, String> {
    if let Some(w) = want {
        if w.is_arr() && have.is_arr() {
            let hp = if have_packed { have.pack_width() } else { None };
            return match (w.pack_width(), hp) {
                (Some(pw), None) => Ok(le_bytes(pw, x)),
                (Some(pw1), Some(pw2)) if pw1 == pw2 => Ok(x),
                (None, None) => Ok(x),
                _ => Err("exec-read: an array of elements of another width is needed here".to_string()),
            };
        }
    }
    Ok(x)
}

/// The definitions: what each takes and gives.
pub(crate) struct Defs {
    pub types: HashMap<String, (Vec<Ty>, Ty)>,
}

impl Defs {
    fn type_of(&self, sc: &Scope, e: &Ast) -> Ty {
        match e {
            Ast::Num(_) => Ty::Lit,
            Ast::Const(_, t) => t.clone(),
            Ast::Bool(_) => Ty::Bool,
            Ast::Var(x) => sc.get(x).cloned().unwrap_or(Ty::Lit),
            Ast::Un(op, a) => if op == "!" { Ty::Bool } else { self.type_of(sc, a) },
            Ast::Bin(op, a, b) => match op.as_str() {
                op if is_test(op) => Ty::Bool,
                "<<" | ">>" => self.type_of(sc, a),
                ">>>" => match self.type_of(sc, a) {
                    Ty::Int(64) => Ty::Int(64),
                    Ty::Int(32) | Ty::Lit => Ty::Int(32),
                    _ => Ty::Other,
                },
                _ => self.type_of(sc, a).wider(&self.type_of(sc, b)),
            },
            Ast::Field(_, f) => if f == "len" { Ty::Nat } else { Ty::Other },
            Ast::Index(a, _) => match self.type_of(sc, a) {
                Ty::Arr(t, _) => *t,
                _ => Ty::Other,
            },
            Ast::Slice(a, lo, hi) => match self.type_of(sc, a) {
                Ty::Arr(t, _) => Ty::Arr(t, length_of(lo, hi)),
                _ => Ty::Other,
            },
            Ast::With(a, _) => self.type_of(sc, a),
            Ast::Each(body, v, lo, hi) => {
                let inner = with_name(sc, v, Ty::Nat);
                Ty::arr(self.type_of(&inner, body), length_of(lo, hi))
            }
            Ast::List(es) => {
                let t = es.iter().fold(Ty::Lit, |t, e| t.wider(&self.type_of(sc, e)));
                Ty::arr(t, Some(es.len() as u64))
            }
            Ast::If(_, a, b) => self.type_of(sc, a).wider(&self.type_of(sc, b)),
            Ast::Let(x, ty, rhs, rest) => {
                let t = ty.clone().unwrap_or_else(|| self.type_of(sc, rhs));
                self.type_of(&with_name(sc, x, t), rest)
            }
            Ast::Call(f, args) => match (f.as_str(), args.as_slice()) {
                ("old", [a]) => self.type_of(sc, a),
                ("u8", _) => Ty::Int(8),
                ("u16", _) => Ty::Int(16),
                ("u32", _) => Ty::Int(32),
                ("u64", _) => Ty::Int(64),
                ("select", [_, a, b]) => self.type_of(sc, a).wider(&self.type_of(sc, b)),
                _ => match self.types.get(f) {
                    Some((_, r)) => r.clone(),
                    None => match f.as_str() {
                        "lo" | "hi" | "word" => Ty::Int(32),
                        "counter" => Ty::Int(64),
                        "bits" => Ty::Nat,
                        "words" => Ty::arr(Ty::Int(32), None),
                        "bytes_of" | "le_bytes" => Ty::bytes(),
                        _ => Ty::Other,
                    },
                },
            },
        }
    }

    fn is_prop_sexpr(e: &SExpr) -> bool {
        let Some(items) = e.as_list() else { return false };
        match items.first().and_then(|x| x.as_atom()) {
            Some("bin") if items.len() == 4 => {
                matches!(items[1].as_atom(), Some("==" | "!=" | "<" | "<=" | ">" | ">="))
            }
            Some("ifx") if items.len() == 4 => Self::is_prop_sexpr(&items[2]) || Self::is_prop_sexpr(&items[3]),
            Some("let") if items.len() == 4 => Self::is_prop_sexpr(&items[3]),
            _ => false,
        }
    }

    fn as_prop_sexpr(e: SExpr) -> SExpr {
        if let Some(k) = number_of(&e) {
            return s_bin("==", s_num(0), s_num(if k == BigUint::from(0u32) { 1 } else { 0 }));
        }
        if let SExpr::List(mut items) = e {
            match items.first().and_then(|x| x.as_atom()) {
                Some("ifx") if items.len() == 4 => {
                    let b = Self::as_prop_sexpr(items.pop().unwrap());
                    let a = Self::as_prop_sexpr(items.pop().unwrap());
                    items.push(a);
                    items.push(b);
                }
                Some("let") if items.len() == 4 => {
                    let body = Self::as_prop_sexpr(items.pop().unwrap());
                    items.push(body);
                }
                _ => {}
            }
            return SExpr::List(items);
        }
        e
    }

    fn fits_u64(&self, sc: &Scope, e: &Ast) -> bool {
        match e {
            Ast::Num(k) | Ast::Const(k, _) => *k < two_to(64),
            Ast::Bool(_) => true,
            Ast::Var(s) => matches!(sc.get(s), Some(Ty::Int(w)) if *w <= 64) || matches!(sc.get(s), Some(Ty::Bool)),
            Ast::Index(a, _) => matches!(self.type_of(sc, a), Ty::Arr(e, _) if matches!(*e, Ty::Int(w) if w <= 64) || *e == Ty::Bool),
            Ast::Field(_, f) => f == "len",
            Ast::Bin(op, _, _) => matches!(op.as_str(), "+%" | "-%" | "*%" | ">>>"),
            Ast::Call(f, _) => {
                matches!(f.as_str(), "u8" | "u16" | "u32" | "u64" | "lo" | "hi" | "counter")
                    || matches!(self.types.get(f), Some((_, Ty::Int(w))) if *w <= 64)
                    || matches!(self.types.get(f), Some((_, Ty::Bool)))
            }
            _ => false,
        }
    }

    fn is_packed(&self, pvs: &HashSet<String>, e: &Ast) -> bool {
        match e {
            Ast::Var(x) => pvs.contains(x),
            Ast::Slice(a, _, _) | Ast::With(a, _) => self.is_packed(pvs, a),
            Ast::If(_, a, b) => self.is_packed(pvs, a) || self.is_packed(pvs, b),
            Ast::Let(v, ty, rhs, body) => {
                let p = ty.as_ref().map_or_else(|| self.is_packed(pvs, rhs), |t| t.pack_width().is_some());
                let mut next = pvs.clone();
                if p { next.insert(v.clone()); } else { next.remove(v); }
                self.is_packed(&next, body)
            }
            Ast::Call(f, args) => match (f.as_str(), args.as_slice()) {
                ("old", [a]) => self.is_packed(pvs, a),
                ("select", [_, a, b]) => self.is_packed(pvs, a) || self.is_packed(pvs, b),
                _ => self.types.get(f).is_some_and(|(_, rt)| rt.pack_width().is_some()),
            },
            _ => false,
        }
    }

    fn packed_width(&self, sc: &Scope, pvs: &HashSet<String>, e: &Ast) -> Option<u64> {
        self.is_packed(pvs, e).then(|| self.type_of(sc, e).pack_width()).flatten()
    }

    pub(crate) fn lower(&self, sc: &Scope, want: Option<&Ty>, e: &Ast) -> Result<SExpr, String> {
        self.lower_p(sc, &packed_in(sc), want, e)
    }

    fn lower_p(&self, sc: &Scope, pvs: &HashSet<String>, want: Option<&Ty>, e: &Ast) -> Result<SExpr, String> {
        let t = self.type_of(sc, e);
        match e {
            Ast::Num(k) | Ast::Const(k, _) => Ok(s_num_big(k)),
            Ast::Bool(b) => Ok(s_num(*b as u64)),
            Ast::Var(x) => {
                let u = sc.get(x).ok_or_else(|| format!("exec-read: unknown name `{x}`"))?;
                adapt_arr(want, u, pvs.contains(x), s_name(x))
            }
            Ast::Un(op, a) if op == "!" => {
                let c = Self::as_prop_sexpr(self.lower_p(sc, pvs, None, a)?);
                Ok(slist(vec![atom("ifx"), c, s_bin("==", s_num(0), s_num(1)), s_bin("==", s_num(0), s_num(0))]))
            }
            Ast::Un(op, a) if op == "-" => Ok(s_bin("-", s_num(0), self.lower_p(sc, pvs, None, a)?)),
            Ast::Un(op, a) if op == "~" => {
                let w = if let Ty::Int(w) = t { w } else { 64 };
                Ok(s_bin("^", s_num_big(&(two_to(w) - 1u32)), self.lower_p(sc, pvs, None, a)?))
            }
            Ast::Un(op, _) => Err(format!("exec-read: unsupported unary op `{op}`")),
            Ast::Bin(op, a, b) => self.operation(sc, pvs, op, a, b, t),
            Ast::Field(a, f) if f == "len" => {
                if let Ast::Var(x) = &**a {
                    if sc.contains_key(&format!("{x}.len")) {
                        return Ok(s_name(&format!("{x}_len")));
                    }
                }
                let u = self.type_of(sc, a);
                if let Ty::Arr(_, Some(n)) = u {
                    return Ok(s_num(n));
                }
                let x = self.lower_p(sc, pvs, None, a)?;
                let n = s_call("len", vec![x]);
                Ok(match self.packed_width(sc, pvs, a) {
                    Some(pw) => s_bin("/", n, s_num(pw)),
                    None => n,
                })
            }
            Ast::Field(_, f) => Err(format!("exec-read: there is no `.{f}` of an array")),
            Ast::Index(a, i) => {
                let x = self.lower_p(sc, pvs, None, a)?;
                let idx = self.lower_p(sc, pvs, None, i)?;
                Ok(match self.packed_width(sc, pvs, a) {
                    Some(pw) => element_of(sc, x, pw, idx),
                    None => slist(vec![atom("index"), x, idx]),
                })
            }
            Ast::Slice(a, lo, hi) => {
                let u = self.type_of(sc, a);
                let x = self.lower_p(sc, pvs, None, a)?;
                let (mut l, mut h) = (self.lower_p(sc, pvs, None, lo)?, self.lower_p(sc, pvs, None, hi)?);
                let pw = self.packed_width(sc, pvs, a);
                if let Some(pw) = pw {
                    let at = |y: SExpr| match number_of(&y) {
                        Some(k) => s_num_big(&(k * pw)),
                        None => s_bin("*", s_num(pw), y),
                    };
                    (l, h) = (at(l), at(h));
                }
                adapt_arr(want, &u, pw.is_some(), slist(vec![atom("slice"), x, l, h]))
            }
            Ast::If(c, a, b) => {
                let lc = Self::as_prop_sexpr(self.lower_p(sc, pvs, None, c)?);
                let arm_want = want.or_else(|| (t.is_arr() && (self.is_packed(pvs, a) || self.is_packed(pvs, b))).then_some(&t));
                let mut x = self.lower_p(sc, pvs, arm_want, a)?;
                let mut y = self.lower_p(sc, pvs, arm_want, b)?;
                if t == Ty::Bool && (Self::is_prop_sexpr(&x) || Self::is_prop_sexpr(&y)) {
                    x = Self::as_prop_sexpr(x);
                    y = Self::as_prop_sexpr(y);
                }
                Ok(slist(vec![atom("ifx"), lc, x, y]))
            }
            Ast::Each(body, v, lo, hi) => {
                let mut pvs2 = pvs.clone();
                pvs2.remove(v);
                let x = self.lower_p(&with_name(sc, v, Ty::Nat), &pvs2, None, body)?;
                let raw = slist(vec![atom("each"), x, atom(v), self.lower_p(sc, pvs, None, lo)?, self.lower_p(sc, pvs, None, hi)?]);
                Ok(match want.and_then(Ty::pack_width) {
                    Some(pw) => le_bytes(pw, raw),
                    None => raw,
                })
            }
            Ast::List(es) => {
                let xs = es.iter().map(|e| self.lower_p(sc, pvs, None, e)).collect::<Result<Vec<_>, _>>()?;
                let raw = tagged("list", xs);
                Ok(match want.and_then(Ty::pack_width) {
                    Some(pw) => le_bytes(pw, raw),
                    None => raw,
                })
            }
            Ast::With(a, ps) => {
                let u = self.type_of(sc, a);
                let x = self.lower_p(sc, pvs, None, a)?;
                let mut puts = Vec::with_capacity(ps.len());
                for (k, v) in ps {
                    puts.push((self.lower_p(sc, pvs, None, k)?, self.lower_p(sc, pvs, None, v)?));
                }
                let pw = self.packed_width(sc, pvs, a);
                let res = match pw {
                    Some(pw) => with_bytes(sc, x, pw, puts),
                    None => tagged("with", std::iter::once(x).chain(puts.into_iter().flat_map(|(k, v)| [k, v])).collect()),
                };
                adapt_arr(want, &u, pw.is_some(), res)
            }
            Ast::Let(x, ty, rhs, rest) => {
                let vt = ty.clone().unwrap_or_else(|| self.type_of(sc, rhs));
                let gx = self.lower_p(sc, pvs, ty.as_ref(), rhs)?;
                let vp = ty.as_ref().map_or_else(|| self.is_packed(pvs, rhs), |t| t.pack_width().is_some());
                let mut pvs2 = pvs.clone();
                if vp { pvs2.insert(x.clone()); } else { pvs2.remove(x); }
                let gy = self.lower_p(&with_name(sc, x, vt), &pvs2, want, rest)?;
                Ok(slist(vec![atom("let"), atom(x), gx, gy]))
            }
            Ast::Call(f, args) => self.call(sc, pvs, f, args, want, t),
        }
    }

    fn operation(&self, sc: &Scope, pvs: &HashSet<String>, op: &str, a: &Ast, b: &Ast, t: Ty) -> Result<SExpr, String> {
        let x = self.lower_p(sc, pvs, None, a)?;
        let y = self.lower_p(sc, pvs, None, b)?;
        if is_test(op) {
            return Ok(match op {
                "&&" => slist(vec![atom("ifx"), Self::as_prop_sexpr(x), Self::as_prop_sexpr(y), s_bin("==", s_num(0), s_num(1))]),
                "||" => slist(vec![atom("ifx"), Self::as_prop_sexpr(x), s_bin("==", s_num(0), s_num(0)), Self::as_prop_sexpr(y)]),
                _ => s_bin(op, x, y),
            });
        }
        match op {
            "+%" => Ok(match t {
                Ty::Int(32) => s_bin("+32", x, y),
                Ty::Int(64) => s_bin("+64", x, y),
                Ty::Int(w) => s_bin("%", s_bin("+", x, y), s_num_big(&two_to(w))),
                _ => s_bin("+64", x, y),
            }),
            "-%" => Ok(match t {
                Ty::Int(32) => s_bin("-32", x, y),
                Ty::Int(64) => s_bin("-64", x, y),
                Ty::Int(w) => {
                    let m = s_num_big(&two_to(w));
                    s_bin("%", s_bin("-", s_bin("+", x, m.clone()), s_bin("%", y, m.clone())), m)
                }
                _ => s_bin("-64", x, y),
            }),
            "*%" => Ok(match t {
                Ty::Int(32) => s_bin("*32", x, y),
                Ty::Int(64) => s_bin("*%", x, y),
                Ty::Int(w) => s_bin("%", s_bin("*", x, y), s_num_big(&two_to(w))),
                _ => s_bin("*%", x, y),
            }),
            ">>>" => match t {
                Ty::Int(32) => Ok(s_bin(">>>32", x, y)),
                Ty::Int(64) => Ok(s_bin(">>>", x, y)),
                _ => Err("exec-read: >>> turns a u32 or u64".to_string()),
            },
            ">>" => match const_of(b).and_then(|k| k.to_u32()) {
                Some(k) if t == Ty::Int(32) && k < 32 => Ok(s_bin(">>32", x, s_num(k as u64))),
                Some(k) if k <= 64 => Ok(s_bin("/", x, s_num_big(&two_to(k)))),
                Some(_) => Err("exec-read: >> shift exceeds 64 bits".to_string()),
                None => Err("exec-read: >> requires a constant shift".to_string()),
            },
            "<<" => match const_of(b).and_then(|k| k.to_u32()) {
                Some(k) if k <= 64 => Ok(s_bin("*", x, s_num_big(&two_to(k)))),
                Some(_) => Err("exec-read: << shift exceeds 64 bits".to_string()),
                None => Err("exec-read: << requires a constant shift".to_string()),
            },
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" => Ok(s_bin(op, x, y)),
            _ => Err(format!("exec-read: unknown binary op `{op}`")),
        }
    }

    fn call(&self, sc: &Scope, pvs: &HashSet<String>, f: &str, args: &[Ast], want: Option<&Ty>, t: Ty) -> Result<SExpr, String> {
        match (f, args) {
            ("old", [a]) => self.lower_p(sc, pvs, want, a),
            ("u8" | "u16", [a]) => {
                let w = if f == "u8" { 8 } else { 16 };
                Ok(s_bin("%", self.lower_p(sc, pvs, None, a)?, s_num_big(&two_to(w))))
            }
            ("u32", [a]) => {
                if let Ast::Bin(op, x, n) = a {
                    if op == "<<" {
                        if let Some(k @ 0..=31) = const_of(n).and_then(|k| k.to_u32()) {
                            return Ok(s_bin("*32", self.lower_p(sc, pvs, None, x)?, s_num_big(&two_to(k))));
                        }
                    }
                }
                Ok(s_call("word", vec![self.lower_p(sc, pvs, None, a)?]))
            }
            ("u64", [a]) => {
                let x = self.lower_p(sc, pvs, None, a)?;
                Ok(if self.fits_u64(sc, a) { x } else { s_call("counter", vec![x]) })
            }
            ("select", [c, a, b]) => {
                let lc = Self::as_prop_sexpr(self.lower_p(sc, pvs, None, c)?);
                let arm_want = want.or_else(|| (t.is_arr() && (self.is_packed(pvs, a) || self.is_packed(pvs, b))).then_some(&t));
                Ok(slist(vec![atom("ifx"), lc, self.lower_p(sc, pvs, arm_want, a)?, self.lower_p(sc, pvs, arm_want, b)?]))
            }
            ("lo" | "hi" | "counter" | "words" | "bytes_of", [a]) => {
                let res = s_call(f, vec![self.lower_p(sc, pvs, None, a)?]);
                if matches!(f, "words" | "bytes_of") { adapt_arr(want, &t, false, res) } else { Ok(res) }
            }
            ("le_bytes", [w, xs]) => {
                let res = if let (Some(n), Some(pw)) = (const_of(w).and_then(|n| n.to_u64()), self.packed_width(sc, pvs, xs)) {
                    if n == pw {
                        self.lower_p(sc, pvs, None, xs)?
                    } else {
                        return Err("exec-read: `le_bytes` width does not match byte-packed array".to_string());
                    }
                } else {
                    s_call("le_bytes", vec![self.lower_p(sc, pvs, None, w)?, self.lower_p(sc, pvs, None, xs)?])
                };
                adapt_arr(want, &Ty::Arr(Box::new(Ty::Int(8)), None), false, res)
            }
            ("old" | "u8" | "u16" | "u32" | "u64" | "select" | "lo" | "hi" | "counter" | "words" | "bytes_of" | "le_bytes", _) => {
                Err(format!("exec-read: `{f}` is given {} arguments", args.len()))
            }
            _ => {
                let Some((ps, rt)) = self.types.get(f) else {
                    return Err(format!("exec-read: unknown function `{f}`"));
                };
                if ps.len() != args.len() {
                    return Err(format!("exec-read: `{f}` expects {} arguments", ps.len()));
                }
                let mut xs = Vec::with_capacity(args.len());
                for (a, p) in args.iter().zip(ps) {
                    xs.push(self.lower_p(sc, pvs, p.is_arr().then_some(p), a)?);
                }
                adapt_arr(want, rt, rt.pack_width().is_some(), s_call(f, xs))
            }
        }
    }
}

/// An expression and all expressions in it.
pub(crate) fn nodes(e: &Ast) -> Vec<&Ast> {
    let mut out = vec![e];
    match e {
        Ast::Num(_) | Ast::Const(_, _) | Ast::Bool(_) | Ast::Var(_) => {}
        Ast::Un(_, a) | Ast::Field(a, _) => out.extend(nodes(a)),
        Ast::Bin(_, a, b) | Ast::Index(a, b) | Ast::Let(_, _, a, b) => [a, b].iter().for_each(|x| out.extend(nodes(x))),
        Ast::If(a, b, c) | Ast::Slice(a, b, c) | Ast::Each(a, _, b, c) => [a, b, c].iter().for_each(|x| out.extend(nodes(x))),
        Ast::Call(_, es) | Ast::List(es) => es.iter().for_each(|x| out.extend(nodes(x))),
        Ast::With(a, ps) => {
            out.extend(nodes(a));
            ps.iter().for_each(|(k, v)| [k, v].iter().for_each(|x| out.extend(nodes(x))));
        }
    }
    out
}

/// The constants and definitions with which a contract begins. From its line on, a constant's name is read as the
/// number and the type it stands for; so nothing else can have that name.
pub(crate) fn parse_defs(p: &mut Parser) -> Result<Vec<SpecFnRaw>, String> {
    let mut fns: Vec<SpecFnRaw> = Vec::new();
    loop {
        if matches!(p.peek(), Tok::Ident(s) if s == "spec") {
            let f = p.parse_spec_fn()?;
            if fns.iter().any(|g| g.name == f.name) {
                return Err(format!("exec-read: duplicate `spec fn {}`", f.name));
            }
            let taken = ["old", "bits", "select", "u8", "u16", "u32", "u64"];
            if OWN_BUILTINS.contains(&f.name.as_str()) || taken.contains(&f.name.as_str()) {
                return Err(format!("exec-read: `{}` has a meaning already", f.name));
            }
            fns.push(f);
        } else if p.eat_kw("const") {
            let name = p.expect_ident()?;
            p.expect_sym(":")?;
            let ty = Ty::named(&p.expect_ident()?);
            p.expect_sym("=")?;
            let e = p.parse_expr()?;
            let k = const_of(&e).ok_or_else(|| format!("exec-read: the constant `{name}` is no number"))?;
            for t in &mut p.toks[p.pos..] {
                if *t == Tok::Ident(name.clone()) {
                    *t = Tok::Const(k.clone(), ty.clone());
                }
            }
        } else {
            return Ok(fns);
        }
    }
}

/// Build the `Defs` type table from parsed `spec fn` signatures.
pub(crate) fn def_types(raw_fns: &[SpecFnRaw]) -> Defs {
    let types = raw_fns
        .iter()
        .map(|f| (f.name.clone(), (f.params.iter().map(|(_, t)| t.clone()).collect(), f.ret_ty.clone())))
        .collect();
    Defs { types }
}

/// Each definition as the verifier reads it.
pub(crate) fn lower_defs(ds: &Defs, raw_fns: &[SpecFnRaw]) -> Result<HashMap<String, DefDecl>, String> {
    let mut defs = HashMap::new();
    for f in raw_fns {
        let sc: Scope = f.params.iter().cloned().collect();
        let body = ds.lower(&sc, f.ret_ty.is_arr().then_some(&f.ret_ty), &f.body)?;
        defs.insert(f.name.clone(), DefDecl { params: f.params.iter().map(|(n, _)| n.clone()).collect(), body });
    }
    Ok(defs)
}

pub fn parse_exec(arm64: bool, bytes: &[u8]) -> Result<(HashMap<String, DefDecl>, ExecSpec), String> {
    let text = std::str::from_utf8(bytes)
        .map_err(|_| "exec-read: `.acc` is not valid UTF-8".to_string())?;
    let toks = tokenize(text)?;
    let mut p = Parser { toks, pos: 0 };
    let raw_fns = parse_defs(&mut p)?;
    let (max_stdin, stack, needs, out_ast) = p.parse_exec_block()?;
    if *p.peek() != Tok::Eof {
        return Err(format!("exec-read: text after the `executable` block: {:?}", p.peek()));
    }
    let ds = def_types(&raw_fns);
    let defs = lower_defs(&ds, &raw_fns)?;
    let bytes_ty = Ty::bytes();
    let stdin: Scope = HashMap::from([("stdin".to_string(), bytes_ty.clone())]);
    let out_expr = ds.lower(&stdin, Some(&bytes_ty), &out_ast)?;
    if !closed_defs(&defs, &out_expr) {
        return Err("exec-read: contract uses a definition that is not in it".to_string());
    }
    Ok((
        defs,
        ExecSpec {
            arm64,
            stack,
            max_stdin,
            out_expr,
            needs,
        },
    ))
}

pub const OWN_BUILTINS: &[&str] = &[
    "len",
    "word",
    "counter",
    "lo",
    "hi",
    "words",
    "bytes_of",
    "le_bytes",
];

pub fn closed_sexpr(names: &HashSet<String>, e: &SExpr) -> bool {
    let Some(items) = e.as_list() else {
        return true;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return false;
    };
    match head {
        "num" | "name" => true,
        "call" => {
            let Some(f) = items.get(1).and_then(SExpr::as_atom) else {
                return false;
            };
            (OWN_BUILTINS.contains(&f) || names.contains(f))
                && items[2..].iter().all(|a| closed_sexpr(names, a))
        }
        "bin" => items.len() == 4 && closed_sexpr(names, &items[2]) && closed_sexpr(names, &items[3]),
        "ifx" | "slice" => {
            items.len() == 4
                && closed_sexpr(names, &items[1])
                && closed_sexpr(names, &items[2])
                && closed_sexpr(names, &items[3])
        }
        "index" => items.len() == 3 && closed_sexpr(names, &items[1]) && closed_sexpr(names, &items[2]),
        "list" | "with" => items[1..].iter().all(|a| closed_sexpr(names, a)),
        "let" => items.len() == 4 && closed_sexpr(names, &items[2]) && closed_sexpr(names, &items[3]),
        "each" => {
            items.len() == 5
                && closed_sexpr(names, &items[1])
                && closed_sexpr(names, &items[3])
                && closed_sexpr(names, &items[4])
        }
        _ => false,
    }
}

pub fn closed_defs(defs: &HashMap<String, DefDecl>, out_expr: &SExpr) -> bool {
    let names: HashSet<String> = defs.keys().cloned().collect();
    closed_sexpr(&names, out_expr) && defs.values().all(|d| closed_sexpr(&names, &d.body))
}
