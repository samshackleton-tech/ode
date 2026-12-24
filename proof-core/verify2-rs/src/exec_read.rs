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
                "==" | "!=" | "<=" | ">=" | "<<" | ">>" | "++" | ".." | "->" | "+%" | "-%" | "*%" | "&&" | "||"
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

    /// A range after a type of a definition: what it is used with, or gives, lies there. That changes no value.
    fn skip_range(&mut self) -> Result<(), String> {
        if self.eat_kw("in") {
            self.parse_range()?;
        }
        Ok(())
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
            if matches!(op.as_str(), ">>>" | "<<<" | ">>" | "<<") {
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
            if matches!(op.as_str(), "+" | "-" | "+%" | "-%" | "++") {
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
                self.skip_range()?;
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
        self.skip_range()?;
        while self.eat_kw("requires") || self.eat_kw("decreases") {
            let _ = self.parse_expr()?;
            while self.eat_sym(",") {
                let _ = self.parse_expr()?;
            }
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

// What an expression is, and the form in which the verifier holds it (as in `ExecRead.lean` and `lang/ode2_ocl.py`;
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    Number,
    Word,
    Counter,
    Any,
    Numbers,
    Words,
    Counters,
    Bytes,
    Lists(Box<Form>),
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
    /// Whether the elements, or the number, that a value of this type comes to can be 32-bit words.
    fn on_words(&self) -> bool {
        match self {
            Ty::Arr(e, _) => e.on_words(),
            t => matches!(t, Ty::Int(32) | Ty::Lit | Ty::Nat),
        }
    }
    fn wide(&self) -> bool {
        matches!(self.elem(), Ty::Int(16) | Ty::Int(32) | Ty::Int(64))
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
    /// The form in which a definition on numbers takes a value of this type.
    pub(crate) fn usual(&self) -> Form {
        match self {
            Ty::Arr(e, _) => match &**e {
                Ty::Arr(_, _) => Form::Lists(Box::new(e.usual())),
                Ty::Int(32) => Form::Words,
                Ty::Int(16) | Ty::Int(64) => Form::Bytes,
                _ => Form::Numbers,
            },
            _ => Form::Number,
        }
    }
    /// The form in which it gives one: an array of wider elements as their bytes.
    fn given(&self) -> Form {
        if self.is_word_array() { Form::Bytes } else { self.usual() }
    }
}

impl Form {
    fn one(&self) -> Form {
        match self {
            Form::Words => Form::Word,
            Form::Counters => Form::Counter,
            Form::Lists(f) => (**f).clone(),
            _ => Form::Number,
        }
    }
    fn all(self) -> Form {
        match self {
            Form::Word => Form::Words,
            Form::Counter => Form::Counters,
            Form::Number | Form::Any => Form::Numbers,
            f => Form::Lists(Box::new(f)),
        }
    }
}

/// What a value is to the verifier, its type and its form.
#[derive(Clone, Debug)]
pub(crate) struct Got {
    pub x: SExpr,
    pub t: Ty,
    pub form: Form,
}

fn got(x: SExpr, t: Ty, form: Form) -> Got {
    Got { x, t, form }
}

fn two_to(w: u32) -> BigUint {
    BigUint::from(1u32) << w
}

fn le_bytes(n: u32, x: SExpr) -> SExpr {
    s_call("le_bytes", vec![s_num(n as u64), x])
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

/// One number in another form.
fn one_form(want: &Form, have: &Form, x: SExpr) -> Result<SExpr, String> {
    if want == have || *want == Form::Any || *have == Form::Any {
        return Ok(x);
    }
    let halves = match have {
        Form::Word => Some(vec![x.clone()]),
        Form::Counter => Some(vec![s_call("lo", vec![x.clone()]), s_call("hi", vec![x.clone()])]),
        _ => None,
    };
    let number = match halves {
        Some(ws) => s_call("number.le", vec![s_call("bytes_of", vec![tagged("list", ws)])]),
        None => x,
    };
    match want {
        Form::Word => Ok(s_call("word", vec![number])),
        Form::Counter => Ok(s_call("counter", vec![number])),
        Form::Number => Ok(number),
        _ => Err("exec-read: an array is needed here, not a number".to_string()),
    }
}

/// A list written out, each of its elements in another form.
fn itemwise(want: &Form, have: &Form, x: &SExpr) -> Result<Option<SExpr>, String> {
    if let Some(items) = parts(x, "list") {
        let ys = items.iter().map(|y| one_form(want, have, y.clone())).collect::<Result<Vec<_>, _>>()?;
        return Ok(Some(tagged("list", ys)));
    }
    if let Some(p) = parts(x, "each") {
        return Ok(Some(tagged("each", vec![one_form(want, have, p[0].clone())?, p[1].clone(), p[2].clone(), p[3].clone()])));
    }
    Ok(None)
}

/// The same value in another form.
pub(crate) fn to_form(want: &Form, g: Got) -> Result<Got, String> {
    if *want == g.form || *want == Form::Any || g.form == Form::Any {
        return Ok(g);
    }
    let Got { x, t, form: have } = g;
    if !t.is_arr() {
        let y = one_form(want, &have, x)?;
        return Ok(got(y, t, want.clone()));
    }
    let apart = || "exec-read: the elements of an array are needed one by one here, where the contract has them only together".to_string();
    let y = match (want, &have) {
        (Form::Lists(_), _) | (_, Form::Lists(_)) => return Err("exec-read: arrays of arrays of two kinds meet here".to_string()),
        (Form::Bytes, Form::Words) => s_call("bytes_of", vec![x]),
        (Form::Bytes, Form::Numbers) => match t.elem() {
            Ty::Int(8) => x,
            Ty::Int(w) => le_bytes(w / 8, x),
            _ => return Err("exec-read: how wide are the elements of this array? Say it: `u32(...)`".to_string()),
        },
        (Form::Bytes, Form::Counters) => le_bytes(8, itemwise(&Form::Number, &Form::Counter, &x)?.ok_or_else(apart)?),
        (Form::Numbers, Form::Bytes) if *t.elem() == Ty::Int(8) => x,
        (Form::Numbers, Form::Bytes) => return Err(apart()),
        (Form::Numbers, _) => match itemwise(&Form::Number, &have.one(), &x)? {
            Some(y) => y,
            None if *t.elem() == Ty::Int(8) => x,
            None => return Err(apart()),
        },
        (Form::Words, Form::Bytes) => s_call("words", vec![x]),
        (Form::Words, _) => match itemwise(&Form::Word, &have.one(), &x)? {
            Some(y) => y,
            None => s_call("words", vec![le_bytes(4, x)]),
        },
        _ => return Err("exec-read: a number is needed here, not an array".to_string()),
    };
    Ok(got(y, t, want.clone()))
}

/// A value given for an array of type `t`, in the form in which that array is held. An array of wider elements may be
/// given by its bytes: a value of as many `u8` as that.
pub(crate) fn held(g: Got, t: &Ty, form: &Form) -> Result<SExpr, String> {
    let (Ty::Arr(ue, un), Ty::Arr(te, tn)) = (&g.t, t) else {
        return Err("exec-read: an array is needed here".to_string());
    };
    if **te == Ty::Int(8) && g.t.wide() && (g.form != Form::Numbers || (un.is_some() && tn.is_some() && un != tn)) {
        return Ok(to_form(&Form::Bytes, g)?.x);
    }
    let g = if **te != Ty::Int(8) && **ue == Ty::Int(8) && (un.is_none() || un != tn) {
        got(g.x, t.clone(), Form::Bytes)
    } else if g.form == Form::Numbers || ue == te || matches!(**ue, Ty::Lit | Ty::Nat) {
        got(g.x, t.clone(), g.form)
    } else {
        return Err("exec-read: an array of elements of another width is needed here".to_string());
    };
    Ok(to_form(form, g)?.x)
}

/// Values of one type, all brought into one form; and that form.
fn alike(gs: Vec<Got>, t: &Ty, words: bool) -> Result<(Vec<SExpr>, Form), String> {
    // An array of elements of another width than those of `t` is first brought to numbers, which keep their values.
    let gs = gs
        .into_iter()
        .map(|g| {
            if t.is_arr() && g.t.is_arr() && g.form != Form::Numbers && g.t.elem() != t.elem() && !matches!(g.t.elem(), Ty::Lit | Ty::Nat) {
                Ok(got(to_form(&Form::Numbers, g)?.x, t.clone(), Form::Numbers))
            } else {
                Ok(g)
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    if let Some(first) = gs.first() {
        if gs.iter().all(|g| g.form == first.form) {
            let form = first.form.clone();
            return Ok((gs.into_iter().map(|g| g.x).collect(), form));
        }
    }
    let has = |f: Form| gs.iter().any(|g| g.form == f);
    let form = match t {
        Ty::Arr(e, _) if **e == Ty::Int(8) => Form::Numbers,
        Ty::Arr(e, _) if e.is_arr() => t.usual(),
        Ty::Arr(e, _) => if t.on_words() && (has(Form::Words) || **e == Ty::Int(32)) { Form::Words } else { Form::Bytes },
        _ => if t.on_words() && (words || has(Form::Word)) { Form::Word } else { Form::Number },
    };
    let mut xs = Vec::with_capacity(gs.len());
    for mut g in gs {
        if g.t.is_arr() && (g.form == Form::Numbers || matches!(g.t.elem(), Ty::Lit | Ty::Nat)) {
            g.t = t.clone();
        }
        xs.push(to_form(&form, g)?.x);
    }
    Ok((xs, form))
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

/// A name stands for a value of a type, in a form, and no greater than a number if one is known.
pub(crate) type Scope = HashMap<String, (Ty, Form, Option<BigUint>)>;

fn with_name(sc: &Scope, x: &str, t: Ty, form: Form, most: Option<BigUint>) -> Scope {
    let mut inner = sc.clone();
    inner.remove(&format!("{x}.len"));
    inner.insert(x.to_string(), (t, form, most));
    inner
}

/// A name that no name in scope has.
fn fresh(sc: &Scope, k: usize) -> String {
    let names = sc.keys().filter(|x| !x.contains('.')).count(); // (`a.len` is no name of its own: `lower`)
    let mut nm = format!("v_{}", names + k);
    while sc.contains_key(&nm) {
        nm.push('_');
    }
    nm
}

/// An element of an array: of one held as bytes, the number that its bytes are.
fn element(sc: &Scope, g: Got, i: SExpr) -> Got {
    let e = g.t.elem().clone();
    let w = match (&g.form, &e) {
        (Form::Bytes, Ty::Int(w)) if *w != 8 => *w,
        _ => {
            let form = g.form.one();
            return got(slist(vec![atom("index"), g.x, i]), e, form);
        }
    };
    let n = (w / 8) as u64;
    let named = parts(&g.x, "name").is_some();
    let nm = fresh(sc, 0);
    let base = if named { g.x.clone() } else { s_name(&nm) };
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
    let x = if named { sum } else { slist(vec![atom("let"), atom(&nm), g.x, sum]) };
    got(x, e, Form::Number)
}

/// An array held as its bytes, with some of its elements replaced: each by the bytes of the new one.
fn with_bytes(sc: &Scope, x: SExpr, w: u32, puts: Vec<(SExpr, SExpr)>) -> SExpr {
    let n = (w / 8) as u64;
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

/// The definitions: what each takes, in which form, and gives; and which of them work on words.
pub(crate) struct Defs {
    pub types: HashMap<String, (Vec<(Ty, Form)>, Ty)>,
    pub on_words: HashSet<String>,
}

impl Defs {
    fn type_of(&self, sc: &Scope, e: &Ast) -> Ty {
        match e {
            Ast::Num(_) => Ty::Lit,
            Ast::Const(_, t) => t.clone(),
            Ast::Bool(_) => Ty::Bool,
            Ast::Var(x) => sc.get(x).map_or(Ty::Lit, |v| v.0.clone()),
            Ast::Un(op, a) => if op == "!" { Ty::Bool } else { self.type_of(sc, a) },
            Ast::Bin(op, a, b) => match op.as_str() {
                op if is_test(op) => Ty::Bool,
                "<<" | ">>" => self.type_of(sc, a),
                ">>>" => Ty::Int(32),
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
                let inner = with_name(sc, v, Ty::Nat, Form::Number, None);
                Ty::arr(self.type_of(&inner, body), length_of(lo, hi))
            }
            Ast::List(es) => {
                let t = es.iter().fold(Ty::Lit, |t, e| t.wider(&self.type_of(sc, e)));
                Ty::arr(t, Some(es.len() as u64))
            }
            Ast::If(_, a, b) => self.type_of(sc, a).wider(&self.type_of(sc, b)),
            Ast::Let(x, ty, rhs, rest) => {
                let t = ty.clone().unwrap_or_else(|| self.type_of(sc, rhs));
                self.type_of(&with_name(sc, x, t, Form::Any, None), rest)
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
                        "lo" | "hi" | "word" | "rotr" | "rotl" => Ty::Int(32),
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

    /// A number that `e` cannot exceed, if one is plain.
    fn most(&self, sc: &Scope, e: &Ast) -> Option<BigUint> {
        let whole = |t: Ty| if let Ty::Int(w) = t { Some(two_to(w) - 1u32) } else { None };
        match e {
            Ast::Num(k) | Ast::Const(k, _) => Some(k.clone()),
            Ast::Var(x) => sc.get(x).and_then(|(t, _, m)| m.clone().or_else(|| whole(t.clone()))),
            Ast::Field(_, f) if f == "len" => Some(two_to(63) - 1u32),
            Ast::Bin(op, a, b) => {
                let (x, y) = (self.most(sc, a), self.most(sc, b));
                match op.as_str() {
                    "%" => match &**b {
                        Ast::Num(m) if *m != BigUint::from(0u32) => Some(m - 1u32),
                        _ => x,
                    },
                    "-" | "/" | ">>" => x,
                    "&" => match (x, y) {
                        (Some(p), Some(q)) => Some(p.min(q)),
                        (p, q) => p.or(q),
                    },
                    "+%" | "-%" | "*%" | ">>>" => whole(self.type_of(sc, e)),
                    _ => {
                        let (p, q) = (x?, y?);
                        match op.as_str() {
                            "+" => Some(p + q),
                            "*" => Some(p * q),
                            "<<" => Some(p << q.to_u32().unwrap_or(64).min(64)),
                            "|" | "^" => Some(two_to(p.bits().max(q.bits()) as u32) - 1u32),
                            _ => None,
                        }
                    }
                }
            }
            Ast::If(_, a, b) => Some(self.most(sc, a)?.max(self.most(sc, b)?)),
            e => whole(self.type_of(sc, e)),
        }
    }

    pub(crate) fn number(&self, sc: &Scope, e: &Ast) -> Result<SExpr, String> {
        if let Ast::Call(f, args) = e {
            if f == "counter" && args.len() == 1 {
                let x = self.number(sc, &args[0])?; // (as a number, a counter is its 64 bits)
                let fits = self.most(sc, &args[0]).map_or(false, |k| k < two_to(64));
                return Ok(if fits { x } else { s_bin("%", x, s_num_big(&two_to(64))) });
            }
        }
        Ok(to_form(&Form::Number, self.lower(sc, false, e)?)?.x)
    }

    /// `e` where its low 64 bits are enough: a counter with numbers added is still a counter.
    fn low64(&self, sc: &Scope, e: &Ast) -> Result<Got, String> {
        if let Ast::Bin(op, a, b) = e {
            let g = if op == "+" { self.low64(sc, a)? } else { self.lower(sc, false, e)? };
            return match (op == "+", &g.form) {
                (true, Form::Counter) => Ok(got(s_bin("+", g.x, self.number(sc, b)?), g.t, Form::Counter)),
                (true, _) => self.lower(sc, false, e),
                _ => Ok(g),
            };
        }
        self.lower(sc, false, e)
    }

    fn all(&self, sc: &Scope, words: bool, es: &[Ast]) -> Result<Vec<Got>, String> {
        es.iter().map(|e| self.lower(sc, words, e)).collect()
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
        e
    }

    fn choice(&self, sc: &Scope, on: bool, c: &Ast, a: &Ast, b: &Ast, t: Ty) -> Result<Got, String> {
        let lc = Self::as_prop_sexpr(self.number(sc, c)?);
        let sides = vec![self.lower(sc, on, a)?, self.lower(sc, on, b)?];
        let words = sides.iter().any(|g| g.form == Form::Word);
        let (mut xs, form) = alike(sides, &t, words)?;
        if t == Ty::Bool && xs.len() == 2 && (Self::is_prop_sexpr(&xs[0]) || Self::is_prop_sexpr(&xs[1])) {
            let b_e = Self::as_prop_sexpr(xs.pop().unwrap());
            let a_e = Self::as_prop_sexpr(xs.pop().unwrap());
            xs.push(a_e);
            xs.push(b_e);
        }
        xs.insert(0, lc);
        Ok(got(tagged("ifx", xs), t, form))
    }

    /// `words`: work out values of 32 bits on words (the value is the same as on numbers).
    pub(crate) fn lower(&self, sc: &Scope, words: bool, e: &Ast) -> Result<Got, String> {
        let t = self.type_of(sc, e);
        let on = words && t.on_words();
        match e {
            Ast::Num(k) if words => Ok(got(s_call("word", vec![s_num_big(k)]), Ty::Lit, Form::Word)),
            Ast::Num(k) => Ok(got(s_num_big(k), Ty::Lit, Form::Number)),
            Ast::Const(k, _) => Ok(got(s_num_big(k), t, Form::Number)),
            Ast::Bool(b) => Ok(got(s_num(*b as u64), Ty::Bool, Form::Number)),
            Ast::Var(x) => {
                let (u, form, _) = sc.get(x).ok_or_else(|| format!("exec-read: unknown name `{x}`"))?;
                Ok(got(s_name(x), u.clone(), form.clone()))
            }
            Ast::Un(op, a) if op == "!" => {
                let c = Self::as_prop_sexpr(self.number(sc, a)?);
                let x = slist(vec![atom("ifx"), c, s_bin("==", s_num(0), s_num(1)), s_bin("==", s_num(0), s_num(0))]);
                Ok(got(x, Ty::Bool, Form::Number))
            }
            Ast::Un(op, a) if op == "-" => Ok(got(s_bin("-", s_num(0), self.number(sc, a)?), t, Form::Number)),
            Ast::Un(op, a) if op == "~" => {
                let g = self.lower(sc, on, a)?;
                let w = if let Ty::Int(w) = t { w } else { 64 };
                let ones = s_num_big(&(two_to(w) - 1u32));
                if w == 32 && g.form == Form::Word {
                    return Ok(got(s_bin("^", s_call("word", vec![ones]), g.x), t, Form::Word));
                }
                let (x, form) = if w == 32 { (g.x, g.form) } else { (to_form(&Form::Number, g)?.x, Form::Number) };
                Ok(got(s_bin("^", ones, x), t, form))
            }
            Ast::Un(op, _) => Err(format!("exec-read: unsupported unary op `{op}`")),
            Ast::Bin(op, a, b) => self.operation(sc, op, a, b, t, on),
            Ast::Field(a, f) if f == "len" => {
                // The scope of a function's contract has `a.len` for each argument `a` whose length is an argument, `a_len`.
                if let Ast::Var(x) = &**a {
                    if sc.contains_key(&format!("{x}.len")) {
                        return Ok(got(s_name(&format!("{x}_len")), t, Form::Number));
                    }
                }
                if let Ty::Arr(_, Some(n)) = self.type_of(sc, a) {
                    return Ok(got(s_num(n), t, Form::Number));
                }
                let g = self.lower(sc, false, a)?;
                let n = s_call("len", vec![g.x]);
                let x = match (&g.form, g.t.elem()) {
                    (Form::Bytes, Ty::Int(w)) if *w != 8 => s_bin("/", n, s_num((w / 8) as u64)),
                    _ => n,
                };
                Ok(got(x, t, Form::Number))
            }
            Ast::Field(_, f) => Err(format!("exec-read: there is no `.{f}` of an array")),
            Ast::Index(a, i) => {
                let g = self.lower(sc, on, a)?;
                Ok(element(sc, g, self.number(sc, i)?))
            }
            Ast::Slice(a, lo, hi) => {
                let g = self.lower(sc, on, a)?;
                let (mut l, mut h) = (self.number(sc, lo)?, self.number(sc, hi)?);
                if let (Form::Bytes, Ty::Int(w)) = (&g.form, g.t.elem()) {
                    if *w != 8 {
                        let n = (*w / 8) as u64;
                        let at = |y: SExpr| match number_of(&y) {
                            Some(k) => s_num_big(&(k * n)),
                            None => s_bin("*", s_num(n), y),
                        };
                        (l, h) = (at(l), at(h));
                    }
                }
                Ok(got(slist(vec![atom("slice"), g.x, l, h]), t, g.form))
            }
            Ast::If(c, a, b) => self.choice(sc, on, c, a, b, t),
            Ast::Each(body, v, lo, hi) => {
                let most = self.most(sc, hi).map(|m| if m == BigUint::from(0u32) { m } else { m - 1u32 });
                let g = self.lower(&with_name(sc, v, Ty::Nat, Form::Number, most), on, body)?;
                let x = slist(vec![atom("each"), g.x, atom(v), self.number(sc, lo)?, self.number(sc, hi)?]);
                Ok(got(x, Ty::arr(g.t, length_of(lo, hi)), g.form.all()))
            }
            Ast::List(es) => {
                let (xs, form) = if es.is_empty() { (Vec::new(), Form::Number) } else { alike(self.all(sc, on, es)?, t.elem(), on)? };
                Ok(got(tagged("list", xs), t, form.all()))
            }
            Ast::With(a, ps) => {
                let g = self.lower(sc, on, a)?;
                let one = if g.form == Form::Words { Form::Word } else { Form::Number };
                let mut puts = Vec::with_capacity(ps.len());
                for (k, v) in ps {
                    let v = if one == Form::Word { to_form(&one, self.lower(sc, true, v)?)?.x } else { self.number(sc, v)? };
                    puts.push((self.number(sc, k)?, v));
                }
                let x = match (&g.form, g.t.elem()) {
                    (Form::Bytes, Ty::Int(w)) if *w != 8 => with_bytes(sc, g.x, *w, puts),
                    _ => tagged("with", std::iter::once(g.x).chain(puts.into_iter().flat_map(|(k, v)| [k, v])).collect()),
                };
                Ok(got(x, t, g.form))
            }
            Ast::Let(x, ty, rhs, rest) => {
                let vt = ty.clone().unwrap_or_else(|| self.type_of(sc, rhs));
                let g = self.lower(sc, words && vt.on_words(), rhs)?;
                let vt = if ty.is_some() { vt } else { g.t };
                let r = self.lower(&with_name(sc, x, vt, g.form, self.most(sc, rhs)), words, rest)?;
                Ok(got(slist(vec![atom("let"), atom(x), g.x, r.x]), r.t, r.form))
            }
            Ast::Call(f, args) => self.call(sc, f, args, t, words, on),
        }
    }

    fn operation(&self, sc: &Scope, op: &str, a: &Ast, b: &Ast, t: Ty, on: bool) -> Result<Got, String> {
        if is_test(op) {
            let (l, r) = (self.number(sc, a)?, self.number(sc, b)?);
            let x = match op {
                "&&" => slist(vec![atom("ifx"), Self::as_prop_sexpr(l), Self::as_prop_sexpr(r), s_bin("==", s_num(0), s_num(1))]),
                "||" => slist(vec![atom("ifx"), Self::as_prop_sexpr(l), s_bin("==", s_num(0), s_num(0)), Self::as_prop_sexpr(r)]),
                _ => s_bin(op, l, r),
            };
            return Ok(got(x, Ty::Bool, Form::Number));
        }
        let w = if let Ty::Int(w) = t { w } else { 64 };
        if matches!(op, "+%" | "-%" | "&" | "|" | "^") {
            let (l, r) = (self.lower(sc, on, a)?, self.lower(sc, on, b)?);
            if t == Ty::Int(32) && (l.form == Form::Word || r.form == Form::Word) {
                let x = to_form(&Form::Word, l)?.x;
                let lit = |e: &Ast| match e { Ast::Num(k) | Ast::Const(k, _) => Some(k.clone()), _ => None };
                let (op, y) = match (op, lit(b)) {
                    // (to take a number away is to add another)
                    ("-%", Some(k)) => {
                        let m = two_to(32);
                        ("+", s_call("word", vec![s_num_big(&((&m - k % &m) % &m))]))
                    }
                    (op, _) => (op.trim_end_matches('%'), to_form(&Form::Word, r)?.x),
                };
                return Ok(got(s_bin(op, x, y), t, Form::Word));
            }
            let (x, mut y) = (to_form(&Form::Number, l)?.x, to_form(&Form::Number, r)?.x);
            let m = two_to(w);
            let x = match op {
                "+%" => s_bin("%", s_bin("+", x, y), s_num_big(&m)),
                "-%" => {
                    if self.most(sc, b).map_or(true, |k| k >= m) {
                        y = s_bin("%", y, s_num_big(&m));
                    }
                    s_bin("%", s_bin("-", s_bin("+", x, s_num_big(&m)), y), s_num_big(&m))
                }
                _ => s_bin(op, x, y),
            };
            return Ok(got(x, t, Form::Number));
        }
        if op == ">>>" {
            let l = to_form(&Form::Word, self.lower(sc, true, a)?)?;
            return Ok(got(s_bin(">>>", l.x, self.number(sc, b)?), Ty::Int(32), Form::Word));
        }
        let k = const_of(b).and_then(|k| k.to_u32());
        if op == ">>" && on {
            let l = self.lower(sc, true, a)?;
            if let (Form::Word, Some(k)) = (&l.form, k) {
                if k < 32 {
                    return Ok(got(s_bin(">>", l.x, s_num(k as u64)), t, Form::Word));
                }
            }
        }
        if op == "*%" && t == Ty::Int(32) {
            let lit = |e: &Ast| match e { Ast::Num(k) | Ast::Const(k, _) => Some(k.clone()), _ => None };
            for (e, n) in [(a, b), (b, a)] {
                if let Some(n) = lit(n) {
                    let g = self.lower(sc, on, e)?;
                    if g.form == Form::Word {
                        return Ok(got(s_bin("*", g.x, s_num_big(&n)), t, Form::Word));
                    }
                }
            }
            let (l, r) = (self.lower(sc, on, a)?, self.lower(sc, on, b)?);
            if l.form == Form::Word || r.form == Form::Word {
                let (x, y) = (to_form(&Form::Word, l)?.x, to_form(&Form::Word, r)?.x);
                return Ok(got(s_bin("*", x, y), t, Form::Word));
            }
        }
        let (x, y) = (self.number(sc, a)?, self.number(sc, b)?);
        let x = match (op, k) {
            ("*%", _) if w == 64 => s_bin("*%", x, y),
            // (of two variables, code has the product modulo 2^64; its low bits are the same)
            ("*%", _) => {
                let written = |e: &Ast| matches!(e, Ast::Num(_) | Ast::Const(_, _));
                let times = if written(a) || written(b) { "*" } else { "*%" };
                s_bin("%", s_bin(times, x, y), s_num_big(&two_to(w)))
            }
            ("<<", Some(k)) if k <= 64 => s_bin("*", x, s_num_big(&two_to(k))),
            (">>", Some(k)) if k <= 64 => s_bin("/", x, s_num_big(&two_to(k))),
            _ => s_bin(op, x, y),
        };
        Ok(got(x, t, Form::Number))
    }

    fn call(&self, sc: &Scope, f: &str, args: &[Ast], t: Ty, words: bool, on: bool) -> Result<Got, String> {
        match (f, args) {
            ("old", [a]) => self.lower(sc, words, a),
            ("u8" | "u16" | "u32" | "u64", [a]) => {
                if let ("u32", Ast::Bin(op, x, n)) = (f, a) {
                    if let (true, Some(k @ 0..=31)) = (op == "<<", const_of(n).and_then(|k| k.to_u32())) {
                        let g = self.lower(sc, words, x)?;
                        if g.form == Form::Word {
                            return Ok(got(s_bin("*", g.x, s_num_big(&two_to(k))), t, Form::Word));
                        }
                    }
                }
                let g = self.lower(sc, false, a)?;
                if f == "u32" && g.form == Form::Word {
                    return Ok(got(g.x, t, Form::Word));
                }
                let x = to_form(&Form::Number, g)?.x;
                if f == "u32" && words {
                    return Ok(got(s_call("word", vec![x]), t, Form::Word));
                }
                let w = if let Ty::Int(w) = t { w } else { 64 };
                let fits = f == "u64" && self.most(sc, a).map_or(false, |k| k < two_to(64));
                Ok(got(if fits { x } else { s_bin("%", x, s_num_big(&two_to(w))) }, t, Form::Number))
            }
            ("select", [c, a, b]) => self.choice(sc, on, c, a, b, t),
            ("words", [a]) => Ok(got(s_call(f, vec![held(self.lower(sc, false, a)?, &Ty::bytes(), &Form::Numbers)?]), t, Form::Words)),
            ("lo" | "hi", [a]) => Ok(got(s_call(f, vec![to_form(&Form::Counter, self.low64(sc, a)?)?.x]), t, Form::Word)),
            ("counter", [a]) => {
                let g = self.low64(sc, a)?;
                let x = if g.form == Form::Counter { g.x } else { to_form(&Form::Number, g)?.x };
                Ok(got(s_call(f, vec![x]), t, Form::Counter))
            }
            ("bytes_of", [a]) => Ok(got(s_call(f, vec![to_form(&Form::Words, self.lower(sc, true, a)?)?.x]), t, Form::Numbers)),
            ("le_bytes", [w, xs]) => {
                let g = self.lower(sc, false, xs)?;
                if let Some(n) = const_of(w).and_then(|n| n.to_u32()) {
                    if g.form != Form::Numbers && *g.t.elem() == Ty::Int(8 * n) {
                        return Ok(got(to_form(&Form::Bytes, g)?.x, t, Form::Numbers));
                    }
                }
                Ok(got(s_call(f, vec![self.number(sc, w)?, to_form(&Form::Numbers, g)?.x]), t, Form::Numbers))
            }
            ("old" | "u8" | "u16" | "u32" | "u64" | "select" | "lo" | "hi" | "counter" | "words" | "bytes_of" | "le_bytes", _) => {
                Err(format!("exec-read: `{f}` is given {} arguments", args.len()))
            }
            _ => {
                let Some((ps, rt)) = self.types.get(f) else {
                    let xs = self.all(sc, words, args)?.into_iter().map(|g| g.x).collect();
                    return Ok(got(s_call(f, xs), t, Form::Any));
                };
                if ps.len() != args.len() {
                    return Err(format!("exec-read: `{f}` expects {} arguments", ps.len()));
                }
                let mut xs = Vec::with_capacity(args.len());
                for (a, (p, form)) in args.iter().zip(ps) {
                    if *form == Form::Number {
                        xs.push(self.number(sc, a)?);
                        continue;
                    }
                    let g = if *form == Form::Counter { self.low64(sc, a)? } else { self.lower(sc, matches!(form, Form::Word | Form::Words), a)? };
                    xs.push(if !p.is_arr() {
                        to_form(form, g)?.x
                    } else if *p.elem() == Ty::Int(8) && g.t.wide() {
                        to_form(&Form::Bytes, g)?.x // (given where bytes are expected: its bytes)
                    } else {
                        held(g, p, form)?
                    });
                }
                let form = if self.on_words.contains(f) && *rt.elem() == Ty::Int(32) { if rt.is_arr() { Form::Words } else { Form::Word } } else { rt.given() };
                Ok(got(s_call(f, xs), rt.clone(), form))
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

/// Whether the number `x` is used in `e` only for `lo` and `hi`, with numbers added, and by definitions that do no more
/// with it (`counters`): then it can be held as a counter, the two words of 64 bits. `own` is its place in the
/// definition `e`, which may give it on to itself and also needs another use.
fn only_counts(e: &Ast, x: &str, own: &(String, usize), counters: &HashSet<(String, usize)>) -> bool {
    let (uses, again, fine) = counts(nodes(e), x, own, counters);
    fine > 0 && uses == fine + again
}

/// How often `x` is used, how often as the argument `own`, and how often only for the words of a counter.
pub(crate) fn counts(all: Vec<&Ast>, x: &str, own: &(String, usize), counters: &HashSet<(String, usize)>) -> (usize, usize, usize) {
    let is_x = |a: &Ast| matches!(a, Ast::Var(s) if s == x);
    let (mut uses, mut again, mut fine) = (0, 0, 0);
    for n in all {
        uses += is_x(n) as usize;
        let Ast::Call(f, args) = n else { continue };
        for (k, mut a) in args.iter().enumerate() {
            while let Ast::Bin(op, first, _) = a {
                if op != "+" {
                    break;
                }
                a = first;
            }
            let at = (f.clone(), k);
            if is_x(a) && at == *own {
                again += 1;
            } else if is_x(a) && (f == "lo" || f == "hi" || counters.contains(&at)) {
                fine += 1;
            }
        }
    }
    (uses, again, fine)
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
            let taken = ["old", "bits", "select", "rotl", "rotr", "u8", "u16", "u32", "u64"];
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

/// The definitions, ready to use, and which parameters are held as counters.
pub(crate) fn settle(raw_fns: &[SpecFnRaw]) -> (Defs, HashSet<(String, usize)>) {
    // Built-in `words(bytes)` produces word values even with no word parameters (matches `ode2_ocl.py` and `ExecRead.lean`).
    let mut word_fns: HashSet<String> = HashSet::new();
    if !raw_fns.iter().any(|f| f.name == "words") {
        word_fns.insert("words".to_string());
    }
    for f in raw_fns {
        if (f.ret_ty.is_word_array() && f.params.iter().any(|(_, t)| t.is_word_array()))
            || (f.ret_ty == Ty::Int(32)
                && f.params.iter().any(|(_, t)| *t == Ty::Int(32))
                && nodes(&f.body).iter().any(|n| matches!(n, Ast::Bin(op, _, _) if op == ">>>")))
        {
            word_fns.insert(f.name.clone());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for f in raw_fns {
            let calls_one = |n: &&Ast| matches!(n, Ast::Call(g, _) if word_fns.contains(g));
            if !word_fns.contains(&f.name) && f.ret_ty.is_word_array() && nodes(&f.body).iter().any(calls_one) {
                word_fns.insert(f.name.clone());
                changed = true;
            }
        }
    }
    let mut counters: HashSet<(String, usize)> = HashSet::new();
    loop {
        let mut more = Vec::new();
        for f in raw_fns {
            for (k, (x, t)) in f.params.iter().enumerate() {
                let own = (f.name.clone(), k);
                if matches!(t, Ty::Int(64) | Ty::Nat) && !counters.contains(&own) && only_counts(&f.body, x, &own, &counters) {
                    more.push(own);
                }
            }
        }
        if more.is_empty() {
            break;
        }
        counters.extend(more);
    }
    // What a definition takes, each parameter in one form: a definition on words takes a `u32` as a word.
    let takes = |f: &SpecFnRaw| {
        let form = |(k, (_, t)): (usize, &(String, Ty))| {
            let form = if counters.contains(&(f.name.clone(), k)) {
                Form::Counter
            } else if word_fns.contains(&f.name) && *t.elem() == Ty::Int(32) {
                if t.is_arr() { Form::Words } else { Form::Word }
            } else {
                t.usual()
            };
            (t.clone(), form)
        };
        f.params.iter().enumerate().map(form).collect()
    };
    let types = raw_fns.iter().map(|f| (f.name.clone(), (takes(f), f.ret_ty.clone()))).collect();
    (Defs { types, on_words: word_fns }, counters)
}

/// What a definition gives, brought into another form: under its `let`s, which stay first.
fn under_lets(f: &dyn Fn(SExpr) -> Result<SExpr, String>, x: SExpr) -> Result<SExpr, String> {
    match parts(&x, "let") {
        Some([v, a, rest]) => Ok(slist(vec![atom("let"), v.clone(), a.clone(), under_lets(f, rest.clone())?])),
        _ => f(x),
    }
}

/// Each definition as the verifier reads it.
pub(crate) fn lower_defs(ds: &Defs, raw_fns: &[SpecFnRaw]) -> Result<HashMap<String, DefDecl>, String> {
    let mut defs = HashMap::new();
    for f in raw_fns {
        let on = ds.on_words.contains(&f.name);
        let mut sc = Scope::new();
        for ((nm, _), (t, form)) in f.params.iter().zip(&ds.types[&f.name].0) {
            sc.insert(nm.clone(), (t.clone(), form.clone(), None));
        }
        let g = ds.lower(&sc, on, &f.body)?;
        let give = |x: SExpr| {
            let g = got(x, g.t.clone(), g.form.clone());
            if f.ret_ty.is_arr() {
                held(g, &f.ret_ty, &if on { Form::Words } else if *f.ret_ty.elem() == Ty::Int(8) { Form::Numbers } else { Form::Bytes })
            } else {
                Ok(to_form(&if on { Form::Word } else { Form::Number }, g)?.x)
            }
        };
        let body = under_lets(&give, g.x.clone())?;
        defs.insert(f.name.clone(), DefDecl { params: f.params.iter().map(|(n, _)| n.clone()).collect(), body });
    }
    Ok(defs)
}

pub fn parse_exec_ocl(arm64: bool, bytes: &[u8]) -> Result<(HashMap<String, DefDecl>, ExecSpec), String> {
    let text = std::str::from_utf8(bytes)
        .map_err(|_| "exec-read: `.acc` is not valid UTF-8".to_string())?;
    let toks = tokenize(text)?;
    let mut p = Parser { toks, pos: 0 };
    let raw_fns = parse_defs(&mut p)?;
    let (max_stdin, stack, needs, out_ast) = p.parse_exec_block()?;
    if *p.peek() != Tok::Eof {
        return Err(format!("exec-read: text after the `executable` block: {:?}", p.peek()));
    }
    let (ds, _) = settle(&raw_fns);
    let defs = lower_defs(&ds, &raw_fns)?;
    let stdin: Scope = HashMap::from([("stdin".to_string(), (Ty::bytes(), Form::Numbers, None))]);
    let out_expr = held(ds.lower(&stdin, false, &out_ast)?, &Ty::bytes(), &Form::Numbers)?;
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
    "number.le",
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
        "field" => items.len() == 3 && closed_sexpr(names, &items[1]),
        "record" => items[1..].iter().all(|f| {
            f.as_list()
                .map_or(false, |pair| pair.len() == 2 && closed_sexpr(names, &pair[1]))
        }),
        _ => false,
    }
}

pub fn closed_defs(defs: &HashMap<String, DefDecl>, out_expr: &SExpr) -> bool {
    let names: HashSet<String> = defs.keys().cloned().collect();
    closed_sexpr(&names, out_expr) && defs.values().all(|d| closed_sexpr(&names, &d.body))
}
