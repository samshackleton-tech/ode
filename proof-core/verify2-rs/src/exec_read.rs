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
enum Tok {
    Ident(String),
    Int(BigUint),
    Sym(String),
    LBrackNl,
    Eof,
}

fn tokenize(src: &str) -> Result<Vec<Tok>, String> {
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
        } else if i + 2 < n && &src[i..i + 3] == ">>>" {
            out.push(Tok::Sym(">>>".to_string()));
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
            } else {
                out.push(Tok::Sym((b as char).to_string()));
            }
            i += 1;
        } else {
            if b == b'[' && nl {
                out.push(Tok::LBrackNl);
            } else {
                out.push(Tok::Sym((b as char).to_string()));
            }
            i += 1;
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SpecTy {
    Int,
    U8,
    U16,
    U32,
    U64,
    ByteSlice,
    Arr(u64, u64), // (elem_bytes, len)
    WordArr(Option<u64>),
    Other,
}

impl SpecTy {
    fn is_word_array(&self) -> bool {
        matches!(self, SpecTy::WordArr(_))
    }
    fn is_word_param(&self) -> bool {
        matches!(self, SpecTy::U32 | SpecTy::WordArr(_))
    }
    fn elem_bytes(&self) -> u64 {
        match self {
            SpecTy::U8 => 1,
            SpecTy::U16 => 2,
            SpecTy::U32 | SpecTy::WordArr(_) => 4,
            SpecTy::U64 => 8,
            SpecTy::Arr(eb, _) => *eb,
            _ => 1,
        }
    }
    fn is_fixed_array(&self) -> bool {
        matches!(self, SpecTy::Arr(_, _) | SpecTy::WordArr(Some(_)))
    }
    fn width_bits(&self) -> u32 {
        match self {
            SpecTy::U8 => 8,
            SpecTy::U16 => 16,
            SpecTy::U32 | SpecTy::WordArr(_) => 32,
            SpecTy::Arr(eb, _) if *eb > 1 => (*eb as u32) * 8,
            _ => 64,
        }
    }
    fn const_len(&self) -> Option<u64> {
        match self {
            SpecTy::Arr(_, n) => Some(*n),
            SpecTy::WordArr(Some(n)) => Some(*n),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
struct SpecFnRaw {
    name: String,
    params: Vec<(String, SpecTy)>,
    ret_ty: SpecTy,
    body: Ast,
}

#[derive(Clone, Debug)]
enum Ast {
    Num(BigUint),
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
    Let(String, Option<SpecTy>, Box<Ast>, Box<Ast>),
    Record(Vec<(String, Ast)>),
    TheNum(bool, String, Box<Ast>, Box<Ast>, Box<Ast>),
    ThePow(bool, String, Box<Ast>),
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        self.toks.get(self.pos).unwrap_or(&Tok::Eof)
    }
    fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos < self.toks.len() {
            self.pos += 1;
        }
        t
    }
    fn eat_kw(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), Tok::Ident(s) if s == kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn eat_sym(&mut self, sym: &str) -> bool {
        if matches!(self.peek(), Tok::Sym(s) if s == sym)
            || (sym == "[" && matches!(self.peek(), Tok::LBrackNl))
        {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn expect_sym(&mut self, sym: &str) -> Result<(), String> {
        if self.eat_sym(sym) {
            Ok(())
        } else {
            Err(format!("exec-read: expected `{sym}`, got {:?}", self.peek()))
        }
    }
    fn expect_kw(&mut self, kw: &str) -> Result<(), String> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            Err(format!("exec-read: expected `{kw}`, got {:?}", self.peek()))
        }
    }
    fn expect_ident(&mut self) -> Result<String, String> {
        match self.bump() {
            Tok::Ident(s) => Ok(s),
            other => Err(format!("exec-read: expected identifier, got {other:?}")),
        }
    }
    fn expect_int(&mut self) -> Result<u64, String> {
        match self.bump() {
            Tok::Int(k) => k
                .to_u64()
                .ok_or_else(|| format!("exec-read: integer exceeds u64: {k}")),
            other => Err(format!("exec-read: expected integer, got {other:?}")),
        }
    }

    fn parse_ty(&mut self) -> Result<SpecTy, String> {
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
            if self.eat_sym("]") {
                let elem = self.parse_ty()?;
                return Ok(match elem {
                    SpecTy::U32 => SpecTy::WordArr(None),
                    _ => SpecTy::ByteSlice,
                });
            }
            let n = self.expect_int()?;
            self.expect_sym("]")?;
            let elem = self.parse_ty()?;
            return Ok(match elem {
                SpecTy::U32 => SpecTy::WordArr(Some(n)),
                other => SpecTy::Arr(other.elem_bytes(), n),
            });
        }
        let nm = self.expect_ident()?;
        Ok(match nm.as_str() {
            "u8" => SpecTy::U8,
            "u16" => SpecTy::U16,
            "u32" => SpecTy::U32,
            "u64" => SpecTy::U64,
            "int" | "nat" | "usize" | "bool" => SpecTy::Int,
            _ => SpecTy::Other,
        })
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

    fn parse_expr(&mut self) -> Result<Ast, String> {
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
        if self.eat_kw("the") {
            let greatest = if self.eat_kw("greatest") {
                true
            } else if self.eat_kw("least") {
                false
            } else {
                return Err(format!("exec-read: expected `least`/`greatest`, got {:?}", self.peek()));
            };
            if self.eat_kw("number") {
                let x = self.expect_ident()?;
                self.expect_kw("in")?;
                let lo = self.parse_expr()?;
                self.expect_sym("..")?;
                let hi = self.parse_expr()?;
                self.expect_kw("with")?;
                let cond = self.parse_expr()?;
                return Ok(Ast::TheNum(greatest, x, Box::new(lo), Box::new(hi), Box::new(cond)));
            }
            self.expect_kw("power")?;
            self.expect_kw("of")?;
            let two = self.expect_int()?;
            if two != 2 {
                return Err(format!("exec-read: expected power of 2, got {two}"));
            }
            let x = self.expect_ident()?;
            self.expect_kw("with")?;
            let cond = self.parse_expr()?;
            return Ok(Ast::ThePow(greatest, x, Box::new(cond)));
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
                e = Ast::Field(Box::new(e), fld);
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
            Tok::Sym(s) if s == "(" => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect_sym(")")?;
                Ok(e)
            }
            Tok::Sym(s) if s == "[" => self.parse_list_or_each(),
            Tok::LBrackNl => self.parse_list_or_each(),
            Tok::Sym(s) if s == "{" => {
                if self.looks_like_record() {
                    self.bump();
                    let mut fields = Vec::new();
                    if !self.eat_sym("}") {
                        loop {
                            let nm = self.expect_ident()?;
                            self.expect_sym(":")?;
                            let v = self.parse_expr()?;
                            fields.push((nm, v));
                            if self.eat_sym(",") {
                                if self.eat_sym("}") {
                                    break;
                                }
                            } else {
                                self.expect_sym("}")?;
                                break;
                            }
                        }
                    }
                    Ok(Ast::Record(fields))
                } else {
                    self.parse_block_expr()
                }
            }
            Tok::Ident(nm) => {
                self.bump();
                if nm == "true" {
                    Ok(Ast::Bool(true))
                } else if nm == "false" {
                    Ok(Ast::Bool(false))
                } else if self.eat_sym("(") {
                    let mut args = Vec::new();
                    if !self.eat_sym(")") {
                        loop {
                            args.push(self.parse_expr()?);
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
                    Ok(Ast::Call(nm, args))
                } else {
                    Ok(Ast::Var(nm))
                }
            }
            other => Err(format!("exec-read: unexpected token in expression: {other:?}")),
        }
    }

    fn looks_like_record(&self) -> bool {
        matches!(self.toks.get(self.pos + 1), Some(Tok::Ident(_)))
            && matches!(self.toks.get(self.pos + 2), Some(Tok::Sym(s)) if s == ":")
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
        while self.eat_kw("requires") || self.eat_kw("decreases") {
            let _ = self.parse_expr()?;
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

fn atom(s: &str) -> SExpr {
    SExpr::Atom(s.to_string())
}
fn slist(items: Vec<SExpr>) -> SExpr {
    SExpr::List(items)
}

fn s_num(k: u64) -> SExpr {
    slist(vec![atom("num"), atom(&k.to_string())])
}
fn s_num_big(k: &BigUint) -> SExpr {
    slist(vec![atom("num"), atom(&k.to_string())])
}
fn s_name(x: &str) -> SExpr {
    slist(vec![atom("name"), atom(x)])
}
fn s_call(f: &str, mut args: Vec<SExpr>) -> SExpr {
    let mut v = Vec::with_capacity(args.len() + 2);
    v.push(atom("call"));
    v.push(atom(f));
    v.append(&mut args);
    slist(v)
}
fn s_bin(op: &str, a: SExpr, b: SExpr) -> SExpr {
    slist(vec![atom("bin"), atom(op), a, b])
}

fn lower_ast(
    fn_param_tys: &HashMap<String, Vec<SpecTy>>,
    wm_fns: &HashSet<String>,
    env_tys: &HashMap<String, SpecTy>,
    wbits: u32,
    wm: bool,
    e: &Ast,
) -> Result<SExpr, String> {
    match e {
        Ast::Num(k) => Ok(if wm { s_call("word", vec![s_num_big(k)]) } else { s_num_big(k) }),
        Ast::Bool(b) => Ok(s_num(if *b { 1 } else { 0 })),
        Ast::Var(x) => Ok(s_name(x)),
        Ast::Un(op, sub) => {
            let ls = lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, sub)?;
            if op == "-" {
                Ok(s_bin("-", s_num(0), ls))
            } else if op == "~" {
                let mask = if wbits >= 64 { u64::MAX } else { (1u64 << wbits) - 1 };
                Ok(s_bin("^", s_num(mask), ls))
            } else {
                Err(format!("exec-read: unsupported unary op `{op}`"))
            }
        }
        Ast::Bin(op, a, b) => {
            let is_non_word = matches!(
                op.as_str(),
                "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "/" | "%"
            );
            if wm && !is_non_word {
                let la = lower_ast(fn_param_tys, wm_fns, env_tys, 32, true, a)?;
                let rwm = !matches!(op.as_str(), ">>>" | "<<<" | "<<" | ">>");
                let rb = lower_ast(fn_param_tys, wm_fns, env_tys, if rwm { 32 } else { 64 }, rwm, b)?;
                let wop = match op.as_str() {
                    "+%" => "+",
                    "-%" => "-",
                    other => other,
                };
                Ok(s_bin(wop, la, rb))
            } else {
                let la = lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, a)?;
                let rb = lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, b)?;
                let m_expr = || {
                    let s = if wbits >= 64 {
                        "18446744073709551616".to_string()
                    } else {
                        (1u64 << wbits).to_string()
                    };
                    slist(vec![atom("num"), atom(&s)])
                };
                match op.as_str() {
                    "+%" => Ok(s_bin("%", s_bin("+", la, rb), m_expr())),
                    "-%" => Ok(s_bin("%", s_bin("-", s_bin("+", la, m_expr()), rb), m_expr())),
                    "*%" => {
                        if wbits == 64 {
                            Ok(s_bin("*%", la, rb))
                        } else {
                            Ok(s_bin("%", s_bin("*", la, rb), m_expr()))
                        }
                    }
                    ">>" => {
                        if let Ast::Num(k) = b.as_ref() {
                            if let Some(ku) = k.to_u32() {
                                if ku <= 64 {
                                    let p = BigUint::from(1u32) << ku;
                                    return Ok(s_bin("/", la, s_num_big(&p)));
                                }
                            }
                        }
                        Ok(s_bin(">>", la, rb))
                    }
                    "<<" => {
                        if let Ast::Num(k) = b.as_ref() {
                            if let Some(ku) = k.to_u32() {
                                if ku <= 64 {
                                    let p = BigUint::from(1u32) << ku;
                                    return Ok(s_bin("*", la, s_num_big(&p)));
                                }
                            }
                        }
                        Ok(s_bin("<<", la, rb))
                    }
                    "&&" => Ok(slist(vec![
                        atom("ifx"),
                        la,
                        rb,
                        s_bin("==", s_num(0), s_num(1)),
                    ])),
                    "||" => Ok(slist(vec![
                        atom("ifx"),
                        la,
                        s_bin("==", s_num(0), s_num(0)),
                        rb,
                    ])),
                    _ => Ok(s_bin(op, la, rb)),
                }
            }
        }
        Ast::If(c, a, b) => Ok(slist(vec![
            atom("ifx"),
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, c)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, a)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, b)?,
        ])),
        Ast::Index(a, i) => Ok(slist(vec![
            atom("index"),
            lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, a)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, i)?,
        ])),
        Ast::Slice(a, lo, hi) => Ok(slist(vec![
            atom("slice"),
            lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, a)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, lo)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, hi)?,
        ])),
        Ast::Field(a, fld) => {
            if fld == "len" {
                if let Ast::Var(nm) = a.as_ref() {
                    if let Some(n) = env_tys.get(nm).and_then(SpecTy::const_len) {
                        return Ok(s_num(n));
                    }
                    return Ok(s_call("len", vec![s_name(nm)]));
                }
                let la = lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, a)?;
                Ok(s_call("len", vec![la]))
            } else {
                let la = lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, a)?;
                Ok(slist(vec![atom("field"), la, atom(fld)]))
            }
        }
        Ast::Call(f, args) => match f.as_str() {
            "u8" if args.len() == 1 => Ok(s_bin("%", lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, &args[0])?, s_num(256))),
            "u16" if args.len() == 1 => Ok(s_bin("%", lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, &args[0])?, s_num(65536))),
            "u32" if args.len() == 1 => {
                let x = lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, &args[0])?;
                if wm {
                    Ok(s_call("word", vec![x]))
                } else {
                    Ok(s_bin("%", x, s_num(1u64 << 32)))
                }
            }
            "u64" if args.len() == 1 => lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, &args[0]),
            "select" if args.len() == 3 => Ok(slist(vec![
                atom("ifx"),
                lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, &args[0])?,
                lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, &args[1])?,
                lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, &args[2])?,
            ])),
            "lo" | "hi" | "counter" | "words" if args.len() == 1 => {
                Ok(s_call(f, vec![lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, &args[0])?]))
            }
            "bytes_of" if args.len() == 1 => {
                Ok(s_call("bytes_of", vec![lower_ast(fn_param_tys, wm_fns, env_tys, 32, true, &args[0])?]))
            }
            "le_bytes" if args.len() == 2 => Ok(s_call(
                "le_bytes",
                vec![
                    lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, &args[0])?,
                    lower_ast(fn_param_tys, wm_fns, env_tys, wbits, false, &args[1])?,
                ],
            )),
            _ => {
                let mut las = Vec::with_capacity(args.len());
                if let Some(ptys) = fn_param_tys.get(f) {
                    if ptys.len() == args.len() {
                        let callee_wm = wm_fns.contains(f);
                        for (a, pt) in args.iter().zip(ptys.iter()) {
                            let awm = callee_wm && pt.is_word_param();
                            let aw = if awm { 32 } else { pt.width_bits() };
                            las.push(lower_ast(fn_param_tys, wm_fns, env_tys, aw, awm, a)?);
                        }
                        return Ok(s_call(f, las));
                    }
                }
                for a in args {
                    las.push(lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, a)?);
                }
                Ok(s_call(f, las))
            }
        },
        Ast::List(items) => {
            let mut v = Vec::with_capacity(items.len() + 1);
            v.push(atom("list"));
            for it in items {
                v.push(lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, it)?);
            }
            Ok(slist(v))
        }
        Ast::Each(body, x, lo, hi) => {
            let mut env2 = env_tys.clone();
            env2.insert(x.clone(), SpecTy::U64);
            Ok(slist(vec![
                atom("each"),
                lower_ast(fn_param_tys, wm_fns, &env2, wbits, wm, body)?,
                atom(x),
                lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, lo)?,
                lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, hi)?,
            ]))
        }
        Ast::With(a, puts) => {
            let mut v = Vec::with_capacity(puts.len() * 2 + 2);
            v.push(atom("with"));
            v.push(lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, a)?);
            for (k, val) in puts {
                v.push(lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, k)?);
                v.push(lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, val)?);
            }
            Ok(slist(v))
        }
        Ast::Let(x, ty_opt, rhs, rest) => {
            let ew = ty_opt.as_ref().map_or(wbits, SpecTy::width_bits);
            let rwm = ty_opt.as_ref().map_or(wm, |t| wm && t.is_word_param());
            let lr = lower_ast(fn_param_tys, wm_fns, env_tys, ew, rwm, rhs)?;
            let mut env2 = env_tys.clone();
            if let Some(ty) = ty_opt {
                env2.insert(x.clone(), ty.clone());
            }
            let lb = lower_ast(fn_param_tys, wm_fns, &env2, wbits, wm, rest)?;
            Ok(slist(vec![atom("let"), atom(x), lr, lb]))
        }
        Ast::Record(fields) => {
            let mut v = Vec::with_capacity(fields.len() + 1);
            v.push(atom("record"));
            for (nm, val) in fields {
                v.push(slist(vec![
                    atom(nm),
                    lower_ast(fn_param_tys, wm_fns, env_tys, wbits, wm, val)?,
                ]));
            }
            Ok(slist(v))
        }
        Ast::TheNum(gr, x, lo, hi, cond) => Ok(slist(vec![
            atom("thenumber"),
            atom(if *gr { "greatest" } else { "least" }),
            atom(x),
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, lo)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, hi)?,
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, cond)?,
        ])),
        Ast::ThePow(gr, x, cond) => Ok(slist(vec![
            atom("thepower"),
            atom(if *gr { "greatest" } else { "least" }),
            atom(x),
            lower_ast(fn_param_tys, wm_fns, env_tys, 64, false, cond)?,
        ])),
    }
}

fn ast_calls_any(e: &Ast, set: &HashSet<String>) -> bool {
    match e {
        Ast::Num(_) | Ast::Bool(_) | Ast::Var(_) => false,
        Ast::Un(_, a) | Ast::Field(a, _) | Ast::ThePow(_, _, a) => ast_calls_any(a, set),
        Ast::Bin(_, a, b) | Ast::Index(a, b) | Ast::Let(_, _, a, b) => {
            ast_calls_any(a, set) || ast_calls_any(b, set)
        }
        Ast::If(c, a, b) | Ast::Slice(c, a, b) | Ast::Each(c, _, a, b) => {
            ast_calls_any(c, set) || ast_calls_any(a, set) || ast_calls_any(b, set)
        }
        Ast::TheNum(_, _, a, b, c) => {
            ast_calls_any(a, set) || ast_calls_any(b, set) || ast_calls_any(c, set)
        }
        Ast::Call(f, args) => set.contains(f) || args.iter().any(|a| ast_calls_any(a, set)),
        Ast::List(xs) => xs.iter().any(|a| ast_calls_any(a, set)),
        Ast::With(a, ps) => {
            ast_calls_any(a, set) || ps.iter().any(|(k, v)| ast_calls_any(k, set) || ast_calls_any(v, set))
        }
        Ast::Record(fs) => fs.iter().any(|(_, v)| ast_calls_any(v, set)),
    }
}

fn ast_has_rotr(e: &Ast) -> bool {
    match e {
        Ast::Bin(op, a, b) => op == ">>>" || ast_has_rotr(a) || ast_has_rotr(b),
        Ast::Num(_) | Ast::Bool(_) | Ast::Var(_) => false,
        Ast::Un(_, a) | Ast::Field(a, _) | Ast::ThePow(_, _, a) => ast_has_rotr(a),
        Ast::Index(a, b) | Ast::Let(_, _, a, b) => ast_has_rotr(a) || ast_has_rotr(b),
        Ast::If(c, a, b) | Ast::Slice(c, a, b) | Ast::Each(c, _, a, b) => {
            ast_has_rotr(c) || ast_has_rotr(a) || ast_has_rotr(b)
        }
        Ast::TheNum(_, _, a, b, c) => ast_has_rotr(a) || ast_has_rotr(b) || ast_has_rotr(c),
        Ast::Call(_, args) | Ast::List(args) => args.iter().any(ast_has_rotr),
        Ast::With(a, ps) => ast_has_rotr(a) || ps.iter().any(|(k, v)| ast_has_rotr(k) || ast_has_rotr(v)),
        Ast::Record(fs) => fs.iter().any(|(_, v)| ast_has_rotr(v)),
    }
}

pub fn parse_exec_ocl(arm64: bool, bytes: &[u8]) -> Result<(HashMap<String, DefDecl>, ExecSpec), String> {
    let text = std::str::from_utf8(bytes)
        .map_err(|_| "exec-read: `.acc` is not valid UTF-8".to_string())?;
    let toks = tokenize(text)?;
    let mut p = Parser { toks, pos: 0 };
    let mut raw_fns = Vec::new();
    let mut exec_blk: Option<(Option<u64>, i64, Vec<String>, Ast)> = None;
    while !matches!(p.peek(), Tok::Eof) {
        if matches!(p.peek(), Tok::Ident(s) if s == "spec") {
            let f = p.parse_spec_fn()?;
            if raw_fns.iter().any(|g: &SpecFnRaw| g.name == f.name) {
                return Err(format!("exec-read: duplicate `spec fn {}`", f.name));
            }
            raw_fns.push(f);
        } else if matches!(p.peek(), Tok::Ident(s) if s == "executable") {
            if exec_blk.is_some() {
                return Err("exec-read: duplicate `executable` block".to_string());
            }
            exec_blk = Some(p.parse_exec_block()?);
        } else {
            return Err(format!("exec-read: unexpected top-level token: {:?}", p.peek()));
        }
    }
    let (max_stdin, stack, needs, out_ast) =
        exec_blk.ok_or_else(|| "exec-read: missing `executable { ... }` block".to_string())?;
    // Built-in `words(bytes)` produces word values even with no word parameters (matches `ode2_ocl.py` and `ExecRead.lean`).
    let mut word_fns: HashSet<String> = HashSet::new();
    if !raw_fns.iter().any(|f| f.name == "words") {
        word_fns.insert("words".to_string());
    }
    for f in &raw_fns {
        if (f.ret_ty.is_word_array() && f.params.iter().any(|(_, t)| t.is_word_array()))
            || (f.ret_ty == SpecTy::U32
                && f.params.iter().any(|(_, t)| *t == SpecTy::U32)
                && ast_has_rotr(&f.body))
        {
            word_fns.insert(f.name.clone());
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for f in &raw_fns {
            if !word_fns.contains(&f.name) && f.ret_ty.is_word_array() && ast_calls_any(&f.body, &word_fns) {
                word_fns.insert(f.name.clone());
                changed = true;
            }
        }
    }
    let fn_param_tys: HashMap<String, Vec<SpecTy>> = raw_fns
        .iter()
        .map(|f| (f.name.clone(), f.params.iter().map(|(_, t)| t.clone()).collect()))
        .collect();
    let mut defs = HashMap::new();
    for f in &raw_fns {
        let wm = word_fns.contains(&f.name);
        let eb = f.ret_ty.elem_bytes();
        let wbits = if f.ret_ty.is_fixed_array() && eb > 1 {
            (eb as u32) * 8
        } else {
            f.ret_ty.width_bits()
        };
        let env_tys: HashMap<String, SpecTy> = f.params.iter().cloned().collect();
        let mut body = lower_ast(&fn_param_tys, &word_fns, &env_tys, wbits, wm, &f.body)?;
        if f.ret_ty.is_fixed_array() && !wm && eb > 1 {
            let already_le = matches!(
                &body,
                SExpr::List(xs) if xs.len() >= 2 && xs[0].as_atom() == Some("call") && xs[1].as_atom() == Some("le_bytes")
            );
            if !already_le {
                body = s_call("le_bytes", vec![s_num(eb), body]);
            }
        }
        defs.insert(
            f.name.clone(),
            DefDecl {
                params: f.params.iter().map(|(n, _)| n.clone()).collect(),
                body,
            },
        );
    }
    let mut out_env = HashMap::new();
    out_env.insert("stdin".to_string(), SpecTy::ByteSlice);
    let out_expr = lower_ast(&fn_param_tys, &word_fns, &out_env, 64, false, &out_ast)?;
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
        "thenumber" => {
            items.len() == 6
                && closed_sexpr(names, &items[3])
                && closed_sexpr(names, &items[4])
                && closed_sexpr(names, &items[5])
        }
        "thepower" => items.len() == 4 && closed_sexpr(names, &items[3]),
        _ => false,
    }
}

pub fn closed_defs(defs: &HashMap<String, DefDecl>, out_expr: &SExpr) -> bool {
    let names: HashSet<String> = defs.keys().cloned().collect();
    closed_sexpr(&names, out_expr) && defs.values().all(|d| closed_sexpr(&names, &d.body))
}
