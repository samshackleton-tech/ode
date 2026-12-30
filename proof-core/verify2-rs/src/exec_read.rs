//! The contract of a program, read from its own text: definitions, and then one `executable { ... }`. (`ExecRead.lean`)

use std::collections::HashMap;

use crate::accord_read::{closed_defs, def_types, lower_defs, parse_defs, tokenize, Ast, Parser, Scope, Tok, Ty};
use crate::parser::{DefDecl, SExpr};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecSpec {
    pub arm64: bool,
    pub stack: i64,
    pub max_stdin: Option<u64>,
    pub out_expr: SExpr,
    pub needs: Vec<String>,
}

impl Parser {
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
                    return Err(format!("contract: executable `requires` must bound `stdin.len`, got `{s}`"));
                }
                self.expect_sym(".")?;
                self.expect_kw("len")?;
                let op = match self.bump() {
                    Tok::Sym(op) if op == "<=" || op == "<" => op,
                    other => return Err(format!("contract: expected `<=` or `<` in `requires stdin.len`, got {other:?}")),
                };
                let k = self.expect_int()?;
                let bound = if op == "<=" {
                    k
                } else {
                    k.checked_sub(1).ok_or_else(|| "contract: `stdin.len < 0` impossible".to_string())?
                };
                if max_stdin.is_some() {
                    return Err("contract: duplicate `requires stdin.len` clause".to_string());
                }
                max_stdin = Some(bound);
            } else if self.eat_kw("ensures") {
                let s = self.expect_ident()?;
                if s != "stdout" {
                    return Err(format!("contract: executable `ensures` must start with `stdout == ...`, got `{s}`"));
                }
                self.expect_sym("==")?;
                let e = self.parse_expr()?;
                if out_expr.is_some() {
                    return Err("contract: duplicate `ensures stdout == ...` clause".to_string());
                }
                out_expr = Some(e);
            } else if self.eat_kw("stack") {
                self.expect_sym("(")?;
                let n = self.expect_int()?;
                self.expect_sym(")")?;
                if stack.is_some() {
                    return Err("contract: duplicate `stack(...)` clause".to_string());
                }
                stack = Some(i64::try_from(n).map_err(|_| "contract: such a `stack(...)`".to_string())?);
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
                return Err(format!("contract: unexpected token in `executable {{ ... }}`: {:?}", self.peek()));
            }
        }
        let out = out_expr.ok_or_else(|| "contract: missing `ensures stdout == ...`".to_string())?;
        let stk = stack.ok_or_else(|| "contract: missing `stack(N)`".to_string())?;
        if stk % 16 != 0 {
            return Err("contract: executable `stack(...)` must be a multiple of 16".to_string());
        }
        Ok((max_stdin, stk, needs, out))
    }
}

/// The definitions, in the order of the text, and what the program has to do.
pub fn parse_exec(arm64: bool, bytes: &[u8]) -> Result<(Vec<(String, DefDecl)>, ExecSpec), String> {
    let text = std::str::from_utf8(bytes)
        .map_err(|_| "contract: `.acc` is not valid UTF-8".to_string())?;
    let toks = tokenize(text)?;
    let mut p = Parser { toks, pos: 0 };
    let raw_fns = parse_defs(&mut p)?;
    let (max_stdin, stack, needs, out_ast) = p.parse_exec_block()?;
    if *p.peek() != Tok::Eof {
        return Err(format!("contract: text after the `executable` block: {:?}", p.peek()));
    }
    let ds = def_types(&raw_fns);
    let mut defs = lower_defs(&ds, &raw_fns)?;
    let bytes_ty = Ty::bytes();
    let stdin: Scope = HashMap::from([("stdin".to_string(), bytes_ty.clone())]);
    let out_expr = ds.lower(&stdin, Some(&bytes_ty), &out_ast)?;
    if !closed_defs(&defs, &out_expr) {
        return Err("contract: it uses a definition that is not in it".to_string());
    }
    Ok((
        raw_fns.iter().filter_map(|d| defs.remove_entry(&d.name)).collect(),
        ExecSpec {
            arm64,
            stack,
            max_stdin,
            out_expr,
            needs,
        },
    ))
}
