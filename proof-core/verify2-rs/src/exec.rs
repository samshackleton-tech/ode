//! Independent executable-mode verifier (`ode-verify2 --exec`) for static Linux ELF64 executables
//! (cross-checking Lean's `proof-core/ExecVerify.lean`, `ExecReader.lean`, and `SoundExec.lean`).

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::arith::{
    parse_int, pow2, r_add, r_const, r_const_i64, r_const_u64, r_neg, r_new, r_refutes_rows_in,
    r_scale, r_sub, r_var, FactList, Int, RefuteStep, Row,
};
use crate::calls::{callee_arg_regs, callee_keeps_set};
use crate::exec_read::{closed_defs, parse_exec_ocl, ExecSpec, OWN_BUILTINS};
use crate::parser::{
    parse_proof_str, parse_sexpr, parse_statement, ArgKind, DefDecl, FnDecl, SExpr, Statement,
};
use crate::state::{ARM_REGS, X86_REGS};
use crate::table::{parse_row, BindVal, EffExpr, EffStmt, Table};
use crate::verify::verify_statement;

const RSP_IDX: usize = 4;
const LINK_IDX: usize = 30;

fn is_number_letter(s: &str) -> bool {
    matches!(s, "I" | "J" | "K" | "L" | "N")
}

fn s_atom(s: &str) -> SExpr {
    SExpr::Atom(s.to_string())
}

fn s_list(xs: Vec<SExpr>) -> SExpr {
    SExpr::List(xs)
}

fn s_num(k: &Int) -> SExpr {
    s_list(vec![s_atom("num"), s_atom(&k.to_string())])
}

fn s_name(x: &str) -> SExpr {
    s_list(vec![s_atom("name"), s_atom(x)])
}

fn sym_var_name(j: usize) -> String {
    format!("_v{j}")
}

fn parse_sym_var(x: &str) -> Option<usize> {
    let rest = x.strip_prefix("_v")?;
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let j = rest.parse::<usize>().ok()?;
    if x == sym_var_name(j) {
        Some(j)
    } else {
        None
    }
}

fn is_sym_or_stdin(x: &str) -> bool {
    x == "stdin" || parse_sym_var(x).is_some()
}

fn add_sexpr_term(acc: Option<SExpr>, t: SExpr) -> Option<SExpr> {
    match acc {
        None => Some(t),
        Some(a) => Some(s_list(vec![s_atom("bin"), s_atom("+"), a, t])),
    }
}

fn row_side_expr(pos: bool, r: &Row) -> Option<SExpr> {
    let mut acc: Option<SExpr> = None;
    for (j, c) in &r.v {
        let k = if pos { c.clone() } else { -c };
        if k.is_positive() {
            let term = if k.is_one() {
                s_name(&sym_var_name(*j))
            } else {
                s_list(vec![s_atom("bin"), s_atom("*"), s_num(&k), s_name(&sym_var_name(*j))])
            };
            acc = add_sexpr_term(acc, term);
        }
    }
    let kc = if pos { r.c.clone() } else { -&r.c };
    if kc.is_positive() {
        acc = add_sexpr_term(acc, s_num(&kc));
    }
    acc
}

fn row_to_sexpr(r: &Row) -> SExpr {
    let pos_e = row_side_expr(true, r).unwrap_or_else(|| s_num(&Int::zero()));
    match row_side_expr(false, r) {
        None => pos_e,
        Some(neg_e) => s_list(vec![s_atom("bin"), s_atom("-"), pos_e, neg_e]),
    }
}

fn sexpr_bounded(n: usize, bound: &[String], e: &SExpr) -> bool {
    let Some(items) = e.as_list() else {
        return false;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return false;
    };
    match head {
        "num" => {
            items.len() == 2
                && items[1]
                    .as_atom()
                    .and_then(|s| parse_int(s).ok())
                    .map_or(false, |k| !k.is_negative())
        }
        "name" => {
            items.len() == 2
                && items[1].as_atom().map_or(false, |x| {
                    bound.iter().any(|b| b == x)
                        || x == "stdin"
                        || parse_sym_var(x).map_or(false, |j| j < n)
                })
        }
        "bin" => {
            items.len() == 4
                && sexpr_bounded(n, bound, &items[2])
                && sexpr_bounded(n, bound, &items[3])
        }
        "ifx" | "slice" => {
            items.len() == 4
                && sexpr_bounded(n, bound, &items[1])
                && sexpr_bounded(n, bound, &items[2])
                && sexpr_bounded(n, bound, &items[3])
        }
        "index" => {
            items.len() == 3
                && sexpr_bounded(n, bound, &items[1])
                && sexpr_bounded(n, bound, &items[2])
        }
        "call" => items.len() >= 2 && items[2..].iter().all(|a| sexpr_bounded(n, bound, a)),
        "list" => items[1..].iter().all(|a| sexpr_bounded(n, bound, a)),
        "with" => items.len() >= 2 && items[1..].iter().all(|a| sexpr_bounded(n, bound, a)),
        "let" => {
            items.len() == 4
                && items[1].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_bounded(n, bound, &items[2]) && sexpr_bounded(n, &b2, &items[3])
                })
        }
        "each" => {
            items.len() == 5
                && items[2].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_bounded(n, &b2, &items[1])
                        && sexpr_bounded(n, bound, &items[3])
                        && sexpr_bounded(n, bound, &items[4])
                })
        }
        "record" => items[1..].iter().all(|f| {
            f.as_list()
                .map_or(false, |p| p.len() == 2 && sexpr_bounded(n, bound, &p[1]))
        }),
        "field" => items.len() == 3 && sexpr_bounded(n, bound, &items[1]),
        "thenumber" => {
            items.len() == 6
                && items[2].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_bounded(n, bound, &items[3])
                        && sexpr_bounded(n, bound, &items[4])
                        && sexpr_bounded(n, &b2, &items[5])
                })
        }
        "thepower" => {
            items.len() == 4
                && items[2].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_bounded(n, &b2, &items[3])
                })
        }
        _ => false,
    }
}

fn sexpr_no_sym_vars(bound: &[String], e: &SExpr) -> bool {
    sexpr_bounded(0, bound, e)
}

fn no_sym_binders(e: &SExpr) -> bool {
    let Some(items) = e.as_list() else {
        return false;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return false;
    };
    match head {
        "num" | "name" => items.len() == 2,
        "bin" => items.len() == 4 && no_sym_binders(&items[2]) && no_sym_binders(&items[3]),
        "ifx" | "slice" => {
            items.len() == 4
                && no_sym_binders(&items[1])
                && no_sym_binders(&items[2])
                && no_sym_binders(&items[3])
        }
        "index" => items.len() == 3 && no_sym_binders(&items[1]) && no_sym_binders(&items[2]),
        "call" => items.len() >= 2 && items[2..].iter().all(no_sym_binders),
        "list" => items[1..].iter().all(no_sym_binders),
        "with" => items.len() >= 2 && items[1..].iter().all(no_sym_binders),
        "let" => {
            items.len() == 4
                && items[1].as_atom().map_or(false, |x| !is_sym_or_stdin(x))
                && no_sym_binders(&items[2])
                && no_sym_binders(&items[3])
        }
        "each" => {
            items.len() == 5
                && items[2].as_atom().map_or(false, |x| !is_sym_or_stdin(x))
                && no_sym_binders(&items[1])
                && no_sym_binders(&items[3])
                && no_sym_binders(&items[4])
        }
        "record" => items[1..].iter().all(|f| {
            f.as_list()
                .map_or(false, |p| p.len() == 2 && no_sym_binders(&p[1]))
        }),
        "field" => items.len() == 3 && no_sym_binders(&items[1]),
        "thenumber" => {
            items.len() == 6
                && items[2].as_atom().map_or(false, |x| !is_sym_or_stdin(x))
                && no_sym_binders(&items[3])
                && no_sym_binders(&items[4])
                && no_sym_binders(&items[5])
        }
        "thepower" => {
            items.len() == 4
                && items[2].as_atom().map_or(false, |x| !is_sym_or_stdin(x))
                && no_sym_binders(&items[3])
        }
        _ => false,
    }
}

fn sexpr_only_bound(bound: &[String], e: &SExpr) -> bool {
    let Some(items) = e.as_list() else {
        return false;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return false;
    };
    match head {
        "num" => {
            items.len() == 2
                && items[1]
                    .as_atom()
                    .and_then(|s| parse_int(s).ok())
                    .map_or(false, |k| !k.is_negative())
        }
        "name" => {
            items.len() == 2 && items[1].as_atom().map_or(false, |x| bound.iter().any(|b| b == x))
        }
        "bin" => {
            items.len() == 4
                && sexpr_only_bound(bound, &items[2])
                && sexpr_only_bound(bound, &items[3])
        }
        "ifx" | "slice" => {
            items.len() == 4
                && sexpr_only_bound(bound, &items[1])
                && sexpr_only_bound(bound, &items[2])
                && sexpr_only_bound(bound, &items[3])
        }
        "index" => {
            items.len() == 3
                && sexpr_only_bound(bound, &items[1])
                && sexpr_only_bound(bound, &items[2])
        }
        "call" => items.len() >= 2 && items[2..].iter().all(|a| sexpr_only_bound(bound, a)),
        "list" => items[1..].iter().all(|a| sexpr_only_bound(bound, a)),
        "with" => items.len() >= 2 && items[1..].iter().all(|a| sexpr_only_bound(bound, a)),
        "let" => {
            items.len() == 4
                && items[1].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_only_bound(bound, &items[2]) && sexpr_only_bound(&b2, &items[3])
                })
        }
        "each" => {
            items.len() == 5
                && items[2].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_only_bound(&b2, &items[1])
                        && sexpr_only_bound(bound, &items[3])
                        && sexpr_only_bound(bound, &items[4])
                })
        }
        "record" => items[1..].iter().all(|f| {
            f.as_list()
                .map_or(false, |p| p.len() == 2 && sexpr_only_bound(bound, &p[1]))
        }),
        "field" => items.len() == 3 && sexpr_only_bound(bound, &items[1]),
        "thenumber" => {
            items.len() == 6
                && items[2].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_only_bound(bound, &items[3])
                        && sexpr_only_bound(bound, &items[4])
                        && sexpr_only_bound(&b2, &items[5])
                })
        }
        "thepower" => {
            items.len() == 4
                && items[2].as_atom().map_or(false, |x| {
                    let mut b2 = bound.to_vec();
                    b2.push(x.to_string());
                    sexpr_only_bound(&b2, &items[3])
                })
        }
        _ => false,
    }
}

fn subst_sexpr(sub: &HashMap<String, SExpr>, bound: &[String], e: &SExpr) -> SExpr {
    let Some(items) = e.as_list() else {
        return e.clone();
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return e.clone();
    };
    match head {
        "num" => e.clone(),
        "name" if items.len() == 2 => {
            if let Some(x) = items[1].as_atom() {
                if bound.iter().any(|b| b == x) {
                    e.clone()
                } else {
                    sub.get(x).cloned().unwrap_or_else(|| e.clone())
                }
            } else {
                e.clone()
            }
        }
        "bin" if items.len() == 4 => s_list(vec![
            items[0].clone(),
            items[1].clone(),
            subst_sexpr(sub, bound, &items[2]),
            subst_sexpr(sub, bound, &items[3]),
        ]),
        "ifx" | "slice" if items.len() == 4 => s_list(vec![
            items[0].clone(),
            subst_sexpr(sub, bound, &items[1]),
            subst_sexpr(sub, bound, &items[2]),
            subst_sexpr(sub, bound, &items[3]),
        ]),
        "index" if items.len() == 3 => s_list(vec![
            items[0].clone(),
            subst_sexpr(sub, bound, &items[1]),
            subst_sexpr(sub, bound, &items[2]),
        ]),
        "call" if items.len() >= 2 => {
            let mut out = Vec::with_capacity(items.len());
            out.push(items[0].clone());
            out.push(items[1].clone());
            for a in &items[2..] {
                out.push(subst_sexpr(sub, bound, a));
            }
            s_list(out)
        }
        "list" | "with" => {
            let mut out = Vec::with_capacity(items.len());
            out.push(items[0].clone());
            for a in &items[1..] {
                out.push(subst_sexpr(sub, bound, a));
            }
            s_list(out)
        }
        "let" if items.len() == 4 => {
            let x = items[1].as_atom().unwrap_or("");
            let mut b2 = bound.to_vec();
            b2.push(x.to_string());
            s_list(vec![
                items[0].clone(),
                items[1].clone(),
                subst_sexpr(sub, bound, &items[2]),
                subst_sexpr(sub, &b2, &items[3]),
            ])
        }
        "each" if items.len() == 5 => {
            let x = items[2].as_atom().unwrap_or("");
            let mut b2 = bound.to_vec();
            b2.push(x.to_string());
            s_list(vec![
                items[0].clone(),
                subst_sexpr(sub, &b2, &items[1]),
                items[2].clone(),
                subst_sexpr(sub, bound, &items[3]),
                subst_sexpr(sub, bound, &items[4]),
            ])
        }
        "record" => {
            let mut out = Vec::with_capacity(items.len());
            out.push(items[0].clone());
            for f in &items[1..] {
                if let Some(p) = f.as_list() {
                    if p.len() == 2 {
                        out.push(s_list(vec![p[0].clone(), subst_sexpr(sub, bound, &p[1])]));
                        continue;
                    }
                }
                out.push(f.clone());
            }
            s_list(out)
        }
        "field" if items.len() == 3 => {
            s_list(vec![items[0].clone(), subst_sexpr(sub, bound, &items[1]), items[2].clone()])
        }
        "thenumber" if items.len() == 6 => {
            let x = items[2].as_atom().unwrap_or("");
            let mut b2 = bound.to_vec();
            b2.push(x.to_string());
            s_list(vec![
                items[0].clone(),
                items[1].clone(),
                items[2].clone(),
                subst_sexpr(sub, bound, &items[3]),
                subst_sexpr(sub, bound, &items[4]),
                subst_sexpr(sub, &b2, &items[5]),
            ])
        }
        "thepower" if items.len() == 4 => {
            let x = items[2].as_atom().unwrap_or("");
            let mut b2 = bound.to_vec();
            b2.push(x.to_string());
            s_list(vec![
                items[0].clone(),
                items[1].clone(),
                items[2].clone(),
                subst_sexpr(sub, &b2, &items[3]),
            ])
        }
        _ => e.clone(),
    }
}

fn vals_to_sub(vals: &HashMap<usize, Row>) -> HashMap<String, SExpr> {
    vals.iter()
        .map(|(&j, r)| (sym_var_name(j), row_to_sexpr(r)))
        .collect()
}

fn sexpr_as_nonneg_num(e: &SExpr) -> Option<Int> {
    let items = e.as_list()?;
    if items.len() == 2 && items[0].as_atom() == Some("num") {
        let k = parse_int(items[1].as_atom()?).ok()?;
        if !k.is_negative() {
            return Some(k);
        }
    }
    None
}

fn sexpr_as_name(e: &SExpr) -> Option<&str> {
    let items = e.as_list()?;
    if items.len() == 2 && items[0].as_atom() == Some("name") {
        return items[1].as_atom();
    }
    None
}

fn is_lin_sexpr(e: &SExpr) -> bool {
    let Some(items) = e.as_list() else {
        return false;
    };
    let Some(head) = items.first().and_then(SExpr::as_atom) else {
        return false;
    };
    match head {
        "num" => sexpr_as_nonneg_num(e).is_some(),
        "name" => sexpr_as_name(e).map_or(false, |x| parse_sym_var(x).is_some()),
        "call" => {
            items.len() == 3
                && items[1].as_atom() == Some("len")
                && sexpr_as_name(&items[2]) == Some("stdin")
        }
        "bin" if items.len() == 4 => match items[1].as_atom() {
            Some("+") | Some("-") => is_lin_sexpr(&items[2]) && is_lin_sexpr(&items[3]),
            Some("*") => {
                (sexpr_as_nonneg_num(&items[2]).is_some() && is_lin_sexpr(&items[3]))
                    || (is_lin_sexpr(&items[2]) && sexpr_as_nonneg_num(&items[3]).is_some())
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_identity_byte_def(defs: &HashMap<String, DefDecl>, id_fn: &str, sz: usize) -> bool {
    let Some(d) = defs.get(id_fn) else {
        return false;
    };
    if d.params.len() != 1 {
        return false;
    }
    let p = &d.params[0];
    let Some(items) = d.body.as_list() else {
        return false;
    };
    if items.len() != 5 || items[0].as_atom() != Some("each") {
        return false;
    }
    let Some(i) = items[2].as_atom() else {
        return false;
    };
    if p == i
        || sexpr_as_nonneg_num(&items[3]) != Some(Int::zero())
        || sexpr_as_nonneg_num(&items[4]) != Some(Int::from(sz))
    {
        return false;
    }
    let Some(body_items) = items[1].as_list() else {
        return false;
    };
    match body_items.first().and_then(SExpr::as_atom) {
        Some("index") if body_items.len() == 3 => {
            sexpr_as_name(&body_items[1]) == Some(p.as_str()) && sexpr_as_name(&body_items[2]) == Some(i)
        }
        Some("call") if body_items.len() == 4 => {
            let Some(g) = body_items[1].as_atom() else {
                return false;
            };
            if sexpr_as_name(&body_items[2]) != Some(p.as_str())
                || sexpr_as_name(&body_items[3]) != Some(i)
                || OWN_BUILTINS.contains(&g)
            {
                return false;
            }
            let Some(dg) = defs.get(g) else {
                return false;
            };
            if dg.params.len() != 2 || dg.params[0] == dg.params[1] {
                return false;
            }
            let Some(gi) = dg.body.as_list() else {
                return false;
            };
            gi.len() == 3
                && gi[0].as_atom() == Some("index")
                && sexpr_as_name(&gi[1]) == Some(dg.params[0].as_str())
                && sexpr_as_name(&gi[2]) == Some(dg.params[1].as_str())
        }
        _ => false,
    }
}

fn check_lin_sexpr(facts: &FactList, e: &SExpr, stream: &mut EStream<'_>) -> Result<Row, String> {
    let items = e
        .as_list()
        .ok_or_else(|| "exec-verify: non-linear integer expression in spec fold".to_string())?;
    let head = items
        .first()
        .and_then(SExpr::as_atom)
        .ok_or_else(|| "exec-verify: non-linear integer expression in spec fold".to_string())?;
    match head {
        "num" => match sexpr_as_nonneg_num(e) {
            Some(k) => Ok(r_const(k)),
            None => Err("exec-verify: negative literal in spec expr".to_string()),
        },
        "name" => {
            let x = sexpr_as_name(e)
                .ok_or_else(|| "exec-verify: bad name in spec expr".to_string())?;
            let Some(j) = parse_sym_var(x) else {
                return Err(format!("exec-verify: unknown linear var `{x}` in spec expr"));
            };
            let rv = r_var(j);
            ev_entail(facts, &rv, stream)?;
            Ok(rv)
        }
        "call"
            if items.len() == 3
                && items[1].as_atom() == Some("len")
                && sexpr_as_name(&items[2]) == Some("stdin") =>
        {
            Ok(r_var(1))
        }
        "bin" if items.len() == 4 => match items[1].as_atom() {
            Some("+") => {
                let ra = check_lin_sexpr(facts, &items[2], stream)?;
                let rb = check_lin_sexpr(facts, &items[3], stream)?;
                Ok(r_add(&ra, &rb))
            }
            Some("-") => {
                let ra = check_lin_sexpr(facts, &items[2], stream)?;
                let rb = check_lin_sexpr(facts, &items[3], stream)?;
                let d = r_sub(&ra, &rb);
                ev_entail(facts, &d, stream)?;
                Ok(d)
            }
            Some("*") => {
                if let Some(k) = sexpr_as_nonneg_num(&items[2]) {
                    let rb = check_lin_sexpr(facts, &items[3], stream)?;
                    Ok(r_scale(&k, &rb))
                } else if let Some(k) = sexpr_as_nonneg_num(&items[3]) {
                    let ra = check_lin_sexpr(facts, &items[2], stream)?;
                    Ok(r_scale(&k, &ra))
                } else {
                    Err("exec-verify: non-linear or negative scale in spec expr".to_string())
                }
            }
            _ => Err("exec-verify: non-linear integer expression in spec fold".to_string()),
        },
        _ => Err("exec-verify: non-linear integer expression in spec fold".to_string()),
    }
}

fn spec_expr_eq(facts: &FactList, e1: &SExpr, e2: &SExpr, stream: &mut EStream<'_>) -> Result<(), String> {
    if e1 == e2 {
        return Ok(());
    }
    if is_lin_sexpr(e1) && is_lin_sexpr(e2) {
        let r1 = check_lin_sexpr(facts, e1, stream)?;
        let r2 = check_lin_sexpr(facts, e2, stream)?;
        return ev_entail_eq(facts, &r1, &r2, stream);
    }
    let (Some(i1), Some(i2)) = (e1.as_list(), e2.as_list()) else {
        return Err("exec-verify: specExprEq expressions do not match".to_string());
    };
    let (Some(h1), Some(h2)) = (i1.first().and_then(SExpr::as_atom), i2.first().and_then(SExpr::as_atom)) else {
        return Err("exec-verify: specExprEq expressions do not match".to_string());
    };
    if h1 != h2 || i1.len() != i2.len() {
        return Err("exec-verify: specExprEq expressions do not match".to_string());
    }
    match h1 {
        "call" if i1.len() >= 2 => {
            if i1[1] != i2[1] {
                return Err("exec-verify: specExprEq call mismatch".to_string());
            }
            for (a, b) in i1[2..].iter().zip(i2[2..].iter()) {
                spec_expr_eq(facts, a, b, stream)?;
            }
            Ok(())
        }
        "slice" if i1.len() == 4 => {
            spec_expr_eq(facts, &i1[1], &i2[1], stream)?;
            spec_expr_eq(facts, &i1[2], &i2[2], stream)?;
            spec_expr_eq(facts, &i1[3], &i2[3], stream)
        }
        "list" => {
            for (a, b) in i1[1..].iter().zip(i2[1..].iter()) {
                spec_expr_eq(facts, a, b, stream)?;
            }
            Ok(())
        }
        "index" if i1.len() == 3 => {
            spec_expr_eq(facts, &i1[1], &i2[1], stream)?;
            spec_expr_eq(facts, &i1[2], &i2[2], stream)
        }
        "bin" if i1.len() == 4 => {
            if i1[1] != i2[1] {
                return Err("exec-verify: specExprEq binop mismatch".to_string());
            }
            spec_expr_eq(facts, &i1[2], &i2[2], stream)?;
            spec_expr_eq(facts, &i1[3], &i2[3], stream)
        }
        _ => Err("exec-verify: specExprEq expressions do not match".to_string()),
    }
}

fn check_spec_cond(facts: &FactList, cond: &SExpr, want: bool, stream: &mut EStream<'_>) -> Result<(), String> {
    let items = cond
        .as_list()
        .ok_or_else(|| "exec-verify: unsupported condition in `efold`".to_string())?;
    if items.len() != 4 || items[0].as_atom() != Some("bin") {
        return Err("exec-verify: unsupported condition in `efold`".to_string());
    }
    let ra = check_lin_sexpr(facts, &items[2], stream)?;
    let rb = check_lin_sexpr(facts, &items[3], stream)?;
    match items[1].as_atom() {
        Some("==") => {
            if want {
                ev_entail_eq(facts, &ra, &rb, stream)
            } else {
                ev_entail(facts, &r_sub(&r_sub(&ra, &rb), &r_const_i64(1)), stream)
            }
        }
        Some("<=") => {
            if want {
                ev_entail(facts, &r_sub(&rb, &ra), stream)
            } else {
                ev_entail(facts, &r_sub(&r_sub(&ra, &rb), &r_const_i64(1)), stream)
            }
        }
        Some("<") => {
            if want {
                ev_entail(facts, &r_sub(&r_sub(&rb, &ra), &r_const_i64(1)), stream)
            } else {
                ev_entail(facts, &r_sub(&ra, &rb), stream)
            }
        }
        _ => Err("exec-verify: unsupported condition in `efold`".to_string()),
    }
}

fn peel_bytes_of_expr(peel: bool, e: &SExpr) -> Option<SExpr> {
    if !peel {
        return Some(e.clone());
    }
    let items = e.as_list()?;
    if items.len() == 3 && items[0].as_atom() == Some("call") && items[1].as_atom() == Some("bytes_of") {
        Some(items[2].clone())
    } else {
        None
    }
}

fn all_distinct_str(xs: &[String]) -> bool {
    let mut seen = HashSet::new();
    xs.iter().all(|s| seen.insert(s.as_str()))
}

fn apply_fold(
    defs: &HashMap<String, DefDecl>,
    s: &ESym,
    off: i64,
    def_name: &str,
    branch: bool,
    peel_bytes_of: bool,
    target_ex: &SExpr,
    let_witness: Option<&Row>,
    stream: &mut EStream<'_>,
) -> Result<ESym, String> {
    if !sexpr_bounded(s.nvars, &[], target_ex) || !no_sym_binders(target_ex) {
        return Err("exec-verify: `efold` target expression references out-of-range variable".to_string());
    }
    let pos = s
        .spans
        .iter()
        .position(|sp| matches!(sp, FrameSpan::SpecBytes { off: o, .. } if *o == off))
        .ok_or_else(|| format!("exec-verify: `efold` found no specBytes span at offset {off}"))?;
    let (sz, cur_ex) = match &s.spans[pos] {
        FrameSpan::SpecBytes { sz, ex, .. } => (*sz, ex.clone()),
        _ => unreachable!(),
    };
    let mut new_spans = s.spans.clone();
    new_spans[pos] = FrameSpan::SpecBytes {
        off,
        sz,
        ex: target_ex.clone(),
    };
    let (Some(cur_inner), Some(tgt_inner)) = (
        peel_bytes_of_expr(peel_bytes_of, &cur_ex),
        peel_bytes_of_expr(peel_bytes_of, target_ex),
    ) else {
        return Err("exec-verify: `efold` target/current expression shape mismatch".to_string());
    };
    let Some(t_items) = tgt_inner.as_list() else {
        return Err("exec-verify: `efold` target/current expression shape mismatch".to_string());
    };
    if t_items.len() < 2 || t_items[0].as_atom() != Some("call") {
        return Err("exec-verify: `efold` target/current expression shape mismatch".to_string());
    }
    let Some(f) = t_items[1].as_atom() else {
        return Err("exec-verify: `efold` target/current expression shape mismatch".to_string());
    };
    if f != def_name {
        return Err("exec-verify: `efold` target expression does not call named definition".to_string());
    }
    let Some(d) = defs.get(def_name) else {
        return Err(format!("exec-verify: `efold` unknown definition `{def_name}`"));
    };
    let arg_list = &t_items[2..];
    if d.params.len() != arg_list.len()
        || !no_sym_binders(&d.body)
        || !sexpr_only_bound(&d.params, &d.body)
        || !all_distinct_str(&d.params)
        || d.params.iter().any(|p| is_sym_or_stdin(p))
        || OWN_BUILTINS.contains(&def_name)
    {
        return Err("exec-verify: `efold` invalid definition shape".to_string());
    }
    for a in arg_list {
        if sexpr_as_name(a) != Some("stdin") {
            let _ = check_lin_sexpr(&s.facts, a, stream)?;
        }
    }
    let sub: HashMap<String, SExpr> = d
        .params
        .iter()
        .cloned()
        .zip(arg_list.iter().cloned())
        .collect();
    let inst = subst_sexpr(&sub, &[], &d.body);
    let Some(if_items) = inst.as_list() else {
        return Err("exec-verify: `efold` definition body must be an `if` expression".to_string());
    };
    if if_items.len() != 4 || if_items[0].as_atom() != Some("ifx") {
        return Err("exec-verify: `efold` definition body must be an `if` expression".to_string());
    }
    check_spec_cond(&s.facts, &if_items[1], branch, stream)?;
    let body0 = if branch { &if_items[2] } else { &if_items[3] };
    let body1 = match let_witness {
        None => body0.clone(),
        Some(w_row) => {
            let Some(li) = body0.as_list() else {
                return Err("exec-verify: `efold` let-witness mismatch".to_string());
            };
            if li.len() != 4 || li[0].as_atom() != Some("let") {
                return Err("exec-verify: `efold` let-witness mismatch".to_string());
            }
            let Some(lv) = li[1].as_atom() else {
                return Err("exec-verify: `efold` let-witness mismatch".to_string());
            };
            let Some(di) = li[2].as_list() else {
                return Err("exec-verify: `efold` let-witness mismatch".to_string());
            };
            if di.len() != 4 || di[0].as_atom() != Some("bin") || di[1].as_atom() != Some("/") {
                return Err("exec-verify: `efold` let-witness mismatch".to_string());
            }
            let Some(k) = sexpr_as_nonneg_num(&di[3]) else {
                return Err("exec-verify: invalid `efold` division witness".to_string());
            };
            if !k.is_positive() || !row_bounded(s.nvars, w_row) || is_sym_or_stdin(lv) {
                return Err("exec-verify: invalid `efold` division witness".to_string());
            }
            ev_entail(&s.facts, w_row, stream)?;
            let num_row = check_lin_sexpr(&s.facts, &di[2], stream)?;
            let kw = r_scale(&k, w_row);
            ev_entail(&s.facts, &r_sub(&num_row, &kw), stream)?;
            ev_entail(
                &s.facts,
                &r_sub(&r_add(&kw, &r_const(k - Int::one())), &num_row),
                stream,
            )?;
            let mut lsub = HashMap::new();
            lsub.insert(lv.to_string(), row_to_sexpr(w_row));
            subst_sexpr(&lsub, &[], &li[3])
        }
    };
    spec_expr_eq(&s.facts, &body1, &cur_inner, stream)?;
    let mut s_next = s.clone();
    s_next.spans = new_spans;
    Ok(s_next)
}

fn reg_index_on(arm: bool, name: &str) -> Result<usize, String> {
    let table = if arm { ARM_REGS } else { X86_REGS };
    table
        .iter()
        .position(|&r| r == name)
        .ok_or_else(|| format!("refused: no register `{name}` on {}", if arm { "arm64" } else { "x86-64" }))
}

fn reg_index_any(name: &str) -> Option<usize> {
    X86_REGS
        .iter()
        .position(|&r| r == name)
        .or_else(|| ARM_REGS.iter().position(|&r| r == name))
}

fn reg_of_bind(bind: &HashMap<String, BindVal>, name: &str) -> Option<usize> {
    if let Some(BindVal::Reg(rn)) = bind.get(name) {
        return reg_index_any(rn);
    }
    reg_index_any(name)
}

fn eval_num_expr(bind: &HashMap<String, BindVal>, e: &EffExpr) -> Option<u64> {
    match e {
        EffExpr::Number(n) => Some(*n),
        EffExpr::Name(nm) => match bind.get(nm) {
            Some(BindVal::Num(s)) => {
                let k = parse_int(s).ok()?;
                if k.is_negative() {
                    None
                } else {
                    k.to_u64()
                }
            }
            _ => None,
        },
        _ => None,
    }
}

fn eval_signed_num(bind: &HashMap<String, BindVal>, e: &EffExpr) -> Option<Int> {
    match e {
        EffExpr::Number(n) => Some(Int::from(*n)),
        EffExpr::Name(nm) => match bind.get(nm) {
            Some(BindVal::Num(s)) => parse_int(s).ok(),
            _ => None,
        },
        _ => None,
    }
}

fn row_as_const(r: &Row) -> Option<Int> {
    if r.v.is_empty() {
        Some(r.c.clone())
    } else {
        None
    }
}

fn row_sp_base(r: &Row) -> Option<Row> {
    if r.coeff_is_one(0) {
        Some(r_sub(r, &r_var(0)))
    } else {
        None
    }
}

fn row_sp_off(r: &Row) -> Option<i64> {
    let base = row_sp_base(r)?;
    row_as_const(&base)?.to_i64()
}

fn row_bounded(n: usize, r: &Row) -> bool {
    r.max_var() <= n
}

fn subst_row(vals: &HashMap<usize, Row>, r: &Row) -> Row {
    let mut acc = r_const(r.c.clone());
    for (j, coeff) in &r.v {
        if !coeff.is_zero() {
            let vj = vals.get(j).cloned().unwrap_or_else(|| r_var(*j));
            acc = r_add(&acc, &r_scale(coeff, &vj));
        }
    }
    acc
}

fn subst_simple(sub: &HashMap<String, SExpr>, e: &SExpr) -> Option<SExpr> {
    let items = e.as_list()?;
    let head = items.first()?.as_atom()?;
    match head {
        "num" if items.len() == 2 => {
            let k = parse_int(items[1].as_atom()?).ok()?;
            if !k.is_negative() {
                Some(e.clone())
            } else {
                None
            }
        }
        "name" if items.len() == 2 => sub.get(items[1].as_atom()?).cloned(),
        "call" if items.len() >= 2 => {
            let mut out = Vec::with_capacity(items.len());
            out.push(items[0].clone());
            out.push(items[1].clone());
            for a in &items[2..] {
                out.push(subst_simple(sub, a)?);
            }
            Some(SExpr::List(out))
        }
        _ => None,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum EFlag {
    Unknown,
    Eq(Row, Row),
    Below(Row, Row),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FrameSpan {
    StdinSlice { off: i64, st: Row, ln: Row },
    SpecBytes { off: i64, sz: usize, ex: SExpr },
}

impl FrameSpan {
    fn bounded(&self, n: usize) -> bool {
        match self {
            FrameSpan::StdinSlice { st, ln, .. } => row_bounded(n, st) && row_bounded(n, ln),
            FrameSpan::SpecBytes { ex, .. } => sexpr_bounded(n, &[], ex) && no_sym_binders(ex),
        }
    }
    fn above(&self, lo: i64) -> bool {
        match self {
            FrameSpan::StdinSlice { off, .. } | FrameSpan::SpecBytes { off, .. } => lo <= *off,
        }
    }
    fn overlaps_const(&self, lo: i64, hi: i64) -> bool {
        match self {
            FrameSpan::SpecBytes { off, sz, .. } => {
                !((*off as i128) + (*sz as i128) <= (lo as i128) || (hi as i128) <= (*off as i128))
            }
            FrameSpan::StdinSlice { off, .. } => !((hi as i128) <= (*off as i128)),
        }
    }
    fn subst(&self, vals: &HashMap<usize, Row>) -> FrameSpan {
        match self {
            FrameSpan::StdinSlice { off, st, ln } => FrameSpan::StdinSlice {
                off: *off,
                st: subst_row(vals, st),
                ln: subst_row(vals, ln),
            },
            FrameSpan::SpecBytes { off, sz, ex } => FrameSpan::SpecBytes {
                off: *off,
                sz: *sz,
                ex: subst_sexpr(&vals_to_sub(vals), &[], ex),
            },
        }
    }
}

#[derive(Clone, Debug)]
struct ESym {
    regs: HashMap<usize, Row>,
    byte_regs: HashMap<usize, Row>,
    nvars: usize,
    facts: FactList,
    zf: EFlag,
    cf: EFlag,
    sp_off: i64,
    failed: bool,
    stdin_pos: Row,
    stdin_eof: bool,
    stdout_run: Option<(SExpr, usize, Row)>,
    spans: Vec<FrameSpan>,
}

impl ESym {
    fn sent_row(&self) -> Row {
        match &self.stdout_run {
            None => r_const_i64(0),
            Some((_, _, r)) => r.clone(),
        }
    }
    fn set_reg(&mut self, r: usize, v: Row) {
        self.regs.insert(r, v);
        self.byte_regs.remove(&r);
    }
    fn clear_reg(&mut self, r: usize) {
        self.regs.remove(&r);
        self.byte_regs.remove(&r);
    }
    fn set_byte_reg(&mut self, r: usize, idx: Row) {
        self.regs.remove(&r);
        self.byte_regs.insert(r, idx);
    }
}

#[derive(Clone, Debug)]
struct ExecPlace {
    pc: u64,
    nvars: usize,
    sp_off: i64,
    failed: bool,
    stdin_eof: bool,
    keep: Vec<usize>,
    loop_vars: Vec<(usize, usize)>,
    facts: Vec<Row>,
    stdin_pos: Row,
    stdout_run: Option<(SExpr, usize, Row)>,
    spans: Vec<FrameSpan>,
    decreases: Row,
}

#[derive(Clone, Debug)]
enum EItem {
    Refute(Vec<Row>, Vec<RefuteStep>),
    Live,
    Dead(Vec<Row>, Vec<RefuteStep>),
    Split(u64, Row),
    Fold {
        pc: u64,
        off: i64,
        def_name: String,
        branch: bool,
        peel_bytes_of: bool,
        target_ex: SExpr,
        let_witness: Option<Row>,
    },
}

#[derive(Clone, Debug)]
struct ExecProof {
    places: Vec<ExecPlace>,
    items: Vec<EItem>,
}

struct EStream<'a> {
    items: &'a [EItem],
    pos: usize,
}

impl<'a> EStream<'a> {
    fn pop(&mut self) -> Result<&'a EItem, String> {
        let item = self
            .items
            .get(self.pos)
            .ok_or_else(|| "exec-verify: proof ended early".to_string())?;
        self.pos += 1;
        Ok(item)
    }
    fn peek_directive(&mut self, pc: u64) -> Option<&'a EItem> {
        match self.items.get(self.pos) {
            Some(it @ EItem::Split(dpc, _)) if *dpc == pc => {
                self.pos += 1;
                Some(it)
            }
            Some(it @ EItem::Fold { pc: dpc, .. }) if *dpc == pc => {
                self.pos += 1;
                Some(it)
            }
            _ => None,
        }
    }
}

fn ev_entail(facts: &FactList, goal: &Row, stream: &mut EStream<'_>) -> Result<(), String> {
    if goal.v.is_empty() && !goal.c.is_negative() {
        return Ok(());
    }
    if facts.contains_exact(goal) {
        return Ok(());
    }
    match stream.pop()? {
        EItem::Refute(starts, steps) => {
            if r_refutes_rows_in(facts, &[r_neg(goal)], starts, steps) {
                Ok(())
            } else {
                Err("exec-verify: arithmetic refutation failed".to_string())
            }
        }
        other => Err(format!("exec-verify: expected arithmetic refutation, got {other:?}")),
    }
}

fn ev_entail_eq(facts: &FactList, a: &Row, b: &Row, stream: &mut EStream<'_>) -> Result<(), String> {
    ev_entail(facts, &r_sub(a, b), stream)?;
    ev_entail(facts, &r_sub(b, a), stream)
}

fn sys_nr_reg(arm: bool) -> usize { if arm { 8 } else { 0 } }
fn sys_arg0(arm: bool) -> usize { if arm { 0 } else { 7 } }
fn sys_arg1(arm: bool) -> usize { if arm { 1 } else { 6 } }
fn sys_arg2(_arm: bool) -> usize { 2 }
fn sys_ret_reg(_arm: bool) -> usize { 0 }
fn sys_read_nr(arm: bool) -> i64 { if arm { 63 } else { 0 } }
fn sys_write_nr(arm: bool) -> i64 { if arm { 64 } else { 1 } }
fn sys_exit_group_nr(arm: bool) -> i64 { if arm { 94 } else { 231 } }

fn step_value(
    bind: &HashMap<String, BindVal>,
    s: &ESym,
    e: &EffExpr,
    stream: &mut EStream<'_>,
) -> Result<(Option<Row>, EFlag), String> {
    let m64_minus_1 = pow2(64) - Int::one();
    match e {
        EffExpr::Number(n) => Ok((Some(r_const_u64(*n)), EFlag::Unknown)),
        EffExpr::Name(nm) => {
            if let Some(k) = eval_num_expr(bind, e) {
                return Ok((Some(r_const_u64(k)), EFlag::Unknown));
            }
            if let Some(r) = reg_of_bind(bind, nm) {
                return Ok((s.regs.get(&r).cloned(), EFlag::Unknown));
            }
            Err(format!("exec-verify: unknown name `{nm}` in `_start`"))
        }
        EffExpr::Call(f, args) => match f.as_str() {
            "add64" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad add64 arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => {
                        let sum = r_add(&a, &b);
                        ev_entail(&s.facts, &sum, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(m64_minus_1), &sum), stream)?;
                        Ok((Some(sum), EFlag::Unknown))
                    }
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            "sub64" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad sub64 arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => {
                        let diff = r_sub(&a, &b);
                        ev_entail(&s.facts, &diff, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(m64_minus_1), &diff), stream)?;
                        Ok((Some(diff), EFlag::Unknown))
                    }
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            "low32" => {
                if args.len() != 1 {
                    return Err("exec-verify: bad low32 arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                match ra {
                    Some(a) => {
                        let w32_m1 = pow2(32) - Int::one();
                        ev_entail(&s.facts, &a, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(w32_m1), &a), stream)?;
                        Ok((Some(a), EFlag::Unknown))
                    }
                    None => Ok((None, EFlag::Unknown)),
                }
            }
            "at" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad `at` arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let Some(d) = eval_signed_num(bind, &args[1]) else {
                    return Err("exec-verify: invalid `at` displacement".to_string());
                };
                match ra {
                    Some(a) => {
                        let sum = r_add(&a, &r_const(d));
                        ev_entail(&s.facts, &sum, stream)?;
                        ev_entail(&s.facts, &r_sub(&r_const(m64_minus_1), &sum), stream)?;
                        Ok((Some(sum), EFlag::Unknown))
                    }
                    None => Ok((None, EFlag::Unknown)),
                }
            }
            "equal" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad equal arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => Ok((None, EFlag::Eq(a, b))),
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            "below" => {
                if args.len() != 2 {
                    return Err("exec-verify: bad below arity".to_string());
                }
                let (ra, _) = step_value(bind, s, &args[0], stream)?;
                let (rb, _) = step_value(bind, s, &args[1], stream)?;
                match (ra, rb) {
                    (Some(a), Some(b)) => Ok((None, EFlag::Below(a, b))),
                    _ => Ok((None, EFlag::Unknown)),
                }
            }
            _ => Err(format!("exec-verify: unsupported call `{f}` in `_start`")),
        },
        EffExpr::Lane(_, _) => Err("exec-verify: vector lane unsupported in `_start`".to_string()),
    }
}

fn is_unknown_expr(e: &EffExpr) -> bool {
    matches!(e, EffExpr::Name(s) if s == "unknown")
}

fn step_stmt(
    spec: &ExecSpec,
    bind: &HashMap<String, BindVal>,
    s: &mut ESym,
    st: &EffStmt,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    match st {
        EffStmt::Nothing => Ok(()),
        EffStmt::Set(EffExpr::Name(dst), EffExpr::Call(f, args)) if f == "mem8" && args.len() == 2 => {
            let Some(dst_r) = reg_of_bind(bind, dst) else {
                return Err(format!("exec-verify: unknown destination register `{dst}` in mem8 load"));
            };
            if dst_r == RSP_IDX {
                return Err("exec-verify: mem8 load cannot target RSP".to_string());
            }
            let (bv, _) = if is_unknown_expr(&args[0]) {
                (None, EFlag::Unknown)
            } else {
                step_value(bind, s, &args[0], stream)?
            };
            let Some(base_off) = bv.as_ref().and_then(row_sp_off) else {
                return Err("exec-verify: mem8 load address not at constant stack offset".to_string());
            };
            let Some(k) = eval_num_expr(bind, &args[1]) else {
                return Err("exec-verify: mem8 load address not at constant stack offset".to_string());
            };
            if k >= (1u64 << 63) {
                return Err("exec-verify: mem8 load displacement too large".to_string());
            }
            let off128 = (base_off as i128) + (k as i128);
            if !((s.sp_off as i128) <= off128 && off128 < 0) {
                return Err("exec-verify: mem8 load outside active stack frame".to_string());
            }
            let off = off128 as i64;
            let found = s.spans.iter().find_map(|sp| match sp {
                FrameSpan::StdinSlice { off: s_off, st, ln } if *s_off <= off => {
                    Some((*s_off, st.clone(), ln.clone()))
                }
                _ => None,
            });
            let Some((s_off, st_row, ln_row)) = found else {
                return Err("exec-verify: mem8 load has no covering stdinSlice span".to_string());
            };
            ev_entail(&s.facts, &r_sub(&ln_row, &r_const(Int::from((off as i128) - (s_off as i128) + 1))), stream)?;
            s.set_byte_reg(dst_r, r_add(&st_row, &r_const(Int::from((off as i128) - (s_off as i128)))));
            Ok(())
        }
        EffStmt::Set(EffExpr::Call(f, args), EffExpr::Call(g, gargs))
            if f == "mem8" && args.len() == 2 && g == "low8" && gargs.len() == 1 =>
        {
            let EffExpr::Name(src_nm) = &gargs[0] else {
                return Err("exec-verify: unsupported mem8 store operand".to_string());
            };
            if is_number_letter(src_nm) {
                return Err(format!("exec-verify: mem8 store source `{src_nm}` is a number placeholder"));
            }
            let Some(src_r) = reg_of_bind(bind, src_nm) else {
                return Err(format!("exec-verify: unknown source register `{src_nm}` in mem8 store"));
            };
            let Some(idx_r) = s.byte_regs.get(&src_r).cloned() else {
                return Err(format!("exec-verify: mem8 store source register {src_r} does not hold a tracked stdin byte"));
            };
            let (bv, _) = if is_unknown_expr(&args[0]) {
                (None, EFlag::Unknown)
            } else {
                step_value(bind, s, &args[0], stream)?
            };
            let Some(base_off) = bv.as_ref().and_then(row_sp_off) else {
                return Err("exec-verify: mem8 store address not at constant stack offset".to_string());
            };
            let Some(k) = eval_num_expr(bind, &args[1]) else {
                return Err("exec-verify: mem8 store address not at constant stack offset".to_string());
            };
            if k >= (1u64 << 63) {
                return Err("exec-verify: mem8 store displacement too large".to_string());
            }
            let off128 = (base_off as i128) + (k as i128);
            if !((s.sp_off as i128) <= off128 && off128 < 0) {
                return Err("exec-verify: mem8 store outside active stack frame".to_string());
            }
            let off = off128 as i64;
            let mut new_spans = vec![FrameSpan::StdinSlice {
                off,
                st: idx_r,
                ln: r_const_i64(1),
            }];
            for sp in &s.spans {
                if let FrameSpan::SpecBytes { off: o, sz, .. } = sp {
                    if s.sp_off <= *o && ((*o as i128) + (*sz as i128) <= off128 || off128 + 1 <= (*o as i128)) {
                        new_spans.push(sp.clone());
                    }
                }
            }
            s.spans = new_spans;
            Ok(())
        }
        EffStmt::Set(EffExpr::Name(dst), v) => {
            let (vr, vf) = if is_unknown_expr(v) {
                (None, EFlag::Unknown)
            } else {
                step_value(bind, s, v, stream)?
            };
            if dst == "zf" {
                s.zf = vf;
                return Ok(());
            }
            if dst == "cf" {
                s.cf = vf;
                return Ok(());
            }
            let Some(r) = reg_of_bind(bind, dst) else {
                return Err(format!("exec-verify: unknown destination register `{dst}`"));
            };
            if r == RSP_IDX {
                let row = vr.ok_or_else(|| "exec-verify: stack pointer set to unknown value".to_string())?;
                let off = row_sp_off(&row)
                    .ok_or_else(|| "exec-verify: stack pointer must remain at a constant offset from entry sp".to_string())?;
                if -spec.stack <= off && off <= 0 {
                    s.set_reg(RSP_IDX, row);
                    s.sp_off = off;
                    Ok(())
                } else {
                    Err(format!("exec-verify: stack pointer offset {off} outside [-{}, 0]", spec.stack))
                }
            } else {
                match vr {
                    Some(row) => s.set_reg(r, row),
                    None => s.clear_reg(r),
                }
                Ok(())
            }
        }
        other => Err(format!("exec-verify: unsupported statement `{other:?}` in `_start`")),
    }
}

fn cond_cases(s: &ESym, flag: &str, want: bool) -> Option<(Vec<Vec<Row>>, Vec<Vec<Row>>)> {
    let base = match flag {
        "zf" => match &s.zf {
            EFlag::Eq(a, b) => Some((
                vec![vec![r_sub(a, b), r_sub(b, a)]],
                vec![
                    vec![r_sub(&r_sub(b, a), &r_const_i64(1))],
                    vec![r_sub(&r_sub(a, b), &r_const_i64(1))],
                ],
            )),
            _ => None,
        },
        "cf" => match &s.cf {
            EFlag::Below(a, b) => Some((
                vec![vec![r_sub(&r_sub(b, a), &r_const_i64(1))]],
                vec![vec![r_sub(a, b)]],
            )),
            _ => None,
        },
        "hi" => match (&s.zf, &s.cf) {
            (EFlag::Eq(a, b), EFlag::Below(a2, b2)) if a == a2 && b == b2 => Some((
                vec![vec![r_sub(&r_sub(a, b), &r_const_i64(1))]],
                vec![vec![r_sub(b, a)]],
            )),
            _ => None,
        },
        _ => None,
    }?;
    Some(if want { base } else { (base.1, base.0) })
}

fn parse_const_size(s: &str) -> Result<usize, String> {
    s.parse::<usize>()
        .map_err(|_| format!("exec-verify: non-constant buffer size `{s}`"))
}

fn callee_reg_of(c: &FnDecl, arg_regs: &[usize], name: &str) -> Option<usize> {
    for (a, &r) in c.args.iter().zip(arg_regs.iter()) {
        if a.name == name {
            return Some(r);
        }
    }
    None
}

fn step_call(
    defs: &HashMap<String, DefDecl>,
    table: &Table,
    spec: &ExecSpec,
    s: &ESym,
    link_reg: &Option<String>,
    c: &FnDecl,
    stream: &mut EStream<'_>,
) -> Result<ESym, String> {
    let c_arm = c.machine == "arm64";
    if c_arm != spec.arm64 {
        return Err("exec-verify: callee architecture mismatch".to_string());
    }
    let want_link = if spec.arm64 { Some(LINK_IDX) } else { None };
    let got_link = match link_reg {
        None => None,
        Some(r) => Some(reg_index_any(r).ok_or_else(|| format!("exec-verify: bad link reg `{r}`"))?),
    };
    if got_link != want_link {
        return Err("exec-verify: call instruction ABI mismatch".to_string());
    }
    if !c
        .needs
        .iter()
        .all(|w| spec.needs.iter().any(|h| table.covers(h, w)))
    {
        return Err("exec-verify: callee requires CPU feature not declared in executable `needs(...)`".to_string());
    }
    let distinct_args = {
        let mut seen = HashSet::new();
        c.args.iter().all(|a| seen.insert(a.name.as_str()))
    };
    let bounds_on_nums = c.below.iter().all(|(x, _)| {
        c.args
            .iter()
            .any(|a| a.name == *x && matches!(a.kind, ArgKind::Number))
    });
    let res_disj = match &c.result {
        None => true,
        Some(rn) => !c.args.iter().any(|a| a.name == *rn),
    };
    let has_inouts = c.args.iter().any(|a| matches!(a.kind, ArgKind::Inout(_)));
    let has_val_arr = c.args.iter().any(|a| matches!(a.kind, ArgKind::ValArray { .. }));
    if !(c.needsif.is_empty()
        && c.lanes.is_empty()
        && !has_val_arr
        && c.mbounds.is_empty()
        && c.reg_bounds.is_empty()
        && c.linpre.is_empty()
        && c.atleast.is_empty()
        && c.stackbits.is_none()
        && c.stacklin.is_none()
        && !has_inouts
        && distinct_args
        && bounds_on_nums
        && res_disj)
    {
        return Err("exec-verify: callee uses contract clause not yet supported in `_start` call".to_string());
    }
    let arg_reg_names = callee_arg_regs(c_arm, c);
    let arg_regs: Vec<usize> = arg_reg_names
        .iter()
        .map(|rn| reg_index_on(c_arm, rn))
        .collect::<Result<Vec<_>, _>>()?;
    for (ax, al_big) in &c.aligns {
        let al = al_big
            .to_i64()
            .ok_or_else(|| "exec-verify: callee alignment requirement not met by stack offset".to_string())?;
        if al <= 0 || 16 % al != 0 {
            return Err("exec-verify: callee alignment requirement not met by stack offset".to_string());
        }
        if let Some(pos) = c.args.iter().position(|a| a.name == *ax) {
            let r = arg_regs[pos];
            let off = s
                .regs
                .get(&r)
                .and_then(row_sp_off)
                .ok_or_else(|| "exec-verify: callee alignment requirement not met by stack offset".to_string())?;
            if off % al != 0 {
                return Err("exec-verify: callee alignment requirement not met by stack offset".to_string());
            }
        }
    }
    let keeps_names = callee_keeps_set(c_arm, c);
    let keeps_set: HashSet<usize> = keeps_names
        .iter()
        .map(|rn| reg_index_on(c_arm, rn))
        .collect::<Result<HashSet<_>, _>>()?;
    if arg_regs.contains(&RSP_IDX) || (spec.arm64 && arg_regs.contains(&LINK_IDX)) {
        return Err("exec-verify: callee argument overlaps RSP or LINK".to_string());
    }
    if keeps_set.contains(&RSP_IDX) || (spec.arm64 && keeps_set.contains(&LINK_IDX)) {
        return Err("exec-verify: callee keeps contains RSP or LINK".to_string());
    }
    if s.sp_off % 16 != 0 {
        return Err("exec-verify: stack pointer must be 16-byte aligned at call site".to_string());
    }
    let slot: i128 = if c_arm { 0 } else { 8 };
    if spec.stack < 0
        || c.stack < 0
        || -(spec.stack as i128) > (s.sp_off as i128) - slot - (c.stack as i128)
    {
        return Err("exec-verify: insufficient executable stack budget for callee".to_string());
    }
    if c.args.len() > arg_regs.len() {
        return Err("exec-verify: callee arity mismatch".to_string());
    }
    let mut sub: HashMap<String, SExpr> = HashMap::new();
    let mut sub_w: HashMap<String, SExpr> = HashMap::new();
    let mut outs: Vec<(String, i64, usize)> = Vec::new();
    let mut reads: Vec<(i64, Row)> = Vec::new();
    let mut all_b: HashMap<String, (i64, Row)> = HashMap::new();
    let m64_m1 = pow2(64) - Int::one();
    for (arg, &r) in c.args.iter().zip(arg_regs.iter()) {
        match &arg.kind {
            ArgKind::Out(ns) => {
                let n = parse_const_size(ns)?;
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee `&out` arg `{}` register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee `&out` arg `{}` not at constant stack offset", arg.name))?;
                if !((s.sp_off as i128) <= (off as i128) && (off as i128) + (n as i128) <= 0) {
                    return Err(format!("exec-verify: callee `&out` arg `{}` outside active stack frame", arg.name));
                }
                outs.push((arg.name.clone(), off, n));
                all_b.insert(arg.name.clone(), (off, r_const_u64(n as u64)));
            }
            ArgKind::Bytes(len_nm) => {
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee slice `{}` register unknown", arg.name))?;
                let lr = callee_reg_of(c, &arg_regs, len_nm).ok_or_else(|| format!("exec-verify: callee slice `{}` length register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee slice `{}` address unknown", arg.name))?;
                let lrow = s.regs.get(&lr).ok_or_else(|| format!("exec-verify: callee slice `{}` length unknown", arg.name))?;
                if s.sp_off > off {
                    return Err(format!("exec-verify: callee slice `{}` below active sp", arg.name));
                }
                ev_entail(&s.facts, lrow, stream)?;
                ev_entail(&s.facts, &r_sub(&r_const_i64(-off), lrow), stream)?;
                let matched = s.spans.iter().any(|sp| match sp {
                    FrameSpan::StdinSlice { off: so, st, ln } => *so == off && *st == r_const_i64(0) && ln == lrow,
                    _ => false,
                });
                let arg_ex = if matched {
                    ev_entail_eq(&s.facts, lrow, &r_var(1), stream)?;
                    s_name("stdin")
                } else {
                    let found = s.spans.iter().find_map(|sp| match sp {
                        FrameSpan::StdinSlice { off: so, st, ln } if *so == off => Some((st.clone(), ln.clone())),
                        _ => None,
                    });
                    let Some((st, ln)) = found else {
                        return Err(format!("exec-verify: callee slice `{}` has no matching stdinSlice span", arg.name));
                    };
                    ev_entail_eq(&s.facts, &ln, lrow, stream)?;
                    ev_entail(&s.facts, &st, stream)?;
                    let hi = r_add(&st, lrow);
                    ev_entail(&s.facts, &r_sub(&r_var(1), &hi), stream)?;
                    s_list(vec![s_atom("slice"), s_name("stdin"), row_to_sexpr(&st), row_to_sexpr(&hi)])
                };
                sub.insert(arg.name.clone(), arg_ex.clone());
                sub_w.insert(arg.name.clone(), arg_ex);
                reads.push((off, lrow.clone()));
                all_b.insert(arg.name.clone(), (off, lrow.clone()));
            }
            ArgKind::BytesConst(n) => {
                let n = *n;
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` not at constant stack offset", arg.name))?;
                if !((s.sp_off as i128) <= (off as i128) && (off as i128) + (n as i128) <= 0) {
                    return Err(format!("exec-verify: callee fixed arg `{}` outside active stack frame", arg.name));
                }
                let ex = if let Some(sp_ex) = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::SpecBytes { off: so, sz, ex } if *so == off && *sz == n => Some(ex.clone()),
                    _ => None,
                }) {
                    sp_ex
                } else {
                    let found = s.spans.iter().find_map(|sp| match sp {
                        FrameSpan::StdinSlice { off: so, st, ln } if *so == off => Some((st.clone(), ln.clone())),
                        _ => None,
                    });
                    let Some((st, ln)) = found else {
                        return Err(format!("exec-verify: callee fixed arg `{}` has no matching specBytes or stdinSlice span", arg.name));
                    };
                    let n_row = r_const_u64(n as u64);
                    ev_entail(&s.facts, &st, stream)?;
                    ev_entail(&s.facts, &r_sub(&ln, &n_row), stream)?;
                    let hi = r_add(&st, &n_row);
                    ev_entail(&s.facts, &r_sub(&r_var(1), &hi), stream)?;
                    s_list(vec![s_atom("slice"), s_name("stdin"), row_to_sexpr(&st), row_to_sexpr(&hi)])
                };
                sub.insert(arg.name.clone(), ex.clone());
                sub_w.insert(arg.name.clone(), ex);
                reads.push((off, r_const_u64(n as u64)));
                all_b.insert(arg.name.clone(), (off, r_const_u64(n as u64)));
            }
            ArgKind::Fixed(ns) => {
                let n = parse_const_size(ns)?;
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` register unknown", arg.name))?;
                let off = row_sp_off(rv).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` not at constant stack offset", arg.name))?;
                if !((s.sp_off as i128) <= (off as i128) && (off as i128) + (n as i128) <= 0) {
                    return Err(format!("exec-verify: callee fixed arg `{}` outside active stack frame", arg.name));
                }
                let ex = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::SpecBytes { off: so, sz, ex } if *so == off && *sz == n => Some(ex.clone()),
                    _ => None,
                }).ok_or_else(|| format!("exec-verify: callee fixed arg `{}` has no matching specBytes span", arg.name))?;
                sub_w.insert(arg.name.clone(), ex);
                reads.push((off, r_const_u64(n as u64)));
                all_b.insert(arg.name.clone(), (off, r_const_u64(n as u64)));
            }
            ArgKind::Number => {
                let rv = s.regs.get(&r).ok_or_else(|| format!("exec-verify: callee number arg `{}` register unknown", arg.name))?;
                ev_entail(&s.facts, rv, stream)?;
                ev_entail(&s.facts, &r_sub(&r_const(m64_m1.clone()), rv), stream)?;
                for (bx, bd) in &c.below {
                    if *bx == arg.name {
                        ev_entail(&s.facts, &r_sub(&r_const(bd - Int::one()), rv), stream)?;
                    }
                }
                let rx = row_to_sexpr(rv);
                sub.insert(arg.name.clone(), rx.clone());
                sub_w.insert(arg.name.clone(), rx);
            }
            _ => return Err("exec-verify: unsupported callee parameter kind".to_string()),
        }
    }
    outs.reverse();
    reads.reverse();
    for i in 0..outs.len() {
        let (_, o1, n1) = outs[i];
        for &(_, o2, n2) in &outs[i + 1..] {
            if !((o1 as i128) + (n1 as i128) <= (o2 as i128) || (o2 as i128) + (n2 as i128) <= (o1 as i128)) {
                return Err("exec-verify: callee output buffers overlap".to_string());
            }
        }
    }
    for &(_, oo, on) in &outs {
        for (ro, rlen) in &reads {
            if (oo as i128) + (on as i128) > (*ro as i128) {
                ev_entail(&s.facts, &r_sub(&r_const(Int::from((oo as i128) - (*ro as i128))), rlen), stream)?;
            }
        }
    }
    for (x, y, l) in &c.disjoint {
        if *l != Int::one() {
            return Err("exec-verify: callee `disjoint` granularity other than 1 not supported".to_string());
        }
        let Some((ox, lx)) = all_b.get(x) else {
            return Err(format!("exec-verify: callee `disjoint` references unknown buffer `{x}`"));
        };
        let Some((oy, ly)) = all_b.get(y) else {
            return Err(format!("exec-verify: callee `disjoint` references unknown buffer `{y}`"));
        };
        if ox <= oy {
            ev_entail(&s.facts, &r_sub(&r_const_i64(*oy - *ox), lx), stream)?;
        } else {
            ev_entail(&s.facts, &r_sub(&r_const_i64(*ox - *oy), ly), stream)?;
        }
    }
    if outs.len() != 1 {
        return Err("exec-verify: callee must have exactly one `&out` buffer".to_string());
    }
    let (out_nm, out_off, out_sz) = &outs[0];
    let ex_new = if c.ensures.len() == 1 && c.ensuresw.is_empty() {
        let (run, lo, hi, val) = &c.ensures[0];
        let want_lo = SExpr::List(vec![SExpr::Atom("num".to_string()), SExpr::Atom("0".to_string())]);
        let want_hi = SExpr::List(vec![SExpr::Atom("num".to_string()), SExpr::Atom(out_sz.to_string())]);
        if run != out_nm || *lo != want_lo || *hi != want_hi {
            return Err("exec-verify: callee `ensures` does not cover full output buffer".to_string());
        }
        let direct_id = (|| {
            let items = val.as_list()?;
            if items.len() != 3 || items[0].as_atom() != Some("call") {
                return None;
            }
            let g = items[1].as_atom()?;
            let src_nm = sexpr_as_name(&items[2])?;
            if is_identity_byte_def(defs, g, *out_sz)
                && !OWN_BUILTINS.contains(&g)
                && c.args
                    .iter()
                    .any(|a| a.name == src_nm && matches!(a.kind, ArgKind::BytesConst(m) if m == *out_sz))
            {
                sub.get(src_nm).cloned()
            } else {
                None
            }
        })();
        direct_id
            .or_else(|| subst_simple(&sub, val))
            .ok_or_else(|| "exec-verify: cannot substitute callee `ensures` expression".to_string())?
    } else if c.ensures.is_empty() && c.ensuresw.len() == 1 {
        let (run, part, val) = &c.ensuresw[0];
        if run != out_nm || part.is_some() {
            return Err("exec-verify: callee `ensuresW` must cover whole output buffer".to_string());
        }
        subst_simple(&sub_w, val).ok_or_else(|| "exec-verify: cannot substitute callee `ensuresW` expression".to_string())?
    } else {
        return Err("exec-verify: callee must have one matching `ensures`/`ensuresW`".to_string());
    };
    let mut new_spans = vec![FrameSpan::SpecBytes {
        off: *out_off,
        sz: *out_sz,
        ex: ex_new,
    }];
    for sp in &s.spans {
        if sp.above(s.sp_off) && !sp.overlaps_const(*out_off, *out_off + (*out_sz as i64)) {
            new_spans.push(sp.clone());
        }
    }
    let kept_regs = s
        .regs
        .iter()
        .filter(|&(r, _)| *r == RSP_IDX || keeps_set.contains(r))
        .map(|(r, v)| (*r, v.clone()))
        .collect();
    Ok(ESym {
        regs: kept_regs,
        byte_regs: HashMap::new(),
        nvars: s.nvars,
        facts: s.facts.clone(),
        zf: EFlag::Unknown,
        cf: EFlag::Unknown,
        sp_off: s.sp_off,
        failed: s.failed,
        stdin_pos: s.stdin_pos.clone(),
        stdin_eof: s.stdin_eof,
        stdout_run: s.stdout_run.clone(),
        spans: new_spans,
    })
}

fn after_sys_sym(arm: bool, mut s: ESym, ret_row: Row) -> ESym {
    s.set_reg(sys_ret_reg(arm), ret_row);
    if !arm {
        s.clear_reg(1);
        s.clear_reg(11);
    }
    s.byte_regs.clear();
    s.zf = EFlag::Unknown;
    s.cf = EFlag::Unknown;
    s
}

fn step_syscall(spec: &ExecSpec, s: &ESym, stream: &mut EStream<'_>) -> Result<Vec<ESym>, String> {
    let arm = spec.arm64;
    let nr = s
        .regs
        .get(&sys_nr_reg(arm))
        .and_then(row_as_const)
        .and_then(|k| k.to_i64())
        .ok_or_else(|| "exec-verify: syscall number is not a known constant".to_string())?;
    let m64 = pow2(64);
    if nr == sys_exit_group_nr(arm) {
        let code_row = s
            .regs
            .get(&sys_arg0(arm))
            .ok_or_else(|| "exec-verify: exit_group status register unknown".to_string())?;
        if s.failed {
            ev_entail(&s.facts, &r_sub(code_row, &r_const_i64(1)), stream)?;
            ev_entail(&s.facts, &r_sub(&r_const_i64(255), code_row), stream)?;
            Ok(Vec::new())
        } else {
            ev_entail_eq(&s.facts, code_row, &r_const_i64(0), stream)?;
            ev_entail_eq(&s.facts, &s.stdin_pos, &r_var(1), stream)?;
            match &s.stdout_run {
                Some((ex, sz, sent)) => {
                    if *ex == spec.out_expr {
                        ev_entail_eq(&s.facts, sent, &r_const_u64(*sz as u64), stream)?;
                        Ok(Vec::new())
                    } else {
                        Err("exec-verify: stdout expression at exit_group(0) does not match Carol's contract".to_string())
                    }
                }
                None => Err("exec-verify: stdout is empty at exit_group(0)".to_string()),
            }
        }
    } else if nr == sys_read_nr(arm) {
        let fd = s.regs.get(&sys_arg0(arm)).and_then(row_as_const);
        let (Some(buf_row), Some(len_row)) = (s.regs.get(&sys_arg1(arm)), s.regs.get(&sys_arg2(arm))) else {
            return Err("exec-verify: `read` must target fd 0 with known buffer and length".to_string());
        };
        if fd != Some(Int::zero()) {
            return Err("exec-verify: `read` must target fd 0".to_string());
        }
        let rel_buf = row_sp_base(buf_row)
            .ok_or_else(|| "exec-verify: read buffer is not relative to initial sp".to_string())?;
        ev_entail(&s.facts, &r_add(&rel_buf, &r_const_i64(spec.stack)), stream)?;
        ev_entail(&s.facts, &r_sub(len_row, &r_const_i64(1)), stream)?;
        ev_entail(&s.facts, &r_sub(&r_const_i64(0), &r_add(&rel_buf, len_row)), stream)?;
        let prev_slice = s.spans.iter().find_map(|sp| match sp {
            FrameSpan::StdinSlice { off, st, ln }
                if rel_buf == r_add(&r_const_i64(*off), ln) && r_add(st, ln) == s.stdin_pos =>
            {
                Some((*off, st.clone(), ln.clone()))
            }
            _ => None,
        });
        let mut kept_specs: Vec<FrameSpan> = Vec::new();
        for sp in &s.spans {
            if let FrameSpan::SpecBytes { off, sz, .. } = sp {
                ev_entail(
                    &s.facts,
                    &r_sub(&rel_buf, &r_const_i64(*off + (*sz as i64))),
                    stream,
                )?;
                kept_specs.push(sp.clone());
            }
        }
        let mut s_eof = s.clone();
        s_eof.facts.push(r_sub(&s.stdin_pos, &r_var(1)));
        s_eof.facts.push(r_sub(&r_var(1), &s.stdin_pos));
        s_eof.stdin_eof = true;
        let s_eof = after_sys_sym(arm, s_eof, r_const_i64(0));

        let k_var = r_var(s.nvars);
        let mut new_spans = match prev_slice {
            Some((off, st, ln)) => vec![FrameSpan::StdinSlice { off, st, ln: r_add(&ln, &k_var) }],
            None => match row_as_const(&rel_buf).and_then(|k| k.to_i64()) {
                Some(off) => vec![FrameSpan::StdinSlice { off, st: s.stdin_pos.clone(), ln: k_var.clone() }],
                None => Vec::new(),
            },
        };
        new_spans.extend(kept_specs);
        let mut s_read = s.clone();
        s_read.nvars = s.nvars + 1;
        s_read.facts.push(r_sub(&r_sub(&r_var(1), &s.stdin_pos), &k_var));
        s_read.facts.push(r_sub(len_row, &k_var));
        s_read.facts.push(r_sub(&k_var, &r_const_i64(1)));
        s_read.stdin_pos = r_add(&s.stdin_pos, &k_var);
        s_read.spans = new_spans;
        let s_read = after_sys_sym(arm, s_read, k_var);

        let e_var = r_var(s.nvars);
        let mut s_err = s.clone();
        s_err.nvars = s.nvars + 1;
        s_err.facts.push(r_sub(&r_const(&m64 - Int::one()), &e_var));
        s_err.facts.push(r_sub(&e_var, &r_const(&m64 - Int::from(4095u64))));
        s_err.failed = true;
        s_err.spans.clear();
        let s_err = after_sys_sym(arm, s_err, e_var);
        Ok(vec![s_eof, s_read, s_err])
    } else if nr == sys_write_nr(arm) {
        let fd = s.regs.get(&sys_arg0(arm)).and_then(row_as_const);
        let (Some(buf_row), Some(len_row)) = (s.regs.get(&sys_arg1(arm)), s.regs.get(&sys_arg2(arm))) else {
            return Err("exec-verify: `write` must target fd 1 with known buffer and length".to_string());
        };
        if fd != Some(Int::one()) {
            return Err("exec-verify: `write` must target fd 1".to_string());
        }
        let rel_buf = row_sp_base(buf_row)
            .ok_or_else(|| "exec-verify: write buffer is not relative to initial sp".to_string())?;
        ev_entail(&s.facts, &r_add(&rel_buf, &r_const_i64(spec.stack)), stream)?;
        ev_entail(&s.facts, &r_sub(len_row, &r_const_i64(1)), stream)?;
        ev_entail(&s.facts, &r_sub(&r_const_i64(0), &r_add(&rel_buf, len_row)), stream)?;
        let sent_row = s.sent_row();
        let (ex, sz) = s
            .spans
            .iter()
            .find_map(|sp| match sp {
                FrameSpan::SpecBytes { off, sz, ex } => {
                    let ok_ex = match &s.stdout_run {
                        None => sexpr_no_sym_vars(&[], ex),
                        Some((e0, sz0, _)) => e0 == ex && sz0 == sz,
                    };
                    if ok_ex && rel_buf == r_add(&r_const_i64(*off), &sent_row) {
                        Some((ex.clone(), *sz))
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .ok_or_else(|| "exec-verify: write buffer does not match expected stdout specBytes prefix".to_string())?;
        ev_entail(&s.facts, &sent_row, stream)?;
        ev_entail(&s.facts, &r_sub(&r_const_u64(sz as u64), &r_add(&sent_row, len_row)), stream)?;
        let k_var = r_var(s.nvars);
        let mut s_wrote = s.clone();
        s_wrote.nvars = s.nvars + 1;
        s_wrote.facts.push(r_sub(len_row, &k_var));
        s_wrote.facts.push(r_sub(&k_var, &r_const_i64(1)));
        s_wrote.stdout_run = Some((ex, sz, r_add(&sent_row, &k_var)));
        let s_wrote = after_sys_sym(arm, s_wrote, k_var);

        let e_var = r_var(s.nvars);
        let mut s_err = s.clone();
        s_err.nvars = s.nvars + 1;
        s_err.facts.push(r_sub(&r_const(&m64 - Int::one()), &e_var));
        s_err.facts.push(r_sub(&e_var, &r_const(&m64 - Int::from(4095u64))));
        s_err.failed = true;
        let s_err = after_sys_sym(arm, s_err, e_var);
        Ok(vec![s_wrote, s_err])
    } else {
        Err(format!("exec-verify: forbidden Linux syscall number {nr}"))
    }
}

fn all_distinct_usize(xs: &[usize]) -> bool {
    let mut s = HashSet::new();
    xs.iter().all(|&x| s.insert(x))
}

fn place_valid(spec: &ExecSpec, pl: &ExecPlace) -> bool {
    2 <= pl.nvars
        && -spec.stack <= pl.sp_off
        && pl.sp_off <= 0
        && pl.keep.contains(&RSP_IDX)
        && all_distinct_usize(&pl.keep)
        && pl
            .loop_vars
            .iter()
            .all(|&(r, v)| !pl.keep.contains(&r) && 2 <= v && v < pl.nvars)
        && (0..(pl.nvars - 2)).all(|k| pl.loop_vars.iter().any(|&(_, v)| v == k + 2))
        && all_distinct_usize(&pl.loop_vars.iter().map(|&(_, v)| v).collect::<Vec<_>>())
        && all_distinct_usize(&pl.loop_vars.iter().map(|&(r, _)| r).collect::<Vec<_>>())
        && pl.facts.iter().all(|f| row_bounded(pl.nvars, f))
        && row_bounded(pl.nvars, &pl.stdin_pos)
        && row_bounded(pl.nvars, &pl.decreases)
        && pl.spans.iter().all(|sp| sp.bounded(pl.nvars))
        && match &pl.stdout_run {
            None => true,
            Some((pe, _, r)) => sexpr_no_sym_vars(&[], pe) && no_sym_binders(pe) && row_bounded(pl.nvars, r),
        }
}

fn check_place_arrival(
    spec: &ExecSpec,
    first: &ESym,
    pl: &ExecPlace,
    s: &ESym,
    prev_dec: Option<&Row>,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    if s.sp_off != pl.sp_off {
        return Err("exec-verify: stack offset mismatch at loop place".to_string());
    }
    if s.failed != pl.failed {
        return Err("exec-verify: I/O failed flag mismatch at loop place".to_string());
    }
    if s.stdin_eof != pl.stdin_eof {
        return Err("exec-verify: stdinEof flag mismatch at loop place".to_string());
    }
    for &r in &pl.keep {
        let (Some(v0), Some(v1)) = (first.regs.get(&r), s.regs.get(&r)) else {
            return Err(format!("exec-verify: kept register {r} unknown at loop place"));
        };
        ev_entail_eq(&s.facts, v1, v0, stream)?;
    }
    let m64_m1 = pow2(64) - Int::one();
    let mut vals: HashMap<usize, Row> = HashMap::new();
    vals.insert(0, r_var(0));
    vals.insert(1, r_var(1));
    for &(r, vid) in &pl.loop_vars {
        let rv = s
            .regs
            .get(&r)
            .ok_or_else(|| format!("exec-verify: loop variable register {r} unknown at loop place"))?;
        ev_entail(&s.facts, rv, stream)?;
        ev_entail(&s.facts, &r_sub(&r_const(m64_m1.clone()), rv), stream)?;
        vals.insert(vid, rv.clone());
    }
    for f in &pl.facts {
        ev_entail(&s.facts, &subst_row(&vals, f), stream)?;
    }
    ev_entail_eq(&s.facts, &s.stdin_pos, &subst_row(&vals, &pl.stdin_pos), stream)?;
    match (&pl.stdout_run, &s.stdout_run) {
        (None, None) => {}
        (Some((pe, psz, pr)), Some((se, ssz, sr))) => {
            if pe == se && psz == ssz {
                ev_entail_eq(&s.facts, sr, &subst_row(&vals, pr), stream)?;
            } else {
                return Err("exec-verify: stdoutRun mismatch at loop place".to_string());
            }
        }
        (Some((pe, psz, pr)), None) => {
            let has_shape = s.spans.iter().any(|sp| match sp {
                FrameSpan::SpecBytes { sz, ex, .. } => sz == psz && ex == pe && sexpr_no_sym_vars(&[], ex),
                _ => false,
            });
            if !has_shape {
                return Err("exec-verify: missing specBytes witness for empty stdoutRun at loop place".to_string());
            }
            ev_entail_eq(&s.facts, &subst_row(&vals, pr), &r_const_i64(0), stream)?;
        }
        (None, Some(_)) => return Err("exec-verify: stdoutRun presence mismatch at loop place".to_string()),
    }
    for psp in &pl.spans {
        match psp.subst(&vals) {
            FrameSpan::SpecBytes { off, sz, ex } => {
                let found = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::SpecBytes { off: o, sz: s0, ex: e0 } if *o == off && *s0 == sz => Some(e0.clone()),
                    _ => None,
                });
                let Some(cur_ex) = found else {
                    return Err("exec-verify: missing specBytes span at loop place".to_string());
                };
                spec_expr_eq(&s.facts, &ex, &cur_ex, stream)?;
            }
            FrameSpan::StdinSlice { off, st, ln } => {
                let found = s.spans.iter().find_map(|sp| match sp {
                    FrameSpan::StdinSlice { off: o, st: s0, ln: l0 } if *o == off => Some((s0.clone(), l0.clone())),
                    _ => None,
                });
                match found {
                    Some((st0, ln0)) => {
                        ev_entail_eq(&s.facts, &st0, &st, stream)?;
                        ev_entail_eq(&s.facts, &ln0, &ln, stream)?;
                    }
                    None => {
                        if -spec.stack <= off && off <= 0 {
                            ev_entail(&s.facts, &st, stream)?;
                            ev_entail(&s.facts, &r_sub(&r_var(1), &st), stream)?;
                            ev_entail_eq(&s.facts, &ln, &r_const_i64(0), stream)?;
                        } else {
                            return Err("exec-verify: missing stdinSlice span at loop place".to_string());
                        }
                    }
                }
            }
        }
    }
    let dec_now = subst_row(&vals, &pl.decreases);
    ev_entail(&s.facts, &dec_now, stream)?;
    if let Some(d0) = prev_dec {
        ev_entail(&s.facts, &r_sub(&r_sub(d0, &dec_now), &r_const_i64(1)), stream)?;
    }
    Ok(())
}

fn base_facts_list(spec: &ExecSpec) -> Vec<Row> {
    let m64_m1 = pow2(64) - Int::one();
    let mut fs = vec![
        r_sub(&r_var(0), &r_const_i64(spec.stack)),
        r_sub(&r_const(m64_m1), &r_var(0)),
        r_var(1),
    ];
    if let Some(m) = spec.max_stdin {
        fs.push(r_sub(&r_const_u64(m), &r_var(1)));
    }
    fs
}

fn abstract_at_place(spec: &ExecSpec, first: &ESym, pl: &ExecPlace) -> ESym {
    let mut regs = HashMap::new();
    for &r in &pl.keep {
        if let Some(rv) = first.regs.get(&r) {
            if row_bounded(2, rv) {
                regs.insert(r, rv.clone());
            }
        }
    }
    for &(r, vid) in &pl.loop_vars {
        regs.insert(r, r_var(vid));
    }
    let m64_m1 = pow2(64) - Int::one();
    let mut facts = FactList::new();
    for f in &pl.facts {
        facts.push(f.clone());
    }
    for &(_, vid) in &pl.loop_vars {
        facts.push(r_var(vid));
        facts.push(r_sub(&r_const(m64_m1.clone()), &r_var(vid)));
    }
    for f in base_facts_list(spec) {
        facts.push(f);
    }
    ESym {
        regs,
        byte_regs: HashMap::new(),
        nvars: pl.nvars,
        facts,
        zf: EFlag::Unknown,
        cf: EFlag::Unknown,
        sp_off: pl.sp_off,
        failed: pl.failed,
        stdin_pos: pl.stdin_pos.clone(),
        stdin_eof: pl.stdin_eof,
        stdout_run: pl.stdout_run.clone(),
        spans: pl.spans.clone(),
    }
}

fn entry_esym(spec: &ExecSpec) -> ESym {
    let mut regs = HashMap::new();
    regs.insert(RSP_IDX, r_var(0));
    let mut facts = FactList::new();
    for f in base_facts_list(spec) {
        facts.push(f);
    }
    ESym {
        regs,
        byte_regs: HashMap::new(),
        nvars: 2,
        facts,
        zf: EFlag::Unknown,
        cf: EFlag::Unknown,
        sp_off: 0,
        failed: false,
        stdin_pos: r_const_i64(0),
        stdin_eof: false,
        stdout_run: None,
        spans: Vec::new(),
    }
}

struct DecodedInstr {
    next: u64,
    need: Option<String>,
    effect: Vec<EffStmt>,
    bind: HashMap<String, BindVal>,
}

fn decode_start_code(table: &Table, start_fn: &FnDecl) -> Result<HashMap<u64, DecodedInstr>, String> {
    let mut out = HashMap::new();
    for (&pc, (next, need_opt, row_text)) in &start_fn.instrs {
        if let Some(ref w) = need_opt {
            if !table.has_feature(w) {
                return Err(format!("unknown processor feature `{w}` (in `_start`)"));
            }
        }
        let toks = parse_row(row_text)?;
        let Some((row, bind)) = table.find(&toks) else {
            return Err(format!("no table row matches `{row_text}` (in `_start`)"));
        };
        if !row.way_needs.contains(need_opt) {
            return Err(format!("instruction `{row_text}` feature mismatch (in `_start`)"));
        }
        out.insert(
            pc,
            DecodedInstr {
                next: *next,
                need: need_opt.clone(),
                effect: row.effect.clone(),
                bind,
            },
        );
    }
    Ok(out)
}

fn call_target_of(i: &DecodedInstr) -> Option<(String, Option<String>)> {
    if i.effect.len() != 1 {
        return None;
    }
    match &i.effect[0] {
        EffStmt::Call(EffExpr::Name(nm), link) => {
            if let Some(ref lr) = link {
                reg_index_any(lr)?;
            }
            match i.bind.get(nm) {
                Some(BindVal::Num(target)) => Some((target.clone(), link.clone())),
                _ => None,
            }
        }
        _ => None,
    }
}

fn explore_cases(
    defs: &HashMap<String, DefDecl>,
    table: &Table,
    spec: &ExecSpec,
    callees: &HashMap<String, FnDecl>,
    code: &HashMap<u64, DecodedInstr>,
    places: &HashMap<u64, ExecPlace>,
    fuel: usize,
    active: Option<&(u64, ESym, ExecPlace)>,
    s: &ESym,
    pc: u64,
    cases: &[Vec<Row>],
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    for extra in cases {
        match stream.pop()? {
            EItem::Dead(starts, steps) => {
                if !r_refutes_rows_in(&s.facts, extra, starts, steps) {
                    return Err(format!("exec-verify: dead-branch refutation failed at pc {pc}"));
                }
            }
            EItem::Live => {
                let mut s2 = s.clone();
                for r in extra {
                    s2.facts.push(r.clone());
                }
                explore(defs, table, spec, callees, code, places, fuel, active, &s2, pc, stream)?;
            }
            _ => {
                return Err(format!("exec-verify: expected `live` or `dead` branch item at pc {pc}"));
            }
        }
    }
    Ok(())
}

fn explore_instr(
    defs: &HashMap<String, DefDecl>,
    table: &Table,
    spec: &ExecSpec,
    callees: &HashMap<String, FnDecl>,
    code: &HashMap<u64, DecodedInstr>,
    places: &HashMap<u64, ExecPlace>,
    fuel: usize,
    active: Option<&(u64, ESym, ExecPlace)>,
    s: &ESym,
    pc: u64,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    let i = code
        .get(&pc)
        .ok_or_else(|| format!("exec-verify: no instruction at offset {pc}"))?;
    if let Some(ref w) = i.need {
        if !spec.needs.iter().any(|h| table.covers(h, w)) {
            return Err(format!(
                "exec-verify: instruction at {pc} needs feature `{w}` not in executable `needs(...)`"
            ));
        }
    }
    if i.effect.len() == 1 && matches!(i.effect[0], EffStmt::Syscall) {
        let branches = step_syscall(spec, s, stream)?;
        for b in &branches {
            explore(defs, table, spec, callees, code, places, fuel, active, b, i.next, stream)?;
        }
        return Ok(());
    }
    if let Some((name, link)) = call_target_of(i) {
        let c = callees
            .get(&name)
            .ok_or_else(|| format!("exec-verify: call to unknown pure function `{name}`"))?;
        let s_next = step_call(defs, table, spec, s, &link, c, stream)?;
        return explore(defs, table, spec, callees, code, places, fuel, active, &s_next, i.next, stream);
    }
    if i.effect.len() == 1 {
        if let EffStmt::Jump(ref tgt, ref cond) = i.effect[0] {
            let tpc = eval_num_expr(&i.bind, tgt)
                .ok_or_else(|| format!("exec-verify: unreadable jump target at pc {pc}"))?;
            match cond {
                None => return explore(defs, table, spec, callees, code, places, fuel, active, s, tpc, stream),
                Some((flag, want)) => {
                    let (t_cases, f_cases) = cond_cases(s, flag, *want)
                        .ok_or_else(|| format!("exec-verify: jump on unknown flag `{flag}` at pc {pc}"))?;
                    explore_cases(defs, table, spec, callees, code, places, fuel, active, s, tpc, &t_cases, stream)?;
                    explore_cases(defs, table, spec, callees, code, places, fuel, active, s, i.next, &f_cases, stream)?;
                    return Ok(());
                }
            }
        }
    }
    let mut s_next = s.clone();
    for st in &i.effect {
        step_stmt(spec, &i.bind, &mut s_next, st, stream)?;
    }
    explore(defs, table, spec, callees, code, places, fuel, active, &s_next, i.next, stream)
}

fn explore(
    defs: &HashMap<String, DefDecl>,
    table: &Table,
    spec: &ExecSpec,
    callees: &HashMap<String, FnDecl>,
    code: &HashMap<u64, DecodedInstr>,
    places: &HashMap<u64, ExecPlace>,
    fuel: usize,
    active: Option<&(u64, ESym, ExecPlace)>,
    s: &ESym,
    pc: u64,
    stream: &mut EStream<'_>,
) -> Result<(), String> {
    if fuel == 0 {
        return Err("exec-verify: exploration exceeded fuel".to_string());
    }
    let next_fuel = fuel - 1;
    if let Some(dir) = stream.peek_directive(pc) {
        match dir {
            EItem::Split(_, r) => {
                if !row_bounded(s.nvars, r) {
                    return Err("exec-verify: `esplit` row out of range".to_string());
                }
                let mut s_pos = s.clone();
                s_pos.facts.push(r.clone());
                explore(defs, table, spec, callees, code, places, next_fuel, active, &s_pos, pc, stream)?;
                let mut s_neg = s.clone();
                s_neg.facts.push(r_neg(r));
                return explore(defs, table, spec, callees, code, places, next_fuel, active, &s_neg, pc, stream);
            }
            EItem::Fold {
                off,
                def_name,
                branch,
                peel_bytes_of,
                target_ex,
                let_witness,
                ..
            } => {
                let s_next = apply_fold(
                    defs,
                    s,
                    *off,
                    def_name,
                    *branch,
                    *peel_bytes_of,
                    target_ex,
                    let_witness.as_ref(),
                    stream,
                )?;
                return explore(defs, table, spec, callees, code, places, next_fuel, active, &s_next, pc, stream);
            }
            _ => unreachable!(),
        }
    }
    if let Some((apc, first, pl)) = active {
        if *apc == pc {
            return check_place_arrival(spec, first, pl, s, Some(&pl.decreases), stream);
        }
    }
    if let Some(pl) = places.get(&pc) {
        if !place_valid(spec, pl) {
            return Err(format!("exec-verify: invalid loop place at pc {pc}"));
        }
        let keep_b2 = pl
            .keep
            .iter()
            .all(|r| s.regs.get(r).map_or(false, |rv| row_bounded(2, rv)));
        if !keep_b2 {
            return Err(format!("exec-verify: kept register at loop place {pc} not bounded by entry variables"));
        }
        check_place_arrival(spec, s, pl, s, None, stream)?;
        let abs = abstract_at_place(spec, s, pl);
        let new_active = (pc, s.clone(), pl.clone());
        return explore_instr(defs, table, spec, callees, code, places, next_fuel, Some(&new_active), &abs, pc, stream);
    }
    explore_instr(defs, table, spec, callees, code, places, next_fuel, active, s, pc, stream)
}

fn parse_exec_row_words(ws: &[&str]) -> Result<Row, String> {
    if ws.is_empty() {
        return Err("refused: empty exec proof row".to_string());
    }
    let c = parse_int(ws[0])?;
    let mut cs = Vec::with_capacity(ws.len() - 1);
    for &w in &ws[1..] {
        cs.push(parse_int(w)?);
    }
    if cs.last().map_or(false, |x| x.is_zero()) {
        return Err("refused: trailing zero coefficient in exec proof row".to_string());
    }
    Ok(r_new(c, cs))
}

fn parse_bool_word(s: &str) -> Result<bool, String> {
    match s {
        "true" | "1" => Ok(true),
        "false" | "0" => Ok(false),
        _ => Err(format!("refused: expected bool (`true`/`false`), got `{s}`")),
    }
}

fn parse_exec_proof_lines(arm: bool, lines: &[String]) -> Result<ExecProof, String> {
    let mut places: Vec<ExecPlace> = Vec::new();
    let mut items: Vec<EItem> = Vec::new();
    let mut in_place = false;
    let mut pending_dead = false;
    let mut start_rows: Vec<Row> = Vec::new();
    let mut steps: Vec<RefuteStep> = Vec::new();
    for line in lines {
        let ws: Vec<&str> = line.split(' ').filter(|s| !s.is_empty()).collect();
        if ws.is_empty() {
            continue;
        }
        match ws[0] {
            "eplace" => {
                if ws.len() != 6 {
                    return Err(format!("refused: bad `eplace` record `{line}`"));
                }
                if !start_rows.is_empty() || pending_dead {
                    return Err("refused: `eplace` inside open arithmetic derivation".to_string());
                }
                let pc: u64 = ws[1].parse().map_err(|_| format!("cannot read pc in `{line}`"))?;
                let nvars: usize = ws[2].parse().map_err(|_| format!("cannot read nvars in `{line}`"))?;
                let sp_off: i64 = ws[3].parse().map_err(|_| format!("cannot read spOff in `{line}`"))?;
                let failed = parse_bool_word(ws[4])?;
                let stdin_eof = parse_bool_word(ws[5])?;
                if places.iter().any(|p| p.pc == pc) {
                    return Err(format!("refused: duplicate `eplace` at pc {pc}"));
                }
                places.push(ExecPlace {
                    pc,
                    nvars,
                    sp_off,
                    failed,
                    stdin_eof,
                    keep: Vec::new(),
                    loop_vars: Vec::new(),
                    facts: Vec::new(),
                    stdin_pos: r_const_i64(0),
                    stdout_run: None,
                    spans: Vec::new(),
                    decreases: r_const_i64(0),
                });
                in_place = true;
            }
            "ekeep" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `ekeep` outside `eplace`".to_string());
                }
                let pl = places.last_mut().unwrap();
                for &rn in &ws[1..] {
                    pl.keep.push(reg_index_on(arm, rn)?);
                }
            }
            "eloop" => {
                if ws.len() != 3 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `eloop` `{line}`"));
                }
                let r = reg_index_on(arm, ws[1])?;
                let vid: usize = ws[2].parse().map_err(|_| format!("cannot read vid in `{line}`"))?;
                places.last_mut().unwrap().loop_vars.push((r, vid));
            }
            "efact" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `efact` outside `eplace`".to_string());
                }
                places.last_mut().unwrap().facts.push(parse_exec_row_words(&ws[1..])?);
            }
            "einpos" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `einpos` outside `eplace`".to_string());
                }
                places.last_mut().unwrap().stdin_pos = parse_exec_row_words(&ws[1..])?;
            }
            "edec" => {
                if !in_place || places.is_empty() {
                    return Err("refused: `edec` outside `eplace`".to_string());
                }
                places.last_mut().unwrap().decreases = parse_exec_row_words(&ws[1..])?;
            }
            "eout" => {
                if ws.len() < 3 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `eout` `{line}`"));
                }
                let sz: usize = ws[1].parse().map_err(|_| format!("cannot read size in `{line}`"))?;
                let rest = ws[2..].join(" ");
                let parts: Vec<&str> = rest.split('|').map(|p| p.trim()).collect();
                if parts.len() != 2 {
                    return Err(format!("refused: expected `eout SZ EXPR | ROW` in `{line}`"));
                }
                let ex = parse_sexpr(parts[0])?;
                let rws: Vec<&str> = parts[1].split(' ').filter(|s| !s.is_empty()).collect();
                let row = parse_exec_row_words(&rws)?;
                places.last_mut().unwrap().stdout_run = Some((ex, sz, row));
            }
            "espan_in" => {
                if ws.len() < 3 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `espan_in` `{line}`"));
                }
                let off: i64 = ws[1].parse().map_err(|_| format!("cannot read off in `{line}`"))?;
                let rest = ws[2..].join(" ");
                let parts: Vec<&str> = rest.split('|').map(|p| p.trim()).collect();
                if parts.len() != 2 {
                    return Err(format!("refused: expected `espan_in OFF | ST | LN` in `{line}`"));
                }
                let w1: Vec<&str> = parts[0].split(' ').filter(|s| !s.is_empty()).collect();
                let w2: Vec<&str> = parts[1].split(' ').filter(|s| !s.is_empty()).collect();
                places.last_mut().unwrap().spans.push(FrameSpan::StdinSlice {
                    off,
                    st: parse_exec_row_words(&w1)?,
                    ln: parse_exec_row_words(&w2)?,
                });
            }
            "espan_sp" => {
                if ws.len() < 4 || !in_place || places.is_empty() {
                    return Err(format!("refused: bad `espan_sp` `{line}`"));
                }
                let off: i64 = ws[1].parse().map_err(|_| format!("cannot read off in `{line}`"))?;
                let sz: usize = ws[2].parse().map_err(|_| format!("cannot read sz in `{line}`"))?;
                let ex = parse_sexpr(&ws[3..].join(" "))?;
                places.last_mut().unwrap().spans.push(FrameSpan::SpecBytes { off, sz, ex });
            }
            "elive" if ws.len() == 1 => {
                if !start_rows.is_empty() || pending_dead {
                    return Err("refused: `elive` inside open arithmetic derivation".to_string());
                }
                items.push(EItem::Live);
                in_place = false;
            }
            "edead" if ws.len() == 1 => {
                if !start_rows.is_empty() || pending_dead {
                    return Err("refused: `edead` inside open arithmetic derivation".to_string());
                }
                pending_dead = true;
                in_place = false;
            }
            "esplit" => {
                if ws.len() < 3 || !start_rows.is_empty() || pending_dead {
                    return Err(format!("refused: bad `esplit` `{line}`"));
                }
                let pc: u64 = ws[1].parse().map_err(|_| format!("cannot read pc in `{line}`"))?;
                items.push(EItem::Split(pc, parse_exec_row_words(&ws[2..])?));
                in_place = false;
            }
            "efold" => {
                if ws.len() < 7 || !start_rows.is_empty() || pending_dead {
                    return Err(format!("refused: bad `efold` `{line}`"));
                }
                let pc: u64 = ws[1].parse().map_err(|_| format!("cannot read pc in `{line}`"))?;
                let off: i64 = ws[2].parse().map_err(|_| format!("cannot read offset in `{line}`"))?;
                let def_name = ws[3].to_string();
                let branch = parse_bool_word(ws[4])?;
                let peel_bytes_of = parse_bool_word(ws[5])?;
                let tail = ws[6..].join(" ");
                let parts: Vec<&str> = tail.split('|').map(|p| p.trim()).collect();
                let (target_ex, let_witness) = match parts.as_slice() {
                    [ex_s] => (parse_sexpr(ex_s)?, None),
                    [ex_s, row_s] => {
                        let rws: Vec<&str> = row_s.split(' ').filter(|s| !s.is_empty()).collect();
                        (parse_sexpr(ex_s)?, Some(parse_exec_row_words(&rws)?))
                    }
                    _ => return Err(format!("refused: expected `efold PC OFF DEF BRANCH PEEL EXPR [| ROW]` in `{line}`")),
                };
                items.push(EItem::Fold {
                    pc,
                    off,
                    def_name,
                    branch,
                    peel_bytes_of,
                    target_ex,
                    let_witness,
                });
                in_place = false;
            }
            "r" => {
                if !steps.is_empty() {
                    return Err("refused: premise after arithmetic step in `_start`".to_string());
                }
                start_rows.push(parse_exec_row_words(&ws[1..])?);
                in_place = false;
            }
            "s" => {
                if start_rows.is_empty() || ws.len() != 6 {
                    return Err(format!("refused: bad arithmetic step `{line}`"));
                }
                let i: usize = ws[1].parse().map_err(|_| format!("bad step `{line}`"))?;
                let a = parse_int(ws[2])?;
                let j: usize = ws[3].parse().map_err(|_| format!("bad step `{line}`"))?;
                let b = parse_int(ws[4])?;
                let d = parse_int(ws[5])?;
                steps.push(RefuteStep { i, a, j, b, d });
            }
            "q" if ws.len() == 1 => {
                if start_rows.is_empty() {
                    return Err("refused: arithmetic conclusion without premise in `_start`".to_string());
                }
                let sr = std::mem::take(&mut start_rows);
                let st = std::mem::take(&mut steps);
                if pending_dead {
                    items.push(EItem::Dead(sr, st));
                    pending_dead = false;
                } else {
                    items.push(EItem::Refute(sr, st));
                }
            }
            _ => return Err(format!("refused: unknown `_start` proof record `{line}`")),
        }
    }
    if !start_rows.is_empty() || pending_dead {
        return Err("refused: open arithmetic derivation at end of `for _start`".to_string());
    }
    Ok(ExecProof { places, items })
}

fn split_proof_sections(text: &str) -> Result<(String, Vec<String>), String> {
    let mut pure_lines: Vec<String> = Vec::new();
    let mut start_lines: Vec<String> = Vec::new();
    let mut in_start = false;
    let mut saw_start = false;
    let mut saw_any = false;
    for raw in text.lines() {
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let ws: Vec<&str> = line.split(' ').filter(|s| !s.is_empty()).collect();
        if ws.is_empty() {
            continue;
        }
        if ws.len() == 2 && ws[0] == "for" {
            saw_any = true;
            if ws[1] == "_start" {
                if saw_start {
                    return Err("refused: duplicate `for _start` section".to_string());
                }
                saw_start = true;
                in_start = true;
            } else {
                in_start = false;
                pure_lines.push(line.to_string());
            }
        } else {
            if !saw_any {
                return Err(format!("refused: a line of a proof before any `for NAME`: {line}"));
            }
            if in_start {
                start_lines.push(line.to_string());
            } else {
                pure_lines.push(line.to_string());
            }
        }
    }
    if !saw_start {
        return Err("refused: missing proof section `for _start`".to_string());
    }
    Ok((pure_lines.join("\n"), start_lines))
}

pub fn verify_exec_files(
    table_path: &Path,
    expected_ocl_path: &Path,
    embedded_ocl_path: &Path,
    statement_path: &Path,
    proof_path: &Path,
    required: &[String],
) -> Result<usize, String> {
    let expected_bytes = fs::read(expected_ocl_path)
        .map_err(|e| format!("cannot read expected `.ocl`: {e}"))?;
    let embedded_bytes = fs::read(embedded_ocl_path)
        .map_err(|e| format!("cannot read embedded `.ode.ocl`: {e}"))?;
    if expected_bytes != embedded_bytes {
        return Err("embedded `.ode.ocl` bytes do not match Carol's chosen contract".to_string());
    }
    let table = Table::read(table_path)?;
    let table_arm = table.rows.iter().any(|r| r.name == "svc0");
    let stmt = parse_statement(statement_path)?;
    let Some((start_fn, pure_fns_slice)) = stmt.fns.split_last() else {
        return Err("executable statement has no functions".to_string());
    };
    if start_fn.name != "_start" {
        return Err(format!(
            "last function in executable statement must be `_start`, got `{}`",
            start_fn.name
        ));
    }
    if start_fn.instrs.is_empty() {
        return Err("`_start` has no instructions".to_string());
    }
    let want_mach = if table_arm { "arm64" } else { "x86-64" };
    if start_fn.machine != want_mach {
        return Err("`_start` architecture does not match instruction table".to_string());
    }
    for f in pure_fns_slice {
        if f.machine != want_mach {
            return Err(format!("pure callee `{}` architecture does not match instruction table", f.name));
        }
    }
    // Only the runner invocation can supply a nonempty interface. A
    // required name binds one declaration and no code or evidence.
    let mut names = HashSet::new();
    if required.len() > pure_fns_slice.len() || stmt.fns.iter().any(|f| !names.insert(&f.name)) {
        return Err("expected the selected declarations followed by distinct functions".into());
    }
    let (headers, bodies) = pure_fns_slice.split_at(required.len());
    for (f, name) in headers.iter().zip(required) {
        if &f.name != name || name.len() != 56 || !name.starts_with("ode_")
            || !name.bytes().skip(4).all(|b| b.is_ascii_lowercase() || (b'2'..=b'7').contains(&b))
            || !f.instrs.is_empty() || f.piece.is_some() || f.decreases.is_some()
            || f.stacklin.is_some() || f.stackbits.is_some() || f.argregs.is_some()
            || f.retreg.is_some() || f.keeps.is_some() || f.keeps_vec.is_some() {
            return Err(format!("expected a C declaration for {name}"));
        }
        crate::calls::validate_calling_conv(f)?;
    }
    let (exec_defs, exec_spec) = parse_exec_ocl(table_arm, &expected_bytes)?;
    if !closed_defs(&exec_defs, &exec_spec.out_expr) {
        return Err("Carol's `.ocl` definitions are not self-contained".to_string());
    }
    for nm in stmt.defs.keys() {
        if exec_defs.contains_key(nm) {
            return Err(format!("statement `def {nm}` collides with Carol's `.ocl` definition"));
        }
    }
    if exec_spec.stack < 0 || exec_spec.stack % 16 != 0 {
        return Err("exec-verify: executable stack budget must be a non-negative multiple of 16".to_string());
    }
    if !sexpr_no_sym_vars(&[], &exec_spec.out_expr) {
        return Err("exec-verify: executable `ensures` expression may only reference `stdin`".to_string());
    }
    let mut all_defs = exec_defs;
    for (k, v) in &stmt.defs {
        all_defs.insert(k.clone(), v.clone());
    }
    let proof_text = fs::read_to_string(proof_path)
        .map_err(|e| format!("cannot read proof file: {e}"))?;
    let (pure_proof_text, start_lines) = split_proof_sections(&proof_text)?;
    if !bodies.is_empty() {
        let pure_stmt = Statement {
            fns: bodies.to_vec(),
            defs: all_defs.clone(),
            pieces: stmt.pieces.clone(),
        };
        let pure_proofs = parse_proof_str(&pure_proof_text)?;
        verify_statement(&table, &pure_stmt, &pure_proofs)?;
    } else if !pure_proof_text.trim().is_empty() {
        return Err("unexpected pure proof lines when executable has no pure callees".to_string());
    }
    let ep = parse_exec_proof_lines(table_arm, &start_lines)?;
    let start_code = decode_start_code(&table, start_fn)?;
    let callees: HashMap<String, FnDecl> = pure_fns_slice
        .iter()
        .map(|f| (f.name.clone(), f.clone()))
        .collect();
    let places: HashMap<u64, ExecPlace> = ep.places.into_iter().map(|pl| (pl.pc, pl)).collect();
    let mut stream = EStream { items: &ep.items, pos: 0 };
    explore(
        &all_defs,
        &table,
        &exec_spec,
        &callees,
        &start_code,
        &places,
        512,
        None,
        &entry_esym(&exec_spec),
        0,
        &mut stream,
    )?;
    if stream.pos != ep.items.len() {
        return Err(format!(
            "exec-verify: unused proof items ({} of {})",
            stream.pos,
            ep.items.len()
        ));
    }
    Ok(bodies.len() + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_carol_b3stdin_ocl_directly_and_closed() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../examples/b3stdin/carol_b3stdin_arm64.ocl");
        let bytes = fs::read(&path).expect("carol_b3stdin_arm64.ocl");
        let (defs, spec) = parse_exec_ocl(true, &bytes).expect("parse carol ocl");
        assert_eq!(spec.stack, 8192);
        assert_eq!(spec.max_stdin, Some(1024));
        assert!(spec.needs.is_empty());
        assert!(defs.contains_key("b3_one_chunk"));
        assert!(defs.contains_key("hex64_nl"));
        assert!(closed_defs(&defs, &spec.out_expr));
    }

    #[test]
    fn parses_carol_b3stdin_stream_ocl_both_isas_and_closed() {
        for (arm, file) in [
            (false, "../../examples/b3stdin/carol_b3stdin_stream_x86_64.ocl"),
            (true, "../../examples/b3stdin/carol_b3stdin_stream_arm64.ocl"),
        ] {
            let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(file);
            let bytes = fs::read(&path).expect("stream ocl");
            let (defs, spec) = parse_exec_ocl(arm, &bytes).expect("parse stream ocl");
            assert_eq!(spec.stack, 32768);
            assert_eq!(spec.max_stdin, Some(u64::MAX));
            assert!(defs.contains_key("b3_hash"));
            assert!(defs.contains_key("b3_prefix"));
            assert!(defs.contains_key("b3_finish_spec"));
            assert!(closed_defs(&defs, &spec.out_expr));
            assert!(sexpr_no_sym_vars(&[], &spec.out_expr));
        }
    }

    #[test]
    fn step_call_refuses_i64_stack_overflow() {
        let table_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core/x86.tab");
        let table = Table::read(&table_path).expect("read x86.tab");
        let spec = ExecSpec {
            arm64: false,
            stack: 64,
            max_stdin: Some(1024),
            out_expr: parse_sexpr("(name stdin)").unwrap(),
            needs: Vec::new(),
        };
        let mut s = entry_esym(&spec);
        s.sp_off = -16;
        s.regs.insert(RSP_IDX, r_sub(&r_var(0), &r_const_i64(16)));
        let stmt = crate::parser::parse_statement_str("fn huge_stack\nstack 9223372036854775807\n")
            .expect("parse huge_stack");
        let callee = &stmt.fns[0];
        let defs = HashMap::new();
        let mut stream = EStream { items: &[], pos: 0 };
        let err = step_call(&defs, &table, &spec, &s, &None, callee, &mut stream)
            .expect_err("i64::MAX stack must be refused without overflow");
        assert!(err.contains("insufficient executable stack budget"), "got: {err}");
    }

    #[test]
    fn exec_refuses_forbidden_syscall_and_fake_error_exit() {
        let spec = ExecSpec {
            arm64: false,
            stack: 64,
            max_stdin: Some(1024),
            out_expr: parse_sexpr("(name stdin)").unwrap(),
            needs: Vec::new(),
        };
        let mut s = entry_esym(&spec);
        // Forbidden syscall number 257 (openat):
        s.regs.insert(0, r_const_i64(257));
        let mut stream = EStream { items: &[], pos: 0 };
        let err = step_syscall(&spec, &s, &mut stream).expect_err("openat refused");
        assert!(err.contains("forbidden Linux syscall"), "got: {err}");

        // Fake error exit: exit_group(1) while failed == false:
        s.regs.insert(0, r_const_i64(231));
        s.regs.insert(7, r_const_i64(1));
        let mut stream2 = EStream { items: &[], pos: 0 };
        let err2 = step_syscall(&spec, &s, &mut stream2).expect_err("fake error exit refused");
        assert!(err2.contains("proof ended early") || err2.contains("refutation"), "got: {err2}");
    }
}
