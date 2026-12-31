//! Contracts that functions are assumed to keep, as `proof-core/Assumed.lean` reads them.
//!
//! `assume NAME [OURS ...]` says that the function NAME is not here and keeps the contract in the next of the texts that
//! are given. That text has names of its own for its definitions, and the line gives the name that each has here, in their
//! order. The definitions are compared: each has to say here what it says in the text, whatever names it gives to what it
//! binds.

use crate::fn_read::read_function;
use crate::parser::{DefDecl, FnDecl, SExpr};
use crate::table::Table;
use std::collections::HashMap;

/// `assume NAME [OURS ...]`: the function, and the names that the definitions of its contract have here, in their order.
#[derive(Clone, Debug)]
pub struct Assumed {
    pub name: String,
    pub ours: Vec<String>,
}

/// The names that the definitions of a text have here.
struct Names<'a>(HashMap<&'a str, &'a str>);

impl Names<'_> {
    fn here<'b>(&'b self, f: &'b str) -> &'b str {
        self.0.get(f).copied().unwrap_or(f)
    }

    /// An expression, with the names that the definitions it uses have here.
    fn rename(&self, e: &SExpr) -> SExpr {
        let SExpr::List(items) = e else { return e.clone() };
        let mut out: Vec<SExpr> = items.iter().map(|x| self.rename(x)).collect();
        if let [SExpr::Atom(head), SExpr::Atom(f), ..] = &mut out[..] {
            if head == "call" {
                *f = self.here(f).to_string();
            }
        }
        SExpr::List(out)
    }

    /// Do the definitions say the same, `d` there and `e` here?
    fn same(&self, d: &DefDecl, e: &DefDecl) -> bool {
        let mut bound = d.params.iter().zip(&e.params).map(|(x, y)| (x.as_str(), y.as_str())).collect();
        d.params.len() == e.params.len() && self.alike(&mut bound, &d.body, &e.body)
    }

    /// The same expression there and here? `bound`: the names that are bound around it, there and here. The last binds first.
    fn alike<'a>(&self, bound: &mut Vec<(&'a str, &'a str)>, d: &'a SExpr, e: &'a SExpr) -> bool {
        let (SExpr::List(d), SExpr::List(e)) = (d, e) else { return false };
        let head = d.first().and_then(SExpr::as_atom);
        // Which word is a name that is bound, and in which part.
        let binds = match head {
            Some("let") => Some((1, 3)),
            Some("each") => Some((2, 1)),
            _ => None,
        };
        d.len() == e.len()
            && (0..d.len()).all(|k| match (&d[k], &e[k]) {
                (SExpr::Atom(x), SExpr::Atom(y)) => match (head, k) {
                    (Some("name"), 1) => bound.iter().rev().find(|(a, b)| a == x || b == y).is_some_and(|(a, b)| a == x && b == y),
                    (Some("call"), 1) => self.here(x) == y,
                    _ => x == y || binds.is_some_and(|(at, _)| k == at),
                },
                (x, y) => {
                    let name = binds.filter(|(_, part)| k == *part).and_then(|(at, _)| d[at].as_atom().zip(e[at].as_atom()));
                    bound.extend(name);
                    let same = self.alike(bound, x, y);
                    bound.truncate(bound.len() - name.iter().len());
                    same
                }
            })
    }
}

impl Assumed {
    /// The contract in this text, with the names that its definitions have here.
    fn contract(&self, table: &Table, here: &HashMap<String, DefDecl>, text: &[u8]) -> Result<FnDecl, String> {
        let (there, mut c) = read_function(table.rows.iter().any(|r| r.name == "svc0"), text)?;
        if self.ours.len() != there.len() {
            return Err(format!("the contract that `{}` is assumed to keep has {} definitions, not {}", self.name, there.len(), self.ours.len()));
        }
        let names = Names(there.iter().map(|(f, _)| f.as_str()).zip(self.ours.iter().map(String::as_str)).collect());
        if let Some((f, _)) = there.iter().find(|(f, d)| !here.get(names.here(f)).is_some_and(|e| names.same(d, e))) {
            return Err(format!("the definition `{f}` of a contract that is assumed says something else here"));
        }
        if c.scale.as_ref().is_some_and(|s| c.hidden.contains(&s.arg)) {
            return Err("the stack of a function that is assumed to keep a contract".into());
        }
        let said = c.asks.iter_mut().chain(&mut c.returns).chain(&mut c.post_facts).chain(&mut c.trace_exprs);
        let given = c.ensures.iter_mut().flat_map(|(_, lo, hi, e)| [lo, hi, e]);
        for e in said.chain(given) {
            *e = names.rename(e);
        }
        let empty = std::collections::HashSet::new();
        c.defs = if c.asks.iter().all(|e| crate::accord_read::closed_sexpr(&empty, e)) {
            HashMap::new()
        } else {
            here.clone()
        };
        c.name = self.name.clone();
        Ok(c)
    }
}

/// The functions that are assumed to keep a contract, in the order of their `assume` lines and of the texts.
pub fn contracts(table: &Table, here: &HashMap<String, DefDecl>, all: &[Assumed], texts: &[Vec<u8>]) -> Result<HashMap<String, FnDecl>, String> {
    if all.len() != texts.len() {
        return Err("one `assume` line is needed for each contract that is assumed".into());
    }
    let mut known = HashMap::new();
    for (a, text) in all.iter().zip(texts) {
        if known.insert(a.name.clone(), a.contract(table, here, text)?).is_some() {
            return Err(format!("two functions are named `{}`", a.name));
        }
    }
    Ok(known)
}
