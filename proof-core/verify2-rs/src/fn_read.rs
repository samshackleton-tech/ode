//! The contract of a function, read from its own text, as `proof-core/FnRead.lean` does.
//!
//! Nothing that comes with the code has a part in it, and what is not read is refused. Definitions and expressions are
//! read by `accord_read.rs`.

use std::collections::{HashMap, HashSet};

use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

use crate::arith::Int;
use crate::accord_read::{
    atom, closed_sexpr, const_of, count_of, def_types, lower_defs, nodes, number_of, parse_defs, parts, s_bin, s_call, s_name, s_num,
    s_times, slist, tokenize, Ast, Parser, Scope, Tok, Ty,
};
use crate::expr::view_width;
use crate::state::fn_trace_clean;
use crate::parser::{check_post_facts, ArgKind, DefDecl, Extent, FnArg, FnDecl, Mode, ResultRange, SExpr, StackScale};

type Res<T> = Result<T, String>;

fn no<T>(why: impl std::fmt::Display) -> Res<T> {
    Err(format!("contract: {why}"))
}

/// A parameter, or the result: its type, with what the type says beside the kind of value.
#[derive(Clone, Debug)]
struct Param {
    name: String,
    mode: Mode,
    ty: Ty,
    vartime: bool,
    range: Option<(BigUint, BigUint)>, // (the least value, and the first above the greatest)
    preds: Vec<(String, Ast)>,         // (`{x: T | P}`)
}

#[derive(Default)]
struct Clauses {
    requires: Vec<Ast>,
    ensures: Vec<Ast>,
    reveal: Vec<Ast>,
    needs: Vec<String>,
    decreases: Option<Ast>,
    stack: Option<Ast>,
}

fn two_to(w: u32) -> BigUint {
    BigUint::from(1u32) << w
}

fn width(t: &Ty) -> u32 {
    match t {
        Ty::Bool => 1,
        Ty::Int(w) => *w,
        _ => 0,
    }
}

// --- The text ---

fn read_type(p: &mut Parser) -> Res<Param> {
    let t = if p.eat_kw("vartime") {
        Param { vartime: true, ..read_type(p)? }
    } else if p.eat_sym("[") {
        let n = if *p.peek() == Tok::Sym("]".into()) { None } else { Some(p.parse_expr()?) };
        p.expect_sym("]")?;
        let e = read_type(p)?;
        if e.range.is_some() || !e.preds.is_empty() || !matches!(e.ty, Ty::Int(_)) {
            return no("an array of elements that are not read");
        }
        let n = match n {
            None => None,
            Some(n) => Some(count_of(const_of(&n).and_then(|n| n.to_u64()))?),
        };
        if n.is_none() && !matches!(e.ty, Ty::Int(_)) {
            return no("an array of a length given with it has elements that are numbers");
        }
        Param { ty: Ty::arr(e.ty.clone(), n), ..e }
    } else if p.eat_sym("{") {
        let x = p.expect_ident()?;
        p.expect_sym(":")?;
        let mut t = read_type(p)?;
        p.expect_sym("|")?;
        t.preds.push((x, p.parse_expr()?));
        p.expect_sym("}")?;
        t
    } else {
        let ty = Ty::named(&p.expect_ident()?);
        if width(&ty) == 0 {
            return no("a type that is not read");
        }
        let mut range = None;
        if p.eat_kw("in") {
            let (lo, hi, among) = p.parse_range()?;
            let lo = lo.map_or(Some(BigUint::zero()), |e| const_of(&e));
            let hi = hi.map_or(Some(two_to(width(&ty))), |e| const_of(&e).map(|k| k + u32::from(among)));
            let (Some(lo), Some(hi)) = (lo, hi) else {
                return no("a range between what is no number");
            };
            if ty == Ty::Bool || lo >= hi || hi > two_to(width(&ty)) {
                return no("no such range");
            }
            range = Some((lo, hi));
        }
        Param { name: "result".into(), mode: Mode::Read, ty, vartime: false, range, preds: Vec::new() }
    };
    Ok(t)
}

fn read_params(p: &mut Parser) -> Res<Vec<Param>> {
    let mut out = Vec::new();
    while !p.eat_sym(")") {
        let first = p.expect_ident()?;
        let (mode, name) = match (first.as_str(), p.peek()) {
            ("out", Tok::Ident(_)) => (Mode::Out, p.expect_ident()?),
            ("mut", Tok::Ident(_)) => (Mode::Inout, p.expect_ident()?),
            _ => (Mode::Read, first),
        };
        p.expect_sym(":")?;
        let t = read_type(p)?;
        if mode != Mode::Read && !t.ty.is_arr() || matches!(t.ty, Ty::Arr(_, Some(0))) {
            return no(format!("a parameter of a type that is not read: `{name}`"));
        }
        // A caller in C or Rust declares a `u64`, and his compiler then gives the whole register. (Of a
        // narrower type it may leave anything in the upper bits.)
        if !t.ty.is_arr() && t.ty != Ty::Int(64) {
            return no(format!("a number that a caller gives is a `u64`, with a range if it needs one: `{name}`"));
        }
        out.push(Param { name, mode, ..t });
        if !p.eat_sym(",") {
            p.expect_sym(")")?;
            break;
        }
    }
    Ok(out)
}

fn read_exprs(p: &mut Parser, to: &mut Vec<Ast>) -> Res<()> {
    to.push(p.parse_expr()?);
    while p.eat_sym(",") {
        to.push(p.parse_expr()?);
    }
    Ok(())
}

fn read_clauses(p: &mut Parser) -> Res<Clauses> {
    let mut c = Clauses::default();
    p.expect_sym("{")?;
    while !p.eat_sym("}") {
        let kind = p.expect_ident()?;
        match kind.as_str() {
            "requires" => read_exprs(p, &mut c.requires)?,
            "ensures" => read_exprs(p, &mut c.ensures)?,
            "reveal" => read_exprs(p, &mut c.reveal)?,
            "decreases" if c.decreases.is_none() => c.decreases = Some(p.parse_expr()?),
            "stack" if c.stack.is_none() => {
                p.expect_sym("(")?;
                c.stack = Some(p.parse_expr()?);
                p.expect_sym(")")?;
            }
            "needs" => {
                p.expect_sym("(")?;
                while !p.eat_sym(")") {
                    c.needs.push(p.expect_ident()?);
                    if !p.eat_sym(",") {
                        p.expect_sym(")")?;
                        break;
                    }
                }
            }
            _ => return no(format!("a clause `{kind}` that is not read here")),
        }
    }
    Ok(c)
}

// --- Numbers ---

/// `e` with these names replaced by what stands for them (which binds nothing, and names only themselves).
fn subst(m: &HashMap<String, SExpr>, e: &SExpr) -> SExpr {
    let Some(items) = e.as_list() else { return e.clone() };
    let tag = items.first().and_then(SExpr::as_atom).unwrap_or("");
    let without = |x: &SExpr| {
        let mut inner = m.clone();
        inner.remove(x.as_atom().unwrap_or(""));
        inner
    };
    match (tag, items) {
        ("name", [_, x]) => m.get(x.as_atom().unwrap_or("")).cloned().unwrap_or_else(|| e.clone()),
        ("let", [h, x, a, rest]) => slist(vec![h.clone(), x.clone(), subst(m, a), subst(&without(x), rest)]),
        ("each", [h, body, x, lo, hi]) => slist(vec![h.clone(), subst(&without(x), body), x.clone(), subst(m, lo), subst(m, hi)]),
        _ => slist(items.iter().map(|x| subst(m, x)).collect()),
    }
}

/// `(bin OP A B)` as its parts.
fn bin(e: &SExpr) -> Option<(&str, &SExpr, &SExpr)> {
    match parts(e, "bin")? {
        [op, a, b] => Some((op.as_atom()?, a, b)),
        _ => None,
    }
}

fn name_of(e: &SExpr) -> Option<&str> {
    parts(e, "name")?.first()?.as_atom()
}

/// The stack a function may use: so many bytes, or so many more for each of `(x - S) / D`, or for each bit of it.
fn stack_of(number: &dyn Fn(&Ast) -> Res<SExpr>, nums: &[String], e: &Ast) -> Res<(i64, Option<StackScale>)> {
    if let Some(k) = const_of(e) {
        return k.to_i64().map(|n| (n, None)).ok_or("contract: such a `stack`".into());
    }
    let small = |e: &SExpr| number_of(e).and_then(|k| k.to_i64());
    let Ast::Bin(op, base_ast, more_ast) = e else {
        return no("a `stack` that is not read");
    };
    if op != "+" {
        return no("a `stack` that is not read");
    }
    let Ast::Bin(op2, step_ast, u_ast) = &**more_ast else {
        return no("a `stack` that is not read");
    };
    if op2 != "*" {
        return no("a `stack` that is not read");
    }
    let base_e = number(base_ast)?;
    let step_e = number(step_ast)?;
    let (linear, u_inner) = match &**u_ast {
        Ast::Call(f, args) if f == "bits" && args.len() == 1 => (false, &args[0]),
        other => (true, other),
    };
    let u_e = number(u_inner)?;
    let mut u = &u_e;
    let (mut div, mut sub) = (1, 0);
    if let Some(("/", x, d)) = bin(u) {
        let Some(dv) = small(d).filter(|d| *d > 0) else { return no("a `stack` that is not read") };
        u = x;
        div = dv;
    }
    if let Some(("-", x, k)) = bin(u) {
        let Some(sv) = small(k) else { return no("a `stack` that is not read") };
        u = x;
        sub = sv;
    }
    let Some(arg) = name_of(u).filter(|x| nums.iter().any(|n| n == x)).map(str::to_string) else {
        return no("a `stack` that is not read");
    };
    let (Some(base), Some(step)) = (small(&base_e), small(&step_e)) else {
        return no("a `stack` that is not read");
    };
    Ok((base, Some(StackScale { linear, step, arg, sub, div })))
}

// --- Promises ---

fn conj(e: &Ast, to: &mut Vec<Ast>) {
    match e {
        Ast::Bool(true) => {}
        Ast::Bin(op, a, b) if op == "&&" => [a, b].iter().for_each(|x| conj(x, to)),
        _ => to.push(e.clone()),
    }
}

fn all_conj(es: &[Ast]) -> Vec<Ast> {
    let mut out = Vec::new();
    es.iter().for_each(|e| conj(e, &mut out));
    out
}

/// `a == E` or `a[LO..HI] == E` of an array that is written: which one, the part if one is named, and `E`.
struct Promise {
    of: usize,
    part: Option<(Ast, Ast)>,
    value: Ast,
}

fn promise(ps: &[Param], e: &Ast) -> Option<Promise> {
    let Ast::Bin(op, lhs, value) = e else { return None };
    let (a, part) = match &**lhs {
        Ast::Slice(a, lo, hi) => (&**a, Some(((**lo).clone(), (**hi).clone()))),
        a => (a, None),
    };
    let Ast::Var(a) = a else { return None };
    let of = ps.iter().position(|p| op == "==" && p.name == *a && p.mode != Mode::Read)?;
    Some(Promise { of, part, value: (**value).clone() })
}

/// How many bytes each element of an array has.
fn each(p: &Param) -> usize {
    width(p.ty.elem()) as usize / 8
}

/// The number of bytes of an array.
fn all_of(p: &Param) -> SExpr {
    match p.ty {
        Ty::Arr(_, None) => s_times(each(p), s_name(&len_of(p))),
        _ => s_num(byte_size(&p.ty)),
    }
}

/// What is promised of an array makes up all of it, in its order.
fn whole(p: &Param, ensures: &[(String, SExpr, SExpr, SExpr)]) -> bool {
    let mut at = &s_num(0);
    for (_, lo, hi, _) in ensures.iter().filter(|e| e.0 == p.name) {
        if lo != at {
            return false;
        }
        at = hi;
    }
    *at == all_of(p)
}

/// What a clause says of numbers alone, or (`not`) that it is not so: comparisons, with `&&` and `||` between them.
fn fact_of(number: &dyn Fn(&Ast) -> Res<SExpr>, bools: &[String], not: bool, e: &Ast) -> Res<SExpr> {
    let sure = s_bin("==", s_num(0), s_num(0));
    let both = |x: SExpr, y: SExpr| if x == sure { y } else if y == sure { x } else { s_bin("&&", x, y) };
    let go = |not: bool, e: &Ast| fact_of(number, bools, not, e);
    let compare = |op: &str, a: &Ast, b: &Ast| Ok::<_, String>(s_bin(op, number(a)?, number(b)?));
    match e {
        Ast::Bool(b) => Ok(if *b != not { sure } else { s_bin("<", s_num(0), s_num(0)) }),
        Ast::Un(op, a) if op == "!" => go(!not, a),
        Ast::Var(x) if bools.contains(x) => Ok(s_bin("==", s_name(x), s_num(u64::from(!not)))),
        Ast::If(c, a, b) => Ok(s_bin("||", both(go(false, c)?, go(not, a)?), both(go(true, c)?, go(not, b)?))),
        Ast::Bin(op, a, b) => match (op.as_str(), not) {
            ("&&", false) | ("||", true) => Ok(both(go(not, a)?, go(not, b)?)),
            ("&&", true) | ("||", false) => Ok(s_bin("||", go(not, a)?, go(not, b)?)),
            ("==", false) | ("!=", true) => compare("==", a, b),
            ("==", true) | ("!=", false) => Ok(s_bin("||", compare("<", a, b)?, compare(">", a, b)?)),
            ("<", false) | (">=", true) => compare("<", a, b),
            ("<=", false) | (">", true) => compare("<=", a, b),
            (">", false) | ("<=", true) => compare(">", a, b),
            (">=", false) | ("<", true) => compare(">=", a, b),
            _ => no("an assertion that is no comparison"),
        },
        _ => no("an assertion that is no comparison"),
    }
}

fn byte_size(t: &Ty) -> u64 {
    match t {
        Ty::Arr(e, Some(n)) => width(e) as u64 / 8 * n,
        _ => 0,
    }
}

/// `a.u64(8)`, `a[3]`: the array, the number there, of how many bytes that is a multiple, and how many bytes are read.
fn place_in<'a>(arrays: &[&'a Param], e: &'a Ast) -> Option<(&'a Param, &'a Ast, u64, u64)> {
    let (a, i, view) = match e {
        Ast::Call(f, args) => match (view_width(f), args.as_slice()) {
            (Some(n), [a, i]) => (a, i, Some(n)),
            _ => return None,
        },
        Ast::Index(a, i) => (&**a, &**i, None),
        _ => return None,
    };
    let Ast::Var(a) = a else { return None };
    let p = arrays.iter().find(|p| p.name == *a)?;
    let elem = each(p) as u64;
    if view.is_some() && elem != 1 {
        return None;
    }
    let (unit, size) = view.map_or((elem, elem), |n| (1, n as u64));
    Some((p, i, unit, size))
}

/// The argument that says how long an array is whose length is given with it.
fn len_of(p: &Param) -> String {
    format!("{}_len", p.name)
}

type Places = Vec<(String, String, usize, usize)>;

/// A promise with a name for each element, at a number, of an array that is written: `d[3]` is the number that is left there. What `old(...)` has in it is of
/// the entry, and stays; and where a name is bound, it is that array no more. (`FnRead.named`)
fn named(arrays: &[&Param], e: &Ast, places: &mut Places) -> Res<Ast> {
    if let Some((p, i, unit, size)) = place_in(arrays, e) {
        if let Some(i) = const_of(i) {
            let Some(at) = (i * unit).to_u64().filter(|at| at + size <= byte_size(&p.ty)) else { return no(format!("no such place in `{}`", p.name)) };
            let x = format!("{}.{at}.{size}", p.name);
            if !places.iter().any(|q| q.0 == x) {
                places.push((x.clone(), p.name.clone(), at as usize, size as usize));
            }
            return Ok(Ast::Var(x));
        }
    }
    let but = |x: &String| -> Vec<&Param> { arrays.iter().copied().filter(|p| p.name != *x).collect() };
    let mut go = |e: &Ast| Ok::<_, String>(Box::new(named(arrays, e, places)?));
    Ok(match e {
        Ast::Num(_) | Ast::Bool(_) | Ast::Var(_) | Ast::Const(..) => e.clone(),
        Ast::Call(f, _) if f == "old" => e.clone(),
        Ast::Un(op, a) => Ast::Un(op.clone(), go(a)?),
        Ast::Bin(op, a, b) => Ast::Bin(op.clone(), go(a)?, go(b)?),
        Ast::Field(a, f) => Ast::Field(go(a)?, f.clone()),
        Ast::Index(a, b) => Ast::Index(go(a)?, go(b)?),
        Ast::Slice(a, b, c) => Ast::Slice(go(a)?, go(b)?, go(c)?),
        Ast::If(a, b, c) => Ast::If(go(a)?, go(b)?, go(c)?),
        Ast::Call(f, es) => Ast::Call(f.clone(), es.iter().map(|e| Ok(*go(e)?)).collect::<Res<_>>()?),
        Ast::List(es) => Ast::List(es.iter().map(|e| Ok(*go(e)?)).collect::<Res<_>>()?),
        Ast::With(a, puts) => Ast::With(go(a)?, puts.iter().map(|(k, v)| Ok((*go(k)?, *go(v)?))).collect::<Res<_>>()?),
        Ast::Each(a, x, b, c) => {
            let a = Box::new(named(&but(x), a, places)?);
            Ast::Each(a, x.clone(), Box::new(named(arrays, b, places)?), Box::new(named(arrays, c, places)?))
        }
        Ast::Let(x, t, a, b) => {
            let a = Box::new(named(arrays, a, places)?);
            Ast::Let(x.clone(), t.clone(), a, Box::new(named(&but(x), b, places)?))
        }
    })
}

/// In a promise, `old(a)` is what `a` held; what it holds then is said of its elements, one by one (`named`). In `requires` (`!promised`), `old` does not stand. And nothing is said of what an `out` array held.
fn entry_only(ps: &[Param], promised: bool, e: &Ast) -> Res<()> {
    let all = nodes(e);
    let uses = |a: &str, es: &[&Ast]| es.iter().filter(|n| matches!(n, Ast::Var(x) if x == a)).count();
    let mut old = Vec::new();
    let mut has_old = false;
    for n in &all {
        if let Ast::Call(f, args) = n {
            if f == "old" {
                has_old = true;
                if args.len() == 1 {
                    old.extend(nodes(&args[0]));
                }
            }
        }
    }
    if !promised && has_old {
        return no("in `requires`, `old(...)` does not stand");
    }
    for p in ps {
        let n = uses(&p.name, &all);
        if p.mode == Mode::Out && n > 0 || p.mode == Mode::Inout && promised && n != uses(&p.name, &old) {
            return no(format!("in a promise, `{0}`, which is written, is named by its elements at numbers (`{0}[3]`), and what it held is `old({0})`; of an `out` array that is not known", p.name));
        }
    }
    Ok(())
}

// --- The contract ---

/// An expression and all that is in it, from left to right.
fn within<'a>(e: &'a SExpr, found: &mut Vec<&'a SExpr>) {
    found.push(e);
    e.as_list().into_iter().flatten().for_each(|x| within(x, found));
}

/// The definitions, in their order, and the contract that the bytes of a function's canonical contract say.
pub fn read_function(arm64: bool, bytes: &[u8]) -> Res<(Vec<(String, DefDecl)>, FnDecl)> {
    let text = std::str::from_utf8(bytes).map_err(|_| "contract: the bytes are not UTF-8")?;
    let mut p = Parser { toks: tokenize(text)?, pos: 0 };
    let raw = parse_defs(&mut p)?;
    p.expect_kw("contract")?;
    p.expect_sym("(")?;
    let ps = read_params(&mut p)?;
    let ret = if p.eat_sym("->") { Some(read_type(&mut p)?) } else { None };
    let c = read_clauses(&mut p)?;
    if *p.peek() != Tok::Eof {
        return no("text after the contract");
    }
    let mut seen = HashSet::new();
    if let Some(p) = ps.iter().find(|p| !seen.insert(&p.name)) {
        return no(format!("two parameters are named `{}`", p.name));
    }
    if ps.iter().any(|p| p.name == "result") {
        return no("a parameter may not be named `result`");
    }

    let says = all_conj(&c.ensures);
    let ds = def_types(&raw);
    let mut scope = Scope::new();
    for p in &ps {
        if matches!(p.ty, Ty::Arr(_, None)) {
            scope.insert(format!("{}.len", p.name), Ty::Nat);
        }
        scope.insert(p.name.clone(), p.ty.clone());
    }
    let number = |sc: &Scope, promised: bool, e: &Ast| -> Res<SExpr> {
        entry_only(&ps, promised, e)?;
        ds.lower(sc, None, e)
    };

    let mut f = FnDecl { machine: if arm64 { "arm64" } else { "x86-64" }.into(), needs: c.needs, ..Default::default() };
    for p in &ps {
        let mut arg = |name: String, kind: ArgKind| f.args.push(FnArg { name, kind });
        match p.ty {
            Ty::Arr(_, None) => {
                arg(p.name.clone(), ArgKind::Array(p.mode, Extent::Given(len_of(p), each(p))));
                arg(len_of(p), ArgKind::Number);
            }
            Ty::Arr(..) => arg(p.name.clone(), ArgKind::Array(p.mode, Extent::Const(byte_size(&p.ty) as usize))),
            _ => arg(p.name.clone(), ArgKind::Number),
        }
    }
    let max_args = if arm64 { 8 } else { 6 };
    if f.args.len() > max_args {
        return no("too many parameters for this calling convention");
    }
    let nums: Vec<String> = f.args.iter().filter(|a| a.kind == ArgKind::Number).map(|a| a.name.clone()).collect();
    let mut seen = HashSet::new();
    if let Some(a) = f.args.iter().find(|a| !seen.insert(&a.name)) {
        return no(format!("a parameter has the name of a length: `{}`", a.name));
    }

    // What the types say, and what the caller sees to.
    for p in &ps {
        if p.ty.is_arr() {
            continue;
        }
        let x = s_name(&p.name);
        let n = |k: &BigUint| slist(vec![atom("num"), atom(&k.to_string())]);
        if let Some((lo, hi)) = &p.range {
            if !lo.is_zero() {
                f.asks.push(s_bin(">=", x.clone(), n(lo)));
            }
            if *hi < two_to(64) {
                f.asks.push(s_bin("<", x.clone(), n(hi)));
            }
        }
        for (v, e) in &p.preds {
            let own = Scope::from([(v.clone(), p.ty.clone())]);
            for e in all_conj(std::slice::from_ref(e)) {
                let fact = fact_of(&|e| ds.lower(&own, None, e), &[], false, &e)?;
                f.asks.push(subst(&HashMap::from([(v.clone(), x.clone())]), &fact));
            }
        }
    }
    let arrays: Vec<&Param> = ps.iter().filter(|p| p.ty.is_arr()).collect();
    let all_but = |mode: Mode| -> Vec<&Param> { arrays.iter().copied().filter(|p| p.mode != mode).collect() };
    let boundary = |e: &Ast| -> Res<Int> {
        match const_of(e).and_then(|k| k.to_u64()) {
            Some(k) if k.is_power_of_two() => Ok(Int::from(k)),
            _ => no("a boundary that is no power of two"),
        }
    };
    for e in all_conj(&c.requires) {
        match &e {
            Ast::Call(g, args) if g == "aligned" => {
                let [Ast::Var(x), n] = args.as_slice() else { return no("such an `aligned`") };
                if !f.args.iter().any(|a| a.name == *x) {
                    return no(format!("`aligned` of what is no parameter: `{x}`"));
                }
                f.aligns.push((x.clone(), boundary(n)?));
            }
            Ast::Call(g, args) if g == "disjoint" => {
                let Some((n, names)) = args.split_last() else { return no("such a `disjoint`") };
                let n = boundary(n)?;
                let names: Vec<&String> = names.iter().filter_map(|x| match x {
                    Ast::Var(x) if arrays.iter().any(|p| p.name == *x) => Some(x),
                    _ => None,
                }).collect();
                if names.len() + 1 != args.len() || names.iter().collect::<HashSet<_>>().len() != names.len() {
                    return no("`disjoint` of what are not different arrays");
                }
                for (i, a) in names.iter().enumerate() {
                    for b in &names[i + 1..] {
                        let d = (a.to_string(), b.to_string(), n.clone());
                        if !f.disjoint.contains(&d) {
                            f.disjoint.push(d);
                        }
                    }
                }
            }
            Ast::Call(g, args) if g == "same_or_disjoint" || g == "may_overlap" => {
                let [Ast::Var(a), Ast::Var(b)] = args.as_slice() else { return no(format!("`{g}` of what are not two arrays")) };
                let mode = |x: &String| arrays.iter().find(|p| p.name == *x).map(|p| p.mode);
                let (written, read) = match (mode(a), mode(b)) {
                    (Some(Mode::Inout), Some(Mode::Read)) => (a, b),
                    (Some(Mode::Read), Some(Mode::Inout)) => (b, a),
                    _ => return no("arrays that may have bytes in common are a `mut` one and one that is only read"),
                };
                f.shared.push((written.clone(), read.clone(), g == "may_overlap"));
            }
            _ => {
                f.asks.push(fact_of(&|e| number(&scope, false, e), &[], false, &e)?);
            }
        }
    }
    // An array that is written has no byte in common with any other one, if the contract does not say of the two that they may have.
    let mut apart = Vec::new();
    for (i, a) in arrays.iter().enumerate() {
        for b in &arrays[i + 1..] {
            let may = f.shared.iter().any(|(x, y, _)| *x == a.name && *y == b.name || *x == b.name && *y == a.name);
            if !may && (a.mode != Mode::Read || b.mode != Mode::Read) {
                apart.push((a.name.clone(), b.name.clone(), Int::from(1u64)));
            }
        }
    }
    f.disjoint.retain(|d| !apart.contains(d));
    f.disjoint.splice(0..0, apart);
    for p in &ps {
        if matches!(&p.ty, Ty::Arr(e, _) if **e == Ty::Int(32)) {
            f.aligns.push((p.name.clone(), Int::from(4u64)));
        }
    }
    let mut seen = HashSet::new();
    f.aligns.retain(|a| seen.insert((a.0.clone(), a.1.to_string())));
    if let Some(e) = &c.decreases {
        let x = number(&scope, false, e)?;
        f.decreases = Some(name_of(&x).filter(|x| nums.iter().any(|n| n == x)).ok_or("contract: `decreases` of what is no number given")?.to_string());
    }
    let Some(st) = &c.stack else { return no("no `stack(...)`") };
    (f.stack, f.scale) = stack_of(&|e| number(&scope, false, e), &nums, st)?;

    // What the trace may depend on: `vartime` values, lengths, and what `reveal` names.
    let mut shown: HashSet<String> = ps.iter().filter(|p| p.vartime && p.mode != Mode::Out).map(|p| p.name.clone()).collect();
    shown.extend(nums.iter().filter(|x| !ps.iter().any(|p| p.name == **x)).cloned());
    for e in &c.reveal {
        let x = number(&scope, false, e)?;
        match name_of(&x) {
            Some(x) => { shown.insert(x.to_string()); }
            None => f.trace_exprs.push(x),
        }
    }
    let givens = arrays.iter().filter(|p| p.mode != Mode::Out).map(|p| &p.name).chain(&nums);
    f.hidden = givens.filter(|x| !shown.contains(*x)).cloned().collect();

    // What the function gives.
    let mut with_result = scope.clone();
    let bools: Vec<String> = ret.iter().filter(|r| r.ty == Ty::Bool).map(|r| r.name.clone()).collect();
    if let Some(r) = &ret {
        if r.ty.is_arr() || !r.preds.is_empty() || ps.iter().any(|p| p.name == "result") {
            return no("a result of a type that is not read");
        }
        let (lo, hi) = r.range.clone().unwrap_or((BigUint::zero(), two_to(width(&r.ty))));
        f.ret_range = ResultRange { lo: lo.to_u64().unwrap_or(0), hi: hi.to_u64() };
        with_result.insert("result".into(), r.ty.clone());
    }
    let mut value = None;
    for e in &says {
        if let Some(q) = promise(&ps, e) {
            let p = &ps[q.of];
            entry_only(&ps, true, &q.value)?;
            let Ty::Arr(t, n) = &p.ty else { return no("a promise about what is no array") };
            // from which byte to before which, and how many elements that is, where it is a number
            let (lo, hi, count) = match (*n, &q.part) {
                (n, None) => (s_num(0), all_of(p), n),
                (None, Some((lo, hi))) => (s_times(each(p), number(&scope, true, lo)?), s_times(each(p), number(&scope, true, hi)?), None),
                (Some(n), Some((lo, hi))) => match [lo, hi].map(|e| const_of(e).and_then(|k| k.to_u64())) {
                    [Some(l), Some(h)] if l < h && h <= n => (s_num(byte_size(&p.ty) / n * l), s_num(byte_size(&p.ty) / n * h), Some(h - l)),
                    _ => return no(format!("no such part of `{}`", p.name)),
                },
            };
            let x = ds.lower(&scope, Some(&Ty::arr((**t).clone(), count)), &q.value)?;
            f.ensures.push((p.name.clone(), lo, hi, x));
            continue;
        }
        let e = &named(&all_but(Mode::Read), e, &mut f.places)?;
        let speaks = |v: &Ast| nodes(v).iter().any(|n| matches!(n, Ast::Var(x) if f.places.iter().any(|p| p.0 == *x)));
        match e {
            Ast::Bin(op, x, v) if op == "==" && ret.is_some() && f.returns.is_none() && matches!(&**x, Ast::Var(x) if x == "result") && !speaks(v) => {
                f.returns = Some(number(&scope, true, v)?);
                value = Some(ds.lower(&scope, None, v)?);
            }
            _ => {
                let mut names = with_result.clone();
                names.extend(f.places.iter().map(|(x, _, _, n)| (x.clone(), Ty::Int(8 * *n as u32))));
                f.post_facts.push(fact_of(&|e| number(&names, true, e), &bools, false, e)?);
            }
        }
    }
    if let Some(p) = ps.iter().find(|p| p.mode != Mode::Read && !whole(p, &f.ensures)) {
        return no(format!("`{}` is not promised once and whole", p.name));
    }
    if let (Some(r), None) = (&ret, &f.returns) {
        if !says.iter().any(|e| nodes(e).iter().any(|n| matches!(n, Ast::Var(x) if x == "result"))) {
            return no("nothing is said of the result");
        }
        f.result = Some("result".into());
        f.result_dep = if r.vartime { None } else { Some(Vec::new()) };
    }
    if f.returns.is_none() && says.is_empty() {
        return no("nothing is promised");
    }
    if ret.as_ref().is_some_and(|r| r.vartime) && f.returns.as_ref().is_some_and(|e| !fn_trace_clean(&f, e)) {
        return no("a `vartime` result that depends on what is kept out of the trace");
    }
    if check_post_facts(&f).is_err() {
        return no("a promise that gives no whole value (`x == ...`) can speak of `result`, of numbers and of lengths, and of nothing in an array");
    }

    let mut defs = lower_defs(&ds, &raw)?;
    let mut order: Vec<&str> = raw.iter().map(|d| d.name.as_str()).collect();
    // A result with a test in it has the name `result`. (`FnRead.nameResult`)
    let mut all = Vec::new();
    value.iter().for_each(|x| within(x, &mut all));
    if all.iter().any(|e| parts(e, "ifx").is_some()) {
        let mut given: Vec<String> = Vec::new();
        for a in all.into_iter().filter_map(name_of) {
            if f.args.iter().any(|b| b.name == a) && !given.iter().any(|b| b == a) {
                given.push(a.to_string());
            }
        }
        if !(ret.as_ref().is_some_and(|r| r.vartime) && given.iter().any(|a| f.hidden.contains(a))) {
            f.returns = Some(s_call("result", given.iter().map(|a| s_name(a)).collect()));
            defs.insert("result".into(), DefDecl { params: given, body: value.expect("it has a test") });
            order.push("result");
        }
    }
    let names: HashSet<String> = defs.keys().cloned().collect();
    let values = f.ensures.iter().flat_map(|e| [&e.1, &e.2, &e.3]);
    let used = f.asks.iter().chain(values).chain(&f.returns).chain(&f.trace_exprs).chain(&f.post_facts).chain(defs.values().map(|d| &d.body));
    if !used.into_iter().all(|e| closed_sexpr(&names, e)) {
        return no("it uses a definition that is not in it");
    }
    let empty = HashSet::new();
    if !f.asks.iter().all(|e| closed_sexpr(&empty, e)) {
        f.defs = defs.clone();
    }
    if !f.asks_ok(&defs) {
        return no("it uses a definition that is not in it");
    }
    Ok((order.into_iter().filter_map(|d| defs.remove_entry(d)).collect(), f))
}

/// The contract in the lines that say the same in a statement.
pub fn lines_of(f: &FnDecl) -> Vec<String> {
    let mut out = Vec::new();
    for a in &f.args {
        let kind = match &a.kind {
            ArgKind::Number => "number".to_string(),
            ArgKind::Array(mode, bytes) => {
                let does = match mode { Mode::Read => "bytes", Mode::Out => "out", Mode::Inout => "inout" };
                let size = match bytes { Extent::Const(n) => n.to_string(), Extent::Given(len, 1) => len.clone(), Extent::Given(len, each) => format!("{len} {each}") };
                format!("{does} {size}")
            }
        };
        out.push(format!("arg {} {kind}", a.name));
    }
    out.extend(f.needs.iter().map(|w| format!("needs {w}")));
    out.extend(f.asks.iter().map(|e| format!("ask {e}")));
    out.extend(f.decreases.iter().map(|x| format!("fndecreases {x}")));
    out.extend(f.aligns.iter().map(|(x, n)| format!("align {x} {n}")));
    out.extend(f.disjoint.iter().map(|(x, y, n)| format!("disjoint {x} {y} {n}")));
    out.extend(f.shared.iter().map(|(x, y, any)| format!("{} {x} {y}", if *any { "may_overlap" } else { "same_or_disjoint" })));
    out.extend(f.args.iter().filter(|a| a.kind != ArgKind::Number && f.hidden.contains(&a.name)).map(|a| format!("hidden {}", a.name)));
    out.extend(f.args.iter().filter(|a| a.kind == ArgKind::Number && f.hidden.contains(&a.name)).map(|a| format!("hidden {}", a.name)));
    out.extend(f.trace_exprs.iter().map(|e| format!("traceexpr {e}")));
    out.extend(f.result_dep.iter().map(|xs| format!("resultdep{}", xs.iter().map(|x| format!(" {x}")).collect::<String>())));
    out.extend(f.result.iter().map(|x| format!("result {x}")));
    out.extend(f.returns.iter().map(|e| format!("returns {e}")));
    out.extend(f.ret_range.hi.iter().map(|n| format!("retbelow {n}")));
    if f.ret_range.lo != 0 {
        out.push(format!("retfrom {}", f.ret_range.lo));
    }
    out.extend(f.places.iter().map(|(x, run, a, b)| format!("left {x} {run} {a} {b}")));
    out.extend(f.post_facts.iter().map(|e| format!("postfact {e}")));
    out.extend(f.ensures.iter().map(|(x, lo, hi, v)| format!("ensures {x} {lo} {hi} {v}")));
    out.push(format!("stack {}", f.stack));
    out.extend(f.scale.iter().map(|s| format!("{} {} {} {} {}", if s.linear { "stacklin" } else { "stackbits" }, s.step, s.arg, s.sub, s.div)));
    out
}
