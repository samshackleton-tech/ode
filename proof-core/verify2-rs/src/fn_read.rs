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
    slist, tokenize, Ast, Parser, Scope, Tok, Ty,
};
use crate::expr::view_width;
use crate::state::fn_trace_clean;
use crate::parser::{check_post_facts, ArgKind, DefDecl, FnArg, FnDecl, ResultRange, SExpr, StackScale};

type Res<T> = Result<T, String>;

fn no<T>(why: impl std::fmt::Display) -> Res<T> {
    Err(format!("contract: {why}"))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Read,
    Out,
    Mut,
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
        if n.is_none() && e.ty != Ty::Int(8) {
            return no("an array of a length given with it has elements of one byte");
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
            ("mut", Tok::Ident(_)) => (Mode::Mut, p.expect_ident()?),
            _ => (Mode::Read, first),
        };
        p.expect_sym(":")?;
        let t = read_type(p)?;
        if mode != Mode::Read && !matches!(t.ty, Ty::Arr(_, Some(_))) || matches!(t.ty, Ty::Arr(_, Some(0))) {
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
        ("slice", [h, a, lo, hi]) => {
            let (a, lo, hi) = (subst(m, a), subst(m, lo), subst(m, hi));
            // (a part of the words that an argument's bytes are: the words of that part of the bytes)
            if let (Some([f, bytes]), Some(_)) = (parts(&a, "call"), parts(&items[1], "name")) {
                if f.as_atom() == Some("words") {
                    let at = |k: SExpr| s_bin("*", s_num(4), k);
                    return s_call("words", vec![slist(vec![h.clone(), bytes.clone(), at(lo), at(hi)])]);
                }
            }
            slist(vec![h.clone(), a, lo, hi])
        }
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

fn int(k: &BigUint) -> Int {
    crate::arith::parse_int(&k.to_string()).expect("a decimal number")
}

type Linear = (Int, HashMap<String, Int>);

/// A number plus multiples of arguments.
fn linear(nums: &[String], e: &SExpr) -> Option<Linear> {
    if let Some(k) = number_of(e) {
        return Some((int(&k), HashMap::new()));
    }
    if let Some(x) = name_of(e) {
        return nums.iter().any(|n| n == x).then(|| (Int::zero(), HashMap::from([(x.to_string(), Int::from(1u64))])));
    }
    let (op, a, b) = bin(e)?;
    let ((j, mut xs), (k, ys)) = (linear(nums, a)?, linear(nums, b)?);
    let sign = Int::from(if op == "-" { -1i64 } else { 1 });
    match op {
        "+" | "-" => {
            for (x, c) in ys {
                let sum = xs.remove(&x).unwrap_or_else(Int::zero) + &sign * &c;
                xs.insert(x, sum);
            }
            Some((j + sign * k, xs))
        }
        "*" if xs.is_empty() => Some((&j * &k, ys.into_iter().map(|(x, c)| (x, &j * &c)).collect())),
        "*" if ys.is_empty() => Some((&j * &k, xs.into_iter().map(|(x, c)| (x, &k * &c)).collect())),
        _ => None,
    }
}

/// What the caller sees to, of numbers: a bound of one argument, or that a sum is no less than zero.
fn require(f: &mut FnDecl, nums: &[String], e: &SExpr) -> Res<()> {
    let Some((op, a, b)) = bin(e) else { return no("a condition that is no comparison of numbers") };
    let top = two_to(64);
    let one = BigUint::from(1u32);
    if let Some(k) = number_of(a) {
        if let Some(x) = name_of(b).filter(|x| nums.iter().any(|n| n == x)) {
            match op {
                "<=" if k < top => return Ok(f.atleast.push((x.to_string(), int(&k)))),
                "<" if &k + &one < top => return Ok(f.atleast.push((x.to_string(), int(&(k + one))))),
                _ => {}
            }
        }
    }
    if let Some(k) = number_of(b) {
        if let Some(x) = name_of(a).filter(|x| nums.iter().any(|n| n == x)) {
            match op {
                ">=" if k < top => return Ok(f.atleast.push((x.to_string(), int(&k)))),
                "<" if k < top => return Ok(f.below.push((x.to_string(), int(&k)))),
                "<=" if &k + &one < top => return Ok(f.below.push((x.to_string(), int(&(k + one))))),
                _ => {}
            }
        } else if let (true, Some(("+", mx, j))) = (op == "<=", bin(a)) {
            // M * x + J <= K
            if let (Some(("*", m, x)), Some(j)) = (bin(mx), number_of(j)) {
                if let (Some(m), Some(x)) = (number_of(m), name_of(x).filter(|x| nums.iter().any(|n| n == x))) {
                    if !m.is_zero() && j <= k && (&k - &j) / &m + &one < top {
                        return Ok(f.below.push((x.to_string(), int(&((k - j) / m + one)))));
                    }
                }
            }
        }
    }
    let (Some(a), Some(b)) = (linear(nums, a), linear(nums, b)) else {
        return no("a condition that is not linear in the numbers given");
    };
    let mut no_less = |more: &Linear, less: &Linear, by: i64| {
        let zero = Int::zero();
        let of = |r: &Linear, x: &String| r.1.get(x).unwrap_or(&zero).clone();
        let terms = nums.iter().map(|x| (x.clone(), of(more, x) - of(less, x))).filter(|(_, c)| !c.is_zero()).collect();
        f.linpre.push((&more.0 - &less.0 - Int::from(by), terms));
    };
    match op {
        "<=" => no_less(&b, &a, 0),
        "<" => no_less(&b, &a, 1),
        ">=" => no_less(&a, &b, 0),
        ">" => no_less(&a, &b, 1),
        "==" => {
            no_less(&b, &a, 0);
            no_less(&a, &b, 0);
        }
        _ => return no(format!("a condition with `{op}`")),
    }
    Ok(())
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

/// `a == E` or `a[LO..HI] == E` of an array that is written: which one, the part if it is not all of it, and `E`.
struct Promise {
    of: usize,
    part: Option<(u64, u64)>,
    value: Ast,
}

fn promise(ps: &[Param], e: &Ast) -> Res<Option<Promise>> {
    let Ast::Bin(op, lhs, value) = e else { return Ok(None) };
    let written = |a: &str| ps.iter().position(|p| p.name == a && p.mode != Mode::Read);
    let value = (**value).clone();
    match (&**lhs, op.as_str()) {
        (Ast::Var(a), "==") => Ok(written(a).map(|of| Promise { of, part: None, value })),
        (Ast::Slice(a, lo, hi), "==") => {
            let Ast::Var(a) = &**a else { return Ok(None) };
            let Some(of) = written(a) else { return Ok(None) };
            let (true, Ty::Arr(_, Some(n))) = (ps[of].ty.is_word_array(), &ps[of].ty) else {
                return no(format!("`{a}` is promised in parts, and only an array of words can be"));
            };
            match (const_of(lo).and_then(|k| k.to_u64()), const_of(hi).and_then(|k| k.to_u64())) {
                (Some(l), Some(h)) if l < h && h <= *n => {
                    Ok(Some(Promise { of, part: if (l, h) == (0, *n) { None } else { Some((l, h)) }, value }))
                }
                _ => no(format!("no such part of `{a}`")),
            }
        }
        _ => Ok(None),
    }
}

/// The promises about one array: one of all of it, or parts that make it up, in its order.
fn whole(p: &Param, parts: &[Option<(u64, u64)>]) -> bool {
    if parts == [None] {
        return true;
    }
    let mut at = 0;
    for part in parts {
        match part {
            Some((l, h)) if *l == at => at = *h,
            _ => return false,
        }
    }
    matches!(p.ty, Ty::Arr(_, Some(n)) if n == at)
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
            _ => no("a promise that is no comparison"),
        },
        _ => no("a promise that is no comparison"),
    }
}

fn byte_size(t: &Ty) -> u64 {
    match t {
        Ty::Arr(e, Some(n)) => width(e) as u64 / 8 * n,
        _ => 0,
    }
}

/// `a.u64(8) < N`, `a[3] <= N`: the place in `a` as (its first byte, how many bytes), and the first number too great.
fn field_bound(arrays: &[&Param], e: &Ast) -> Res<Option<(String, usize, usize, Int)>> {
    let Ast::Bin(op, place, n) = e else { return Ok(None) };
    if op != "<" && op != "<=" {
        return Ok(None);
    }
    let (a, i, view) = match &**place {
        Ast::Call(f, args) => match (view_width(f), args.as_slice()) {
            (Some(n), [a, i]) => (a, i, Some(n)),
            _ => return Ok(None),
        },
        Ast::Index(a, i) => (&**a, &**i, None),
        _ => return Ok(None),
    };
    let Ast::Var(a) = a else { return Ok(None) };
    let Some(p) = arrays.iter().find(|p| p.name == *a) else { return Ok(None) };
    let elem = width(p.ty.elem()) as u64 / 8;
    if view.is_some() && elem != 1 {
        return Ok(None);
    }
    let (unit, size) = view.map_or((elem, elem), |n| (1, n as u64));
    let (Some(i), Some(n)) = (const_of(i), const_of(n)) else { return no(format!("a bound in `{a}` that is no number")) };
    let n = if op == "<=" { n + 1u32 } else { n };
    match (i * unit).to_u64() {
        Some(at) if !n.is_zero() && at + size <= byte_size(&p.ty) => Ok(Some((a.clone(), at as usize, size as usize, int(&n)))),
        _ => no(format!("no such bound in `{a}`")),
    }
}

/// In a promise, `old(a)` is what `a` held; `a` alone would be what it holds then, which is not read. And nothing is
/// said of what an `out` array held.
fn entry_only(ps: &[Param], promised: bool, e: &Ast) -> Res<()> {
    let all = nodes(e);
    let uses = |a: &str, es: &[&Ast]| es.iter().filter(|n| matches!(n, Ast::Var(x) if x == a)).count();
    let mut old = Vec::new();
    for n in &all {
        if let Ast::Call(f, args) = n {
            if f == "old" {
                args.iter().for_each(|a| old.extend(nodes(a)));
            }
        }
    }
    for p in ps {
        let n = uses(&p.name, &all);
        if p.mode == Mode::Out && n > 0 || p.mode == Mode::Mut && promised && n != uses(&p.name, &old) {
            return no(format!("in a promise, what `{}` held is `old({})`, and of an `out` array it is not known", p.name, p.name));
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
    let promised = says.iter().map(|e| promise(&ps, e)).collect::<Res<Vec<_>>>()?;
    for (k, p) in ps.iter().enumerate().filter(|(_, p)| p.mode != Mode::Read) {
        let its: Vec<_> = promised.iter().flatten().filter(|q| q.of == k).map(|q| q.part).collect();
        if !whole(p, &its) {
            return no(format!("`{}` is not promised once and whole", p.name));
        }
    }

    let ds = def_types(&raw);
    let mut scope = Scope::new();
    let mut kinds = HashMap::new(); // every `[N]u32` parameter is represented as `words(p)`
    for p in &ps {
        if matches!(p.ty, Ty::Arr(_, None)) {
            scope.insert(format!("{}.len", p.name), Ty::Nat);
        }
        scope.insert(p.name.clone(), p.ty.clone());
        if p.ty.is_word_array() {
            kinds.insert(p.name.clone(), s_call("words", vec![s_name(&p.name)]));
        }
    }
    let number = |sc: &Scope, promised: bool, e: &Ast| -> Res<SExpr> {
        entry_only(&ps, promised, e)?;
        Ok(subst(&kinds, &ds.lower(sc, None, e)?))
    };

    let mut f = FnDecl { machine: if arm64 { "arm64" } else { "x86-64" }.into(), needs: c.needs, ..Default::default() };
    for p in &ps {
        let size = byte_size(&p.ty);
        let mut arg = |name: String, kind: ArgKind| f.args.push(FnArg { name, kind });
        match (&p.ty, p.mode) {
            (Ty::Arr(_, None), _) => {
                arg(p.name.clone(), ArgKind::Bytes(format!("{}_len", p.name)));
                arg(format!("{}_len", p.name), ArgKind::Number);
            }
            (Ty::Arr(_, _), Mode::Out) => arg(p.name.clone(), ArgKind::Out(size as usize)),
            (Ty::Arr(_, _), Mode::Mut) => arg(p.name.clone(), ArgKind::Inout(size as usize)),
            (Ty::Arr(_, _), Mode::Read) if p.ty.is_word_array() => arg(p.name.clone(), ArgKind::Fixed(size as usize)),
            (Ty::Arr(_, _), Mode::Read) => arg(p.name.clone(), ArgKind::BytesConst(size as usize)),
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
                require(&mut f, &nums, &s_bin(">=", x.clone(), n(lo)))?;
            }
            if *hi < two_to(64) {
                require(&mut f, &nums, &s_bin("<", x.clone(), n(hi)))?;
            }
        }
        for (v, e) in &p.preds {
            let own = Scope::from([(v.clone(), p.ty.clone())]);
            for e in all_conj(std::slice::from_ref(e)) {
                require(&mut f, &nums, &subst(&HashMap::from([(v.clone(), x.clone())]), &ds.test(&own, &e)?))?;
            }
        }
    }
    let arrays: Vec<&Param> = ps.iter().filter(|p| p.ty.is_arr()).collect();
    for (i, a) in arrays.iter().enumerate() {
        for b in &arrays[i + 1..] {
            if a.mode != Mode::Read || b.mode != Mode::Read {
                f.disjoint.push((a.name.clone(), b.name.clone(), Int::from(1u64)));
            }
        }
    }
    let of_bytes = |but: Mode| -> Vec<&Param> {
        ps.iter().filter(|p| p.mode != but && !p.ty.is_word_array() && byte_size(&p.ty) > 0).collect()
    };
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
            _ => match field_bound(&of_bytes(Mode::Out), &e)? {
                Some(b) => f.reg_bounds.push(b),
                None => {
                    entry_only(&ps, false, &e)?;
                    require(&mut f, &nums, &subst(&kinds, &ds.test(&scope, &e)?))?;
                }
            },
        }
    }
    for p in &ps {
        if p.ty.is_word_array() {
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
    for (e, promised) in says.iter().zip(&promised) {
        if let Some(q) = promised {
            let p = &ps[q.of];
            entry_only(&ps, true, &q.value)?;
            let (Ty::Arr(t, Some(n)), a) = (&p.ty, p.name.clone()) else { return no("a promise about what is no array") };
            let n = q.part.map_or(*n, |(l, h)| h - l);
            let want = Ty::arr((**t).clone(), Some(n));
            let x = subst(&kinds, &ds.lower(&scope, Some(&want), &q.value)?);
            if p.ty.is_word_array() {
                let part = q.part.map(|(l, h)| (4 * l as usize, 4 * (h - l) as usize));
                f.ensuresw.push((a, part, s_call("bytes_of", vec![x])));
            } else if parts(&x, "call").and_then(|c| c[0].as_atom()) == Some("bytes_of") {
                f.ensuresw.push((a, None, x));
            } else {
                f.ensures.push((a, s_num(0), s_num(byte_size(&p.ty)), x));
            }
            continue;
        }
        if let Some(b) = field_bound(&of_bytes(Mode::Read), e)? {
            f.out_bounds.push(b);
            continue;
        }
        match e {
            Ast::Bin(op, x, v) if op == "==" && ret.is_some() && f.returns.is_none() && matches!(&**x, Ast::Var(x) if x == "result") => {
                f.returns = Some(number(&scope, true, v)?);
                value = Some(ds.lower(&scope, None, v)?);
            }
            _ => f.post_facts.push(fact_of(&|e| number(&with_result, true, e), &bools, false, e)?),
        }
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
            f.returns = Some(s_call("result", given.iter().map(|a| subst(&kinds, &s_name(a))).collect()));
            defs.insert("result".into(), DefDecl { params: given, body: value.expect("it has a test") });
            order.push("result");
        }
    }
    let names: HashSet<String> = defs.keys().cloned().collect();
    let values = f.ensures.iter().flat_map(|e| [&e.1, &e.2, &e.3]).chain(f.ensuresw.iter().map(|e| &e.2));
    let used = values.chain(&f.returns).chain(&f.trace_exprs).chain(&f.post_facts).chain(defs.values().map(|d| &d.body));
    if !used.into_iter().all(|e| closed_sexpr(&names, e)) {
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
            ArgKind::Bytes(len) => format!("bytes {len}"),
            ArgKind::BytesConst(n) => format!("bytes {n}"),
            ArgKind::Out(n) => format!("out {n}"),
            ArgKind::Fixed(n) => format!("fixed {n}"),
            ArgKind::Inout(n) => format!("inout {n}"),
        };
        out.push(format!("arg {} {kind}", a.name));
    }
    out.extend(f.needs.iter().map(|w| format!("needs {w}")));
    out.extend(f.below.iter().map(|(x, n)| format!("below {x} {n}")));
    out.extend(f.atleast.iter().map(|(x, n)| format!("atleast {x} {n}")));
    out.extend(f.linpre.iter().map(|(k, ts)| format!("linpre {k}{}", ts.iter().map(|(x, a)| format!(" {x} {a}")).collect::<String>())));
    out.extend(f.decreases.iter().map(|x| format!("fndecreases {x}")));
    out.extend(f.aligns.iter().map(|(x, n)| format!("align {x} {n}")));
    out.extend(f.disjoint.iter().map(|(x, y, n)| format!("disjoint {x} {y} {n}")));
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
    out.extend(f.out_bounds.iter().map(|(x, a, b, n)| format!("outbelow {x} {a} {b} {n}")));
    out.extend(f.reg_bounds.iter().map(|(x, a, b, n)| format!("rbelow {x} {a} {b} {n}")));
    out.extend(f.post_facts.iter().map(|e| format!("postfact {e}")));
    out.extend(f.ensures.iter().map(|(x, lo, hi, v)| format!("ensures {x} {lo} {hi} {v}")));
    out.extend(f.ensuresw.iter().map(|(x, part, v)| format!("ensuresw {x} {}{v}", part.map_or(String::new(), |(a, n)| format!("{a} {n} ")))));
    out.push(format!("stack {}", f.stack));
    out.extend(f.scale.iter().map(|s| format!("{} {} {} {} {}", if s.linear { "stacklin" } else { "stackbits" }, s.step, s.arg, s.sub, s.div)));
    out
}
