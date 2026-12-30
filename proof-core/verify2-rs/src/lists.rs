//! Lists made thing by thing: by one a piece of memory says what stands in it (`memory.rs`), and a contract or a place what has to
//! (`outputs.rs`, `places.rs`).

use std::collections::HashMap;
use std::rc::Rc;

use num_traits::ToPrimitive;

use crate::arith::{parse_int, r_const_i64, r_const_u64, Int, Row};
use crate::accord_read::{atom, s_name, s_num, slist};
use crate::expr::{bound_value, eval_arguments, eval_cond_val_mode, eval_mut, eval_sexpr, is_byte_array, is_native, uses, CondVal, Followed, MutMode, DEEP, LIST};
use crate::memory::{Area, Piece, Says};
use crate::outputs::NO_LIST;
use crate::parser::{ProofStream, SExpr};
use crate::state::{FnCtx, SpecVal, SymState};

/// A list of `count` numbers of `elem` bytes each. Number `x` is what `body` gives, the names of `env` standing for these values. (`Core.Each`)
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Each {
    pub env: Vec<(String, SpecVal)>,
    pub x: String,
    pub body: SExpr,
    pub count: usize,
    pub elem: usize,
}

/// The use of a definition: its name, and what it is used with.
pub type Use = (String, Vec<SpecVal>);

impl Each {
    pub fn bytes(&self) -> usize {
        self.count.saturating_mul(self.elem)
    }

    /// Is something that the list is made of a list written out? (Its things are then known by their numbers only.)
    pub fn written_out(&self) -> bool {
        self.env.iter().any(|(_, v)| matches!(v, SpecVal::Items(_)))
    }

    /// The array whose own bytes such a list is, one for each thing. (`Core.Each.array?`)
    pub fn array(&self) -> Option<&SpecVal> {
        match &self.env[..] {
            [(a, v)] if a == "a" && self.x == "x" && self.elem == 1 && self.body == slist(vec![atom("index"), s_name("a"), s_name("x")]) && is_byte_array(v) => Some(v),
            _ => None,
        }
    }

    /// Are two such lists of the same text, whatever its names stand for?
    pub fn same_text(&self, other: &Each) -> bool {
        let names = |l: &Each| l.env.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>();
        self.x == other.x && self.body == other.body && self.count == other.count && self.elem == other.elem && names(self) == names(other)
    }

    /// What its names stand for.
    pub fn values(&self) -> Vec<SpecVal> {
        self.env.iter().map(|(_, v)| v.clone()).collect()
    }

    /// What the names stand for in number `j`.
    pub fn env_at(&self, j: &Row) -> HashMap<String, SpecVal> {
        let mut env = by_name(&self.env);
        env.insert(self.x.clone(), SpecVal::Row(j.clone()));
        env
    }
}

/// The names and what they stand for, the first of two with one name.
fn by_name(env: &[(String, SpecVal)]) -> HashMap<String, SpecVal> {
    env.iter().rev().cloned().collect()
}

/// Names that no list has an order for, in that of the alphabet.
pub fn in_order(env: &HashMap<String, SpecVal>) -> Vec<(String, SpecVal)> {
    let mut env: Vec<_> = env.iter().map(|(name, v)| (name.clone(), v.clone())).collect();
    env.sort_by(|a, b| a.0.cmp(&b.0));
    env
}

/// The number of `(num N)`, where it is no less than zero.
fn count_of(e: &SExpr) -> Option<usize> {
    match e.as_list()? {
        [num, n] if num.as_atom() == Some("num") => parse_int(n.as_atom()?).ok()?.to_usize(),
        _ => None,
    }
}

/// What the things of a list are: nonnegative numbers of so many bytes each. (`Core.Things`)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Things {
    Numbers(usize),
}

pub const BYTES: Things = Things::Numbers(1);

/// Whether name `x` occurs free anywhere in `e`. (`Core.SExpr.hasName`)
fn has_name(e: &SExpr, x: &str) -> bool {
    let Some(items) = e.as_list() else { return false };
    let Some(tag) = items.first().and_then(|s| s.as_atom()) else { return false };
    match (tag, &items[1..]) {
        ("name", [y]) => y.as_atom() == Some(x),
        ("num", _) => false,
        ("bin", [_, a, b]) | ("index", [a, b]) => has_name(a, x) || has_name(b, x),
        ("ifx", [c, a, b]) | ("slice", [c, a, b]) => has_name(c, x) || has_name(a, x) || has_name(b, x),
        ("call", [_, args @ ..]) => args.iter().any(|a| has_name(a, x)),
        ("list", args) => args.iter().any(|a| has_name(a, x)),
        ("let", [y, e, r]) => has_name(e, x) || (y.as_atom() != Some(x) && has_name(r, x)),
        ("each", [b, y, lo, hi]) => has_name(lo, x) || has_name(hi, x) || (y.as_atom() != Some(x) && has_name(b, x)),
        ("with", [a, ps @ ..]) => has_name(a, x) || ps.iter().any(|p| has_name(p, x)),
        _ => false,
    }
}

/// Pick a fresh index variable name not occurring free in `xs`. (`Core.freshIdx`)
fn fresh_idx(xs: &[SExpr]) -> Option<String> {
    for n in (0..16).rev() {
        let nm = format!("__k{n}");
        if !xs.iter().any(|e| has_name(e, &nm)) {
            return Some(nm);
        }
    }
    None
}

/// Cascaded `if` selecting element `k` of a non-empty list by index name `x`. (`Core.listIf`)
fn list_if(x: &str, k: usize, xs: &[SExpr]) -> Option<SExpr> {
    match xs {
        [] => None,
        [e] => Some(e.clone()),
        [e, rest @ ..] => {
            let r = list_if(x, k + 1, rest)?;
            let cond = slist(vec![atom("bin"), atom("=="), s_name(x), s_num(k as u64)]);
            Some(slist(vec![atom("ifx"), cond, e.clone(), r]))
        }
    }
}

impl Things {
    /// How many bytes each is.
    fn size(self) -> usize {
        let Things::Numbers(size) = self;
        size
    }

    /// The parts of `[b for x in 0..n]`, a list made thing by thing: `x`, the number that thing `x` is, how many there are, and how many bytes each.
    fn made(self, e: &SExpr) -> Option<(&str, SExpr, usize, usize)> {
        match e.as_list()? {
            [each, b, x, lo, n] if each.as_atom() == Some("each") && count_of(lo) == Some(0) => {
                Some((x.as_atom()?, b.clone(), count_of(n)?, self.size()))
            }
            _ => None,
        }
    }

    /// A list made thing by thing (`each`) or a non-empty written list (`list`) of these things. (`Core.Things.madeList`)
    fn made_list(self, e: &SExpr) -> Option<(String, SExpr, usize, usize)> {
        if let Some([tag, xs @ ..]) = e.as_list() {
            if tag.as_atom() == Some("list") && !xs.is_empty() {
                let x = fresh_idx(xs)?;
                let b = list_if(&x, 0, xs)?;
                return Some((x, b, xs.len(), self.size()));
            }
        }
        self.made(e).map(|(x, b, n, eb)| (x.to_string(), b, n, eb))
    }

    /// What a function of the language's own that gives such things is given: a list of the same bytes, and what the things of that one are.
    /// (`le_bytes` gives the bytes of numbers, `bytes_of` those of 4-byte words, and `words` the 4-byte words of bytes.)
    fn given<'e>(self, f: &str, args: &'e [SExpr]) -> Option<(Things, &'e SExpr)> {
        match (self, f, args) {
            (BYTES, "le_bytes", [size, e]) => count_of(size).filter(|n| matches!(n, 1 | 2 | 4 | 8)).map(|size| (Things::Numbers(size), e)),
            (BYTES, "bytes_of", [e]) => Some((Things::Numbers(4), e)),
            (Things::Numbers(4), "words", [e]) => Some((BYTES, e)),
            _ => None,
        }
    }
}

/// The parts of a text of bytes that is a list made thing by thing, or the bytes of one. (`Core.thingByThing`)
pub fn thing_by_thing(e: &SExpr) -> Option<(&str, SExpr, usize, usize)> {
    match parts(e) {
        ("call", [f, args @ ..]) => BYTES.given(f.as_atom()?, args).and_then(|(of, e)| of.made(e)),
        _ => BYTES.made(e),
    }
}

/// Like `thing_by_thing`, also accepting a non-empty written list (`list`) for call postconditions. (`Core.thingByThingList`)
pub fn thing_by_thing_list(e: &SExpr) -> Option<(String, SExpr, usize, usize)> {
    match parts(e) {
        ("call", [f, args @ ..]) => BYTES.given(f.as_atom()?, args).and_then(|(of, e)| of.made_list(e)),
        _ => BYTES.made_list(e),
    }
}

/// The list (by `each` or a non-empty `list`) that a definition produces for a callee's postcondition. (`Core.madeByCall`)
pub fn made_by_call(ctx: &FnCtx<'_>, f: &str, args: &[SpecVal]) -> Option<Rc<Each>> {
    let def = ctx.defs.get(f).filter(|d| !is_native(f) && d.params.len() == args.len())?;
    let (x, body, count, elem) = thing_by_thing_list(&def.body)?;
    Some(Rc::new(Each { env: def.params.iter().cloned().zip(args.iter().cloned()).collect(), x, body, count, elem }))
}

/// The 4-byte-element list (`each` or non-empty `list`) that a `[N]u32`-returning definition produces. (`Core.madeByWords`)
pub fn made_by_words(ctx: &FnCtx<'_>, f: &str, args: &[SpecVal]) -> Option<Rc<Each>> {
    let def = ctx.defs.get(f).filter(|d| !is_native(f) && d.params.len() == args.len())?;
    let (x, body, count, elem) = Things::Numbers(4).made_list(&def.body)?;
    Some(Rc::new(Each { env: def.params.iter().cloned().zip(args.iter().cloned()).collect(), x, body, count, elem }))
}

/// The list that a definition makes thing by thing of these, where it does. (`Core.madeBy`)
pub fn made_by(ctx: &FnCtx<'_>, f: &str, args: &[SpecVal]) -> Option<Rc<Each>> {
    let def = ctx.defs.get(f).filter(|d| !is_native(f) && d.params.len() == args.len())?;
    let (x, body, count, elem) = thing_by_thing(&def.body)?;
    Some(Rc::new(Each { env: def.params.iter().cloned().zip(args.iter().cloned()).collect(), x: x.to_string(), body, count, elem }))
}

/// How many things an array has, or a list written out. (`Core.SVal.count?`)
fn count(ctx: &FnCtx<'_>, v: &SpecVal) -> Option<usize> {
    match v {
        SpecVal::Words(v) => count(ctx, v).map(|n| n / 4),
        SpecVal::Items(l) => Some(l.len()),
        v => ctx.mut_val_len(v),
    }
}

/// Such a value as a list made thing by thing: number `x` is its thing `x`. (`Core.itself`)
fn itself(ctx: &FnCtx<'_>, of: Things, v: &SpecVal) -> Option<Rc<Each>> {
    let body = slist(vec![atom("index"), s_name("a"), s_name("x")]);
    Some(Rc::new(Each { env: vec![("a".to_string(), v.clone())], x: "x".to_string(), body, count: count(ctx, v)?, elem: of.size() }))
}

impl SpecVal {
    /// The list made thing by thing that these bytes are, by the text of the definition that gives them, or as such. (`Core.SVal.list?`)
    pub fn list(&self, ctx: &FnCtx<'_>) -> Option<Rc<Each>> {
        match self {
            SpecVal::Made(list) => Some(list.clone()),
            SpecVal::MutCall(len, f, args) => made_by(ctx, f, args).filter(|l| l.bytes() == *len),
            _ => None,
        }
    }
}

/// Is it a list written out, by its text? (`Core.SExpr.isWritten`)
pub fn is_written(e: &SExpr) -> bool {
    match parts(e) {
        ("list", _) => true,
        ("call", [f, sz, inner]) if f.as_atom() == Some("le_bytes") && count_of(sz).is_some_and(|n| matches!(n, 1 | 2 | 4 | 8)) => is_written(inner),
        ("let", [_, _, rest]) => is_written(rest),
        ("ifx", [_, a, b]) => is_written(a) && is_written(b),
        _ => false,
    }
}

impl Says {
    /// The list made thing by thing that the bytes are of by what is said, and where it begins. (`Core.Says.list?`)
    pub fn list(&self, ctx: &FnCtx<'_>) -> Option<(Rc<Each>, &Row)> {
        match self {
            Says::Made(list, _, start) => Some((list.clone(), start)),
            Says::Value(SpecVal::Words(_) | SpecVal::Items(_), _) => None,
            Says::Value(v @ (SpecVal::MutCall(..) | SpecVal::Made(_)), start) => v.list(ctx).map(|l| (l, start)),
            Says::Value(v, start) => itself(ctx, BYTES, v).map(|l| (l, start)),
            _ => None,
        }
    }
}

/// That some bytes are those of a list, from the place `start` on. Where the list is an array, byte by byte, a piece says that they are the array's.
/// (`Core.Each.says`)
pub fn says_of(ctx: &FnCtx<'_>, each: Rc<Each>, by: Option<Use>, start: Row) -> Says {
    if let [(_, v)] = each.env.as_slice() {
        let array = Says::Value(v.clone(), start.clone());
        if array.list(ctx).is_some_and(|(l, _)| l == each) {
            return array;
        }
    }
    Says::Made(each, by, start)
}

/// Is an expression, by its text, an array itself, or a part of one? (`Core.SExpr.isArray`)
pub fn is_array(e: &SExpr) -> bool {
    let named = |e: &SExpr| matches!(e.as_list(), Some([name, _]) if name.as_atom() == Some("name"));
    named(e) || matches!(e.as_list(), Some([slice, of, _, _]) if slice.as_atom() == Some("slice") && named(of))
}

/// Does an expression, by its text, give what is known as one value: an array, a part of one, or the use of a definition? (`Core.SExpr.isValue`)
fn is_value(e: &SExpr) -> bool {
    match parts(e) {
        ("call", [f, ..]) => !is_native(f.as_atom().unwrap_or("")),
        _ => is_array(e),
    }
}

/// After a call: what the contract says of the `n` bytes that the called function has written from the place `at` on, its names standing for the values of
/// `env`: that they are the list which `e` gives, or the value of an array or of the use of a definition; and where that definition gives a list, both.
/// (`Core.promised`)
pub fn promised(
    ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, e: &SExpr, (area, at, n): (Area, i64, usize),
    (bounds, quiet): (Vec<(Int, usize, Int)>, bool), stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let lo = r_const_i64(at);
    let piece = |says: Vec<Says>| {
        let mut p = Piece::new(area, lo.clone(), r_const_u64(n as u64), says, quiet);
        p.bounds = bounds.clone();
        p
    };
    let list = |env: &[(String, SpecVal)], st: &mut SymState, e: &SExpr, more: Option<Says>, stream: &mut ProofStream<'_>| {
        let (each, by) = each_of(ctx, NO_LIST, LIST, BYTES, env, st, e, stream)?;
        st.write(piece(std::iter::once(says_of(ctx, each, by, lo.clone())).chain(more).collect()));
        Ok(())
    };
    if !is_value(e) && is_each(ctx, DEEP, BYTES, e) {
        return list(&in_order(env), st, e, None, stream);
    }
    let v = match eval_mut(ctx, n, MutMode::Place(true), 200, env, st, e, stream)? {
        Followed::Value(v) => v,
        Followed::List((names, e)) => return list(&names, st, e, None, stream),
    };
    match &v {
        SpecVal::Put(..) => st.lay(area, &lo, n, quiet, &v),
        SpecVal::MutCall(_, f, vs) => {
            if let Some(d) = ctx.defs.get(f).filter(|_| gives_each(ctx, DEEP - 1, BYTES, f)) {
                let names: Vec<_> = d.params.iter().cloned().zip(vs.iter().cloned()).collect();
                return list(&names, st, &d.body, Some(Says::Value(v.clone(), lo.clone())), stream);
            }
            st.write(piece(vec![Says::Value(v, lo.clone())]));
        }
        _ => st.write(piece(vec![Says::Value(v, lo.clone())])),
    }
    Ok(())
}

/// Does `e` avoid `.each` comprehensions and self-recursive definitions (within `fuel` steps)? (`Core.noEachOrRec`)
pub fn no_each_or_rec(ctx: &FnCtx<'_>, fuel: usize, e: &SExpr) -> bool {
    if fuel == 0 { return true; }
    match parts(e) {
        ("name", _) | ("num", _) => true,
        ("each", [_, _, _, _]) => false,
        ("call", [f, args @ ..]) => {
            let fname = f.as_atom().unwrap_or("");
            args.iter().all(|a| no_each_or_rec(ctx, fuel, a))
                && (is_native(fname)
                    || ctx.defs.get(fname).is_none_or(|d| !uses(&d.body, fname) && no_each_or_rec(ctx, fuel - 1, &d.body)))
        }
        ("let", [_, a, b]) | ("bin", [_, a, b]) | ("index", [a, b]) =>
            no_each_or_rec(ctx, fuel, a) && no_each_or_rec(ctx, fuel, b),
        ("ifx", [a, b, c]) | ("slice", [a, b, c]) =>
            no_each_or_rec(ctx, fuel, a) && no_each_or_rec(ctx, fuel, b) && no_each_or_rec(ctx, fuel, c),
        ("list", xs) => xs.iter().all(|x| no_each_or_rec(ctx, fuel, x)),
        ("with", [a, ps @ ..]) =>
            no_each_or_rec(ctx, fuel, a) && ps.iter().all(|p| no_each_or_rec(ctx, fuel, p)),
        _ => e.as_list().is_none_or(|xs| xs.iter().all(|x| no_each_or_rec(ctx, fuel, x))),
    }
}

/// Does `e` evaluate to a list/byte-run (rather than a scalar number)? (`Core.returnsList`)
fn returns_list(ctx: &FnCtx<'_>, fuel: usize, e: &SExpr) -> bool {
    if fuel == 0 { return false; }
    match parts(e) {
        ("list", _) | ("each", [_, _, _, _]) | ("slice", [_, _, _]) | ("with", [_, ..]) => true,
        ("let", [_, _, rest]) => returns_list(ctx, fuel, rest),
        ("ifx", [_, a, b]) => returns_list(ctx, fuel, a) || returns_list(ctx, fuel, b),
        ("call", [f, ..]) => match f.as_atom().unwrap_or("") {
            "le_bytes" | "bytes_of" | "words" => true,
            fname if is_native(fname) => false,
            fname => ctx.defs.get(fname).is_some_and(|d| !uses(&d.body, fname) && returns_list(ctx, fuel - 1, &d.body)),
        },
        _ => false,
    }
}

/// Can `eval_sexpr` evaluate `e` without branching on `ifx`, hitting an `each`, entering a recursive definition,
/// or calling a composed list-returning definition whose body is not `is_written`? (`Core.pureVal`)
fn pure_val(ctx: &FnCtx<'_>, fuel: usize, e: &SExpr) -> bool {
    if fuel == 0 { return false; }
    match parts(e) {
        ("name", _) | ("num", _) => true,
        ("ifx", [_, _, _]) | ("each", [_, _, _, _]) => false,
        ("call", [f, args @ ..]) => {
            let fname = f.as_atom().unwrap_or("");
            args.iter().all(|a| pure_val(ctx, fuel, a))
                && (is_native(fname)
                    || ctx.defs.get(fname).is_some_and(|d| {
                        !uses(&d.body, fname)
                            && (is_written(&d.body) || !returns_list(ctx, fuel - 1, &d.body))
                            && pure_val(ctx, fuel - 1, &d.body)
                    }))
        }
        ("let", [_, a, b]) | ("bin", [_, a, b]) | ("index", [a, b]) => pure_val(ctx, fuel, a) && pure_val(ctx, fuel, b),
        ("slice", [a, b, c]) => pure_val(ctx, fuel, a) && pure_val(ctx, fuel, b) && pure_val(ctx, fuel, c),
        ("list", xs) => xs.iter().all(|x| pure_val(ctx, fuel, x)),
        ("with", [a, ps @ ..]) => pure_val(ctx, fuel, a) && ps.iter().all(|p| pure_val(ctx, fuel, p)),
        _ => e.as_list().is_none_or(|xs| xs.iter().all(|x| pure_val(ctx, fuel, x))),
    }
}

/// Is an expression, by its text, a list made thing by thing, or an array or a list written out, of numbers (as `each_of` follows it)? (`Core.isEach`)
pub fn is_each(ctx: &FnCtx<'_>, fuel: usize, of: Things, e: &SExpr) -> bool {
    if fuel == 0 { return false; }
    match parts(e) {
        ("let", [_, val, rest]) => pure_val(ctx, fuel, val) && is_each(ctx, fuel, of, rest),
        ("ifx", [_, a, b]) => is_each(ctx, fuel, of, a) && is_each(ctx, fuel, of, b),
        ("call", [f, args @ ..]) => match f.as_atom().unwrap_or("") {
            f if is_native(f) => of.given(f, args).is_some_and(|(of, e)| is_each(ctx, fuel, of, e)),
            f => args.iter().all(|a| pure_val(ctx, fuel, a)) && gives_each(ctx, fuel - 1, of, f),
        },
        ("list", elems) => elems.iter().all(|x| pure_val(ctx, fuel, x)),
        _ => of.made(e).is_some() || is_array(e),
    }
}

/// Is what the definition `f` gives such a list, by its text? What a definition gives that uses itself is one value.
fn gives_each(ctx: &FnCtx<'_>, fuel: usize, of: Things, f: &str) -> bool {
    ctx.defs.get(f).is_some_and(|d| !uses(&d.body, f) && is_each(ctx, fuel, of, &d.body))
}

/// The head of an expression, and what comes after it.
pub(crate) fn parts(e: &SExpr) -> (&str, &[SExpr]) {
    match e.as_list() {
        Some([head, rest @ ..]) => (head.as_atom().unwrap_or(""), rest),
        _ => ("", &[]),
    }
}

/// The value that `e` is, an array or a list written out of such things, as a list made thing by thing. (`Core.valueOf`)
fn value_of(
    ctx: &FnCtx<'_>, no_list: &str, of: Things, env: &[(String, SpecVal)], st: &mut SymState, e: &SExpr, stream: &mut ProofStream<'_>,
) -> Result<Rc<Each>, String> {
    let v = eval_sexpr(ctx, e, &by_name(env), st, Some(stream))?;
    itself(ctx, of, &v).ok_or_else(|| no_list.to_string())
}

/// The list of such things that `e` is, as one made thing by thing; and, where a definition makes it so and gives its bytes, the use of that. `e` may be
/// such a list, an array, a list written out, a `let` or an `if` before one, or the use of a definition or of one of the language's own functions that
/// gives one: through at most `fuel` of all these. What each is used with is worked out on the way. (`Core.eachOf`)
pub fn each_of(
    ctx: &FnCtx<'_>, no_list: &str, fuel: usize, of: Things, env: &[(String, SpecVal)], st: &mut SymState, e: &SExpr, stream: &mut ProofStream<'_>,
) -> Result<(Rc<Each>, Option<Use>), String> {
    let fuel = fuel.checked_sub(1).ok_or("a list defined deeper than this verifier follows")?;
    match parts(e) {
        ("let", [x, e, rest]) => {
            let v = bound_value(ctx, e, &by_name(env), st, Some(stream))?;
            let env = [&[(x.as_atom().ok_or(no_list)?.to_string(), v)], env].concat();
            each_of(ctx, no_list, fuel, of, &env, st, rest, stream)
        }
        ("ifx", [c, a, b]) => match eval_cond_val_mode(ctx, c, &by_name(env), st, stream, false)? {
            CondVal::Bool(taken) => each_of(ctx, no_list, fuel, of, env, st, if taken { a } else { b }, stream),
            CondVal::Bit(_) => Err("a condition that is not true or false".to_string()),
        },
        ("call", [f, args @ ..]) => {
            let f = f.as_atom().ok_or(no_list)?;
            if is_native(f) {
                let (given, e) = of.given(f, args).ok_or(no_list)?;
                let made = each_of(ctx, no_list, fuel, given, env, st, e, stream)?;
                return if made.0.bytes() % of.size() == 0 { Ok(made) } else { Err("the words of what is no whole number of words".to_string()) };
            }
            let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
            let vs = eval_arguments(ctx, args, &by_name(env), st, Some(stream))?;
            if def.params.len() != vs.len() {
                return Err(no_list.to_string());
            }
            let given: Vec<_> = def.params.iter().cloned().zip(vs.iter().cloned()).collect();
            let (list, by) = each_of(ctx, no_list, fuel, of, &given, st, &def.body, stream)?;
            let itself = of == BYTES && thing_by_thing(&def.body).is_some();
            Ok((list, if itself { Some((f.to_string(), vs)) } else { by }))
        }
        _ => match of.made(e) {
            Some((x, body, count, elem)) => Ok((Rc::new(Each { env: env.to_vec(), x: x.to_string(), body, count, elem }), None)),
            None => Ok((value_of(ctx, no_list, of, env, st, e, stream)?, None)),
        },
    }
}
