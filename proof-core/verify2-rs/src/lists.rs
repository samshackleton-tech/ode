//! Lists made thing by thing: by one a piece of memory says what stands in it (`memory.rs`), and a contract or a place what has to
//! (`outputs.rs`, `places.rs`).

use std::collections::HashMap;
use std::rc::Rc;

use num_traits::ToPrimitive;

use crate::arith::{parse_int, r_const_i64, r_const_u64, Row};
use crate::accord_read::{atom, s_bin, s_name, s_num, slist};
use crate::expr::{bound_value, eval_arguments, eval_cond_val_mode, eval_mut, eval_sexpr, is_byte_array, is_native, uses, CondVal, Followed, MutMode, LIST};
use crate::memory::{number, Area, Piece, Says};
use crate::outputs::NO_LIST;
use crate::parser::{DefDecl, ProofStream, SExpr};
use crate::state::{FnCtx, SpecVal, SymState};

/// A list of `count` numbers of `elem` bytes each. Number `x` is what `body` gives, the names of `env` standing for these values. (`Core.Each`)
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Each {
    pub env: Vec<(String, SpecVal)>,
    pub x: String,
    pub body: SExpr,
    pub count: u128,
    pub elem: usize,
}

/// The use of a definition: its name, and what it is used with.
pub type Use = (String, Rc<[SpecVal]>);

impl Each {
    pub fn bytes(&self) -> u128 {
        self.count.saturating_mul(self.elem as u128)
    }

    /// Is something that the list is made of a list written out? (Its things are then known by their numbers only.)
    pub fn written_out(&self) -> bool {
        self.env.iter().any(|(_, v)| matches!(v, SpecVal::Items(_)))
    }

    /// The value whose thing `x` the number `x` of this list is, where it is made so (`itself`).
    pub fn by_index(&self) -> Option<&SpecVal> {
        match &self.env[..] {
            [(a, v)] if a == "a" && self.x == "x" && self.body == slist(vec![atom("index"), s_name("a"), s_name("x")]) => Some(v),
            _ => None,
        }
    }

    /// The array whose own bytes such a list is, one for each thing. (`Core.Each.array?`)
    pub fn array(&self) -> Option<&SpecVal> {
        self.by_index().filter(|v| self.elem == 1 && is_byte_array(v))
    }

    /// Number `x` of the list is what the array `v` has as its element `x`, of as many bytes as each in the list has. (`Core.Each.isOf`)
    pub fn is_of(&self, v: &SpecVal) -> bool {
        let x = s_name(&self.x);
        let view = |a: &str| match self.elem {
            1 => Some(slist(vec![atom("index"), s_name(a), x.clone()])),
            n @ (2 | 4 | 8) => Some(slist(vec![atom("call"), atom(&format!(".u{}", 8 * n)), s_name(a), s_bin("*", s_num(n as u64), x.clone())])),
            _ => None,
        };
        let stands_for = |a: &str| self.env.iter().find(|(name, _)| name == a).map(|(_, u)| u);
        self.env.iter().any(|(a, _)| *a != self.x && stands_for(a) == Some(v) && view(a).as_ref() == Some(&self.body))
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
fn count_of(e: &SExpr) -> Option<u128> {
    match e.as_list()? {
        [num, n] if num.as_atom() == Some("num") => parse_int(n.as_atom()?).ok()?.to_u128(),
        _ => None,
    }
}

/// How many bytes each number of a list has that is an array's bytes.
pub const BYTES: usize = 1;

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

/// The parts of `[b for x in 0..n]`, a list made thing by thing, of numbers of `of` bytes each: `x`, the number that thing `x` is, how many there are, and how
/// many bytes each. (`Core.thingsOf`)
fn things_of(of: usize, e: &SExpr) -> Option<(&str, SExpr, u128, usize)> {
    match e.as_list()? {
        [each, b, x, lo, n] if each.as_atom() == Some("each") && count_of(lo) == Some(0) => Some((x.as_atom()?, b.clone(), count_of(n)?, of)),
        _ => None,
    }
}

/// A list made thing by thing (`each`) or a non-empty written list (`list`) of such numbers. (`Core.thingsListOf`)
fn things_list_of(of: usize, e: &SExpr) -> Option<(String, SExpr, u128, usize)> {
    if let Some([tag, xs @ ..]) = e.as_list() {
        if tag.as_atom() == Some("list") && !xs.is_empty() {
            let x = fresh_idx(xs)?;
            let b = list_if(&x, 0, xs)?;
            return Some((x, b, xs.len() as u128, of));
        }
    }
    things_of(of, e).map(|(x, b, n, eb)| (x.to_string(), b, n, eb))
}

/// What `le_bytes`, which gives bytes, is given: a list of the same bytes, and how many bytes each of its numbers is. (`Core.givenOf`)
fn given_of<'e>(of: usize, f: &str, args: &'e [SExpr]) -> Option<(usize, &'e SExpr)> {
    match (of, f, args) {
        (BYTES, "le_bytes", [size, e]) => count_of(size).filter(|n| matches!(n, 1 | 2 | 4 | 8)).map(|size| (size as usize, e)),
        _ => None,
    }
}

/// The parts of a text of bytes that is a list made thing by thing, or the bytes of one. (`Core.thingByThing`)
pub fn thing_by_thing(e: &SExpr) -> Option<(&str, SExpr, u128, usize)> {
    match parts(e) {
        ("call", [f, args @ ..]) => given_of(BYTES, f.as_atom()?, args).and_then(|(of, e)| things_of(of, e)),
        _ => things_of(BYTES, e),
    }
}

/// Like `thing_by_thing`, also accepting a non-empty written list (`list`) for call postconditions. (`Core.thingByThingList`)
pub fn thing_by_thing_list(e: &SExpr) -> Option<(String, SExpr, u128, usize)> {
    match parts(e) {
        ("call", [f, args @ ..]) => given_of(BYTES, f.as_atom()?, args).and_then(|(of, e)| things_list_of(of, e)),
        _ => things_list_of(BYTES, e),
    }
}

/// The list (by `each` or a non-empty `list`) that a definition produces for a callee's postcondition. (`Core.madeByCall`)
pub fn made_by_call(ctx: &FnCtx<'_>, f: &str, args: &[SpecVal]) -> Option<Rc<Each>> {
    let def = ctx.defs.get(f).filter(|d| !is_native(f) && d.params.len() == args.len())?;
    let (x, body, count, elem) = thing_by_thing_list(&def.body)?;
    Some(Rc::new(Each { env: def.params.iter().cloned().zip(args.iter().cloned()).collect(), x, body, count, elem }))
}

/// The list that a definition makes thing by thing of these, where it does. (`Core.madeBy`)
pub fn made_by(ctx: &FnCtx<'_>, f: &str, args: &[SpecVal]) -> Option<Rc<Each>> {
    let def = ctx.defs.get(f).filter(|d| !is_native(f) && d.params.len() == args.len())?;
    let (x, body, count, elem) = thing_by_thing(&def.body)?;
    Some(Rc::new(Each { env: def.params.iter().cloned().zip(args.iter().cloned()).collect(), x: x.to_string(), body, count, elem }))
}

/// How many things an array has, or a list written out. (`Core.SVal.count?`)
fn count(ctx: &FnCtx<'_>, v: &SpecVal) -> Option<u128> {
    match v {
        SpecVal::Items(l) => Some(l.len() as u128),
        v => ctx.mut_val_len(v),
    }
}

/// The list of `count` numbers of `elem` bytes each whose number `x` is thing `x` of this value.
pub fn indexed(v: SpecVal, count: u128, elem: usize) -> Rc<Each> {
    let body = slist(vec![atom("index"), s_name("a"), s_name("x")]);
    Rc::new(Each { env: vec![("a".to_string(), v)], x: "x".to_string(), body, count, elem })
}

/// Such a value as a list made thing by thing: number `x` is its thing `x`. (`Core.itself`)
fn itself(ctx: &FnCtx<'_>, of: usize, v: &SpecVal) -> Option<Rc<Each>> {
    Some(indexed(v.clone(), count(ctx, v)?, of))
}

/// So many bytes has a list, at most, whose count is not written out: as many as memory has. (`Core.ANY`)
pub const ANY: u128 = 1 << 64;

/// An array whose length is given with it, as such a list of its bytes. Nothing is said of how many of its things there are. (`Core.ofGiven`)
pub fn of_given(ctx: &FnCtx<'_>, v: &SpecVal) -> Option<Rc<Each>> {
    let given = match v {
        SpecVal::InRun(w) => ctx.outs_list.get(*w)?.len.fixed().is_none(),
        SpecVal::Buf(a) => number(ctx.buf_len.get(a)?).is_none(),
        _ => false,
    };
    given.then(|| indexed(v.clone(), ANY, BYTES))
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
            Says::Value(SpecVal::Items(_), _) => None,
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

/// `[e for x in lo..hi]`, or the bytes of such a list: how many of them each element has, and the parts of the list. (`Core.SExpr.each?`)
pub fn each_parts(e: &SExpr) -> Option<(usize, &[SExpr])> {
    match parts(e) {
        ("each", list @ [_, _, _, _]) => Some((BYTES, list)),
        ("call", [f, args @ ..]) => given_of(BYTES, f.as_atom()?, args).and_then(|(of, e)| match parts(e) {
            ("each", list @ [_, _, _, _]) => Some((of, list)),
            _ => None,
        }),
        _ => None,
    }
}

/// That `n` bytes from the place `at` on are the list which a definition makes, by its text, thing by thing. (`Core.listsBy`)
pub fn lists_by(ctx: &FnCtx<'_>, f: &str, args: &[SpecVal], n: usize, at: i64) -> Option<Says> {
    let given = made_by(ctx, f, args).filter(|l| l.bytes() == n as u128).map(|l| (l, Some((f.to_string(), args.into()))));
    let (list, by) = given.or_else(|| made_by_call(ctx, f, args).filter(|l| l.bytes() == n as u128).map(|l| (l, None)))?;
    Some(Says::Made(list, by, r_const_i64(at)))
}

/// After a call: what the contract says of the `n` bytes that the called function has written from the place `at` on, its names standing for the values of
/// `env`: that they are the list which `e` gives, or the value of an array or of the use of a definition; and where the text of that definition makes a list,
/// both. (What a definition gives is worked out where it is asked for, not here.) (`Core.promised`)
pub fn promised(
    ctx: &FnCtx<'_>, env: &HashMap<String, SpecVal>, st: &mut SymState, e: &SExpr, (area, at, n): (Area, i64, usize),
    quiet: bool, stream: &mut ProofStream<'_>,
) -> Result<(), String> {
    let lo = r_const_i64(at);
    let followed = if !is_value(e) && is_each(ctx, e) {
        Followed::List((in_order(env), e))
    } else {
        eval_mut(ctx, n, MutMode::Place(true), 200, env, st, e, stream)?
    };
    let says = match followed {
        Followed::List((names, e)) => {
            let (each, by) = each_of(ctx, NO_LIST, LIST, BYTES, &names, st, e, stream)?;
            vec![says_of(ctx, each, by, lo.clone())]
        }
        Followed::Value(v @ SpecVal::Put(..)) => {
            st.lay(area, &lo, n, quiet, &v);
            return Ok(());
        }
        Followed::Value(v) => {
            let list = if let SpecVal::MutCall(_, f, vs) = &v { lists_by(ctx, f, vs, n, at) } else { None };
            list.into_iter().chain([Says::Value(v, lo.clone())]).collect()
        }
    };
    st.write(Piece::new(area, lo, r_const_u64(n as u64), says, quiet));
    Ok(())
}

/// Puts the definitions that an expression uses, with the language's own, among `names`. (`Core.SExpr.calls`)
fn calls(e: &SExpr, names: &mut Vec<String>) {
    if let ("call", [f, ..]) = parts(e) { names.extend(f.as_atom().map(str::to_string)); }
    e.as_list().into_iter().flatten().for_each(|x| calls(x, names));
}

/// Puts there the definitions that an expression is a use of in the end: behind its `let`s, either way of an `if`, and in what `le_bytes` is given.
/// (`Core.SExpr.ends`)
fn ends(e: &SExpr, names: &mut Vec<String>) {
    match parts(e) {
        ("let", [_, _, rest]) => ends(rest, names),
        ("ifx", [_, a, b]) => {
            ends(a, names);
            ends(b, names);
        }
        ("call", [f, _, x]) if f.as_atom() == Some("le_bytes") => ends(x, names),
        ("call", [f, ..]) => names.extend(f.as_atom().map(str::to_string)),
        _ => {}
    }
}

/// The definitions that `next` names in an expression, and in the text of one that it has named: each is looked at once. (`Core.reached`)
fn reached<'c>(ctx: &'c FnCtx<'_>, next: fn(&SExpr, &mut Vec<String>), e: &SExpr) -> HashMap<&'c str, &'c DefDecl> {
    let (mut names, mut found) = (vec![], HashMap::new());
    next(e, &mut names);
    while let Some(f) = names.pop() {
        if let Some((f, d)) = ctx.defs.get_key_value(&f) {
            if found.insert(f.as_str(), d).is_none() { next(&d.body, &mut names); }
        }
    }
    found
}

/// Does the expression come to a use of the definition `f`, through `let`, `if` and the definitions it uses? (`Core.comesTo`)
pub fn comes_to(ctx: &FnCtx<'_>, f: &str, e: &SExpr) -> bool {
    reached(ctx, ends, e).contains_key(f)
}

/// Is it a list in the end, by its text? (`Core.SExpr.isList`)
fn is_list(e: &SExpr) -> bool {
    match parts(e) {
        ("list", _) | ("each", [_, _, _, _]) | ("slice", [_, _, _]) | ("with", [_, ..]) => true,
        ("let", [_, _, rest]) => is_list(rest),
        ("ifx", [_, a, b]) => is_list(a) || is_list(b),
        ("call", [f, ..]) => f.as_atom() == Some("le_bytes"),
        _ => false,
    }
}

/// Is it worked out without a choice: with no `if` in it, and no list made thing by thing? (`Core.SExpr.isPlain`)
fn is_plain(e: &SExpr) -> bool {
    match parts(e) {
        ("ifx", [_, _, _]) | ("each", [_, _, _, _]) => false,
        _ => e.as_list().is_none_or(|xs| xs.iter().all(is_plain)),
    }
}

/// Is it worked out without a choice, with the definitions that it uses? None of them uses itself, or gives a list that is not written out. (`Core.pureVal`)
fn pure_val(ctx: &FnCtx<'_>, e: &SExpr) -> bool {
    let gives_list = |e: &SExpr| is_list(e) || reached(ctx, ends, e).values().any(|d| is_list(&d.body));
    is_plain(e) && reached(ctx, calls, e).iter().all(|(f, d)| is_plain(&d.body) && !uses(&d.body, f) && (is_written(&d.body) || !gives_list(&d.body)))
}

/// Is each of its ends a list made thing by thing, an array or a list written out, or the use of a definition? What comes before is worked out without a
/// choice. (`Core.endsEach`)
fn ends_each(ctx: &FnCtx<'_>, of: usize, e: &SExpr) -> bool {
    match parts(e) {
        ("let", [_, val, rest]) => pure_val(ctx, val) && ends_each(ctx, of, rest),
        ("ifx", [_, a, b]) => ends_each(ctx, of, a) && ends_each(ctx, of, b),
        ("call", [f, args @ ..]) => match f.as_atom().unwrap_or("") {
            f if is_native(f) => given_of(of, f, args).is_some_and(|(of, e)| ends_each(ctx, of, e)),
            f => ctx.defs.contains_key(f) && args.iter().all(|a| pure_val(ctx, a)),
        },
        ("list", elems) => elems.iter().all(|x| pure_val(ctx, x)),
        _ => things_of(of, e).is_some() || is_array(e),
    }
}

/// Is an expression, by its text, a list made thing by thing, or an array or a list written out, of numbers (as `each_of` follows it)? What a definition gives
/// that uses itself is one value. (`Core.isEach`)
pub fn is_each(ctx: &FnCtx<'_>, e: &SExpr) -> bool {
    ends_each(ctx, BYTES, e) && reached(ctx, ends, e).iter().all(|(f, d)| !uses(&d.body, f) && ends_each(ctx, BYTES, &d.body))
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
    ctx: &FnCtx<'_>, no_list: &str, of: usize, env: &[(String, SpecVal)], st: &mut SymState, e: &SExpr, stream: &mut ProofStream<'_>,
) -> Result<Rc<Each>, String> {
    let v = eval_sexpr(ctx, e, &by_name(env), st, Some(stream))?;
    itself(ctx, of, &v).or_else(|| of_given(ctx, &v).filter(|_| of == BYTES)).ok_or_else(|| no_list.to_string())
}

/// The list of such things that `e` is, as one made thing by thing; and, where a definition makes it so and gives its bytes, the use of that. `e` may be
/// such a list, an array, a list written out, a `let` or an `if` before one, or the use of a definition or of one of the language's own functions that
/// gives one: through at most `fuel` of all these. What each is used with is worked out on the way. (`Core.eachOf`)
pub fn each_of(
    ctx: &FnCtx<'_>, no_list: &str, fuel: usize, of: usize, env: &[(String, SpecVal)], st: &mut SymState, e: &SExpr, stream: &mut ProofStream<'_>,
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
                let (given, e) = given_of(of, f, args).ok_or(no_list)?;
                return each_of(ctx, no_list, fuel, given, env, st, e, stream);
            }
            let def = ctx.defs.get(f).ok_or_else(|| format!("no definition {f}"))?;
            let vs = eval_arguments(ctx, args, &by_name(env), st, Some(stream))?;
            if def.params.len() != vs.len() {
                return Err(no_list.to_string());
            }
            let given: Vec<_> = def.params.iter().cloned().zip(vs.iter().cloned()).collect();
            let (list, by) = each_of(ctx, no_list, fuel, of, &given, st, &def.body, stream)?;
            let itself = of == BYTES && thing_by_thing(&def.body).is_some();
            Ok((list, if itself { Some((f.to_string(), vs.into())) } else { by }))
        }
        _ => match things_of(of, e) {
            Some((x, body, count, elem)) => Ok((Rc::new(Each { env: env.to_vec(), x: x.to_string(), body, count, elem }), None)),
            None => Ok((value_of(ctx, no_list, of, env, st, e, stream)?, None)),
        },
    }
}
