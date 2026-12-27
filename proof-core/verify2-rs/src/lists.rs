//! Lists made thing by thing: by one a piece of memory says what stands in it (`memory.rs`), and a contract or a place what has to
//! (`outputs.rs`, `places.rs`).

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::LazyLock;

use num_traits::{Signed, ToPrimitive};

use crate::arith::{parse_int, Row};
use crate::exec_read::{atom, s_call, s_name, s_num, slist};
use crate::expr::{eval_arguments, eval_sexpr, is_native};
use crate::memory::{number, Says};
use crate::parser::{ProofStream, SExpr};
use crate::state::{FnCtx, SpecVal, SymState};

/// A list of `count` numbers of `elem` bytes each. Number `x` is what `body` gives, the names of `env` standing for these values. (`Core.Each`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Each<'a> {
    pub env: Vec<(&'a str, SpecVal)>,
    pub x: &'a str,
    pub body: Cow<'a, SExpr>,
    pub count: usize,
    pub elem: usize,
}

impl Each<'_> {
    pub fn bytes(&self) -> usize {
        self.count.saturating_mul(self.elem)
    }

    /// What the names stand for in number `j`.
    pub fn env_at(&self, j: &Row) -> HashMap<String, SpecVal> {
        let given = self.env.iter().map(|(name, v)| (name.to_string(), v.clone()));
        given.chain([(self.x.to_string(), SpecVal::Row(j.clone()))]).collect()
    }
}

/// The number of `(num N)`, where it is no less than zero.
fn count_of(e: &SExpr) -> Option<usize> {
    match e.as_list()? {
        [num, n] if num.as_atom() == Some("num") => parse_int(n.as_atom()?).ok()?.to_usize(),
        _ => None,
    }
}

/// `x`, `b` and `n` of `[b for x in 0..n]`.
fn from_zero(e: &SExpr) -> Option<(&str, &SExpr, usize)> {
    match e.as_list()? {
        [each, b, x, lo, n] if each.as_atom() == Some("each") && count_of(lo) == Some(0) => Some((x.as_atom()?, b, count_of(n)?)),
        _ => None,
    }
}

/// The parts of a text that is a list made thing by thing: `x`, what number `x` is, how many there are, and how many bytes each. `[b for x in 0..n]`
/// are bytes, `le_bytes(size, [b for x in 0..n])` numbers, and `bytes_of([b for x in 0..n])` words; these are their numbers. With `words` the text
/// gives words, and their bytes are meant. (`Core.thingByThing`)
pub fn thing_by_thing(words: bool, e: &SExpr) -> Option<(&str, Cow<'_, SExpr>, usize, usize)> {
    // `b >> 0` has a value only where `b` is a word, and is that word
    let number_of = |b: &SExpr| Cow::Owned(s_call("number.of", vec![slist(vec![atom("bin"), atom(">>"), b.clone(), s_num(0)])]));
    if let Some((x, b, n)) = from_zero(e) {
        return Some(if words { (x, number_of(b), n, 4) } else { (x, Cow::Borrowed(b), n, 1) });
    }
    match e.definition_use().filter(|_| !words)? {
        ("le_bytes", [size, list]) => {
            let (size, (x, b, n)) = count_of(size).filter(|n| matches!(n, 1 | 2 | 4 | 8)).zip(from_zero(list))?;
            Some((x, Cow::Borrowed(b), n, size))
        }
        ("bytes_of", [list]) => from_zero(list).map(|(x, b, n)| (x, number_of(b), n, 4)),
        _ => None,
    }
}

/// The list that a definition makes thing by thing of these, where it does. (`Core.madeBy`)
pub fn made_by<'a>(ctx: &'a FnCtx<'_>, f: &str, args: &[SpecVal], words: bool) -> Option<Each<'a>> {
    let def = ctx.defs.get(f).filter(|d| !is_native(f) && d.params.len() == args.len())?;
    let (x, body, count, elem) = thing_by_thing(words, &def.body)?;
    Some(Each { env: def.params.iter().map(String::as_str).zip(args.iter().cloned()).collect(), x, body, count, elem })
}

/// Byte `x` of the array `a`.
static ITS_BYTE: LazyLock<SExpr> = LazyLock::new(|| slist(vec![atom("index"), s_name("a"), s_name("x")]));

/// An array of bytes as such a list: number `x` is its byte `x`. (`Core.itself`)
fn itself(ctx: &FnCtx<'_>, v: &SpecVal) -> Option<Each<'static>> {
    let whole = |n: &Row| number(n).map(|n| if n.is_negative() { 0 } else { n.to_usize().unwrap_or(usize::MAX) });
    let count = match v {
        SpecVal::Buf(a) => whole(ctx.buf_len.get(a)?)?,
        SpecVal::Slice(a, _, len) if ctx.buf_len.contains_key(a) => whole(len)?,
        SpecVal::InRun(w) => ctx.outs_list.get(*w)?.2,
        _ => return None,
    };
    Some(Each { env: vec![("a", v.clone())], x: "x", body: Cow::Borrowed(&ITS_BYTE), count, elem: 1 })
}

impl Says {
    /// The list made thing by thing that the bytes are of by what is said, and where it begins. (`Core.Says.list?`)
    pub fn list<'a>(&self, ctx: &'a FnCtx<'_>) -> Option<(Each<'a>, &Row)> {
        match self {
            Says::Made(len, f, args, words, start) => made_by(ctx, f, args, *words).filter(|l| l.bytes() == *len).map(|l| (l, start)),
            Says::Value(SpecVal::MutCall(len, f, args), start) => made_by(ctx, f, args, false).filter(|l| l.bytes() == *len).map(|l| (l, start)),
            Says::Value(v, start) => itself(ctx, v).map(|l| (l, start)),
            _ => None,
        }
    }
}

/// Is an expression, by its text, an array itself, or a part of one? (`Core.SExpr.isArray`)
pub fn is_array(e: &SExpr) -> bool {
    let named = |e: &SExpr| matches!(e.as_list(), Some([name, _]) if name.as_atom() == Some("name"));
    named(e) || matches!(e.as_list(), Some([slice, of, _, _]) if slice.as_atom() == Some("slice") && named(of))
}

/// Is an expression, by its text, a list made thing by thing (as `each_of` follows it)? (`Core.isEach`)
pub fn is_each(ctx: &FnCtx<'_>, fuel: usize, words: bool, e: &SExpr) -> bool {
    match (fuel.checked_sub(1), e.definition_use()) {
        (Some(fuel), Some(("bytes_of", args))) if !words => matches!(args, [e] if is_each(ctx, fuel, true, e)),
        (Some(fuel), Some(("words", args))) if words => matches!(args, [e] if is_each(ctx, fuel, false, e)),
        (Some(fuel), Some((f, _))) => {
            let def = ctx.defs.get(f).filter(|_| !is_native(f));
            def.is_some_and(|d| thing_by_thing(words, &d.body).is_some() || is_each(ctx, fuel, words, &d.body))
        }
        _ => !words && is_array(e),
    }
}

/// The list made thing by thing that `e` is, and what a piece says of it where it begins at `start`: `e` is an array; or the use of a definition that
/// makes such a list, or what the definition that it uses is in turn, through at most `fuel` of them. What each is used with is worked out on the way.
/// `words`: `e` gives words, and their bytes are meant; so it is where they are asked for (`bytes_of`), and where the words of bytes are asked for it is
/// not any more (`words`). (`Core.eachOf`)
pub fn each_of<'a>(
    ctx: &'a FnCtx<'_>, no_list: &str, start: &Row, fuel: usize, words: bool, env: &HashMap<String, SpecVal>, st: &mut SymState, e: &'a SExpr,
    stream: &mut ProofStream<'_>,
) -> Result<(Says, Each<'a>), String> {
    let Some((fuel, (f, args))) = fuel.checked_sub(1).zip(e.definition_use()) else {
        if words || !is_array(e) {
            return Err(no_list.to_string());
        }
        let v = eval_sexpr(ctx, e, env, st, Some(stream))?;
        let list = itself(ctx, &v).ok_or(no_list)?;
        return Ok((Says::Value(v, start.clone()), list));
    };
    if f == if words { "words" } else { "bytes_of" } {
        let [e] = args else { return Err(no_list.to_string()) };
        let made = each_of(ctx, no_list, start, fuel, !words, env, st, e, stream)?;
        if words && made.1.bytes() % 4 != 0 {
            return Err("the words of what is no whole number of words".to_string());
        }
        return Ok(made);
    }
    let def = ctx.defs.get(f).filter(|_| !is_native(f)).ok_or(no_list)?;
    let vs = eval_arguments(ctx, args, env, st, Some(stream))?;
    if def.params.len() != vs.len() {
        return Err(no_list.to_string());
    }
    if let Some(list) = made_by(ctx, f, &vs, words) {
        return Ok((Says::Made(list.bytes(), f.to_string(), vs, words, start.clone()), list));
    }
    let env = def.params.iter().cloned().zip(vs).collect();
    each_of(ctx, no_list, start, fuel, words, &env, st, &def.body, stream)
}
