//! Chumsky-based S-expression, `.statement`, and `.proof` parsers for `ode-verify2`.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

use chumsky::prelude::*;
use num_traits::{Signed, Zero};

use crate::arith::{parse_int, r_new, Int, RefuteStep, Row};
use crate::table::vec_reg_index;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

impl SExpr {
    pub fn as_atom(&self) -> Option<&str> {
        match self {
            SExpr::Atom(s) => Some(s.as_str()),
            _ => None,
        }
    }
    pub fn as_list(&self) -> Option<&[SExpr]> {
        match self {
            SExpr::List(v) => Some(v.as_slice()),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArgKind {
    Number,
    Bytes(String),
    BytesConst(usize),
    Out(String),
    Fixed(String),
    Inout(String),
    ValArray { len_name: String, chunk: u64, elem: u64 },
}

#[derive(Clone, Debug)]
pub struct FnArg {
    pub name: String,
    pub kind: ArgKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackScale {
    pub linear: bool,
    pub step: i64,
    pub arg: String,
    pub sub: i64,
    pub div: i64,
}

/// Half-open range on the entire result register. No `hi` means 2^64.
#[derive(Clone, Copy, Debug, Default)]
pub struct ResultRange {
    pub lo: u64,
    pub hi: Option<u64>,
}

#[derive(Clone, Debug, Default)]
pub struct FnDecl {
    pub name: String,
    pub machine: String,
    pub instrs: HashMap<u64, (u64, Option<String>, String)>,
    pub args: Vec<FnArg>,
    pub requires: Vec<SExpr>,
    pub below: Vec<(String, Int)>,
    pub mbounds: Vec<(String, i64, Int)>,
    pub reg_bounds: Vec<(String, usize, usize, Int)>,
    pub lanes: Vec<(String, String)>,
    pub atleast: Vec<(String, Int)>,
    pub aligns: Vec<(String, Int)>,
    pub disjoint: Vec<(String, String, Int)>,
    pub linpre: Vec<(Int, Vec<(String, Int)>)>,
    pub returns: Option<SExpr>,
    pub ret_range: ResultRange,
    pub out_bounds: Vec<(String, usize, usize, Int)>,
    pub result: Option<String>,
    pub ensures: Vec<(String, SExpr, SExpr, SExpr)>,
    pub ensuresw: Vec<(String, Option<(usize, usize)>, SExpr)>,
    pub valspecs: Vec<(String, String, SExpr)>,
    pub needs: Vec<String>,
    pub needsif: Vec<(String, String, i64)>,
    pub stack: i64,
    pub scale: Option<StackScale>,
    pub decreases: Option<String>,
    pub hidden: HashSet<String>,
    pub trace_exprs: Vec<SExpr>,
    pub result_dep: Option<Vec<String>>,
    pub argregs: Option<Vec<String>>,
    pub keeps: Option<Vec<String>>,
    pub retreg: Option<String>,
    pub keeps_vec: Option<Vec<String>>,
    pub piece: Option<usize>,
}

impl FnDecl {
    /// Does scalar parameter `name` name the length of a declared region (`a: name bytes` or `valArray`)?
    pub fn is_region_len(&self, name: &str) -> bool {
        self.args.iter().any(|a| match &a.kind {
            ArgKind::Bytes(l) | ArgKind::ValArray { len_name: l, .. } => l == name,
            _ => false,
        })
    }
}

#[derive(Clone, Debug)]
pub struct DefDecl {
    pub params: Vec<String>,
    pub body: SExpr,
}

#[derive(Clone, Debug)]
pub struct Statement {
    pub fns: Vec<FnDecl>,
    pub defs: HashMap<String, DefDecl>,
    pub pieces: Vec<(u64, Vec<u8>)>,
}

#[derive(Clone, Debug)]
pub struct PlaceWrote {
    pub run_name: String,
    pub lo_expr: SExpr,
    pub f_name: String,
    pub arg_exprs: Vec<SExpr>,
    pub from_start: bool,
}

#[derive(Clone, Debug)]
pub struct PlaceLane {
    pub vregs: Vec<usize>,
    pub x_var: String,
    pub f_name: String,
    pub arg_exprs: Vec<SExpr>,
}

#[derive(Clone, Debug)]
pub struct PlaceCell {
    pub offset: i64,
    pub var: String,
    pub expr: SExpr,
}

#[derive(Clone, Debug, Default)]
pub struct Place {
    pub pc: u64,
    pub names: Vec<(String, String)>,
    pub frame_vars: Vec<(String, i64)>,
    pub frame_keep: HashSet<i64>,
    pub frame_drop: HashSet<i64>,
    pub drop_wrote: bool,
    pub keep_vec: Vec<usize>,
    pub facts: Vec<SExpr>,
    pub keep: HashSet<String>,
    pub marked: HashSet<String>,
    pub marked_result: HashSet<String>,
    pub marked_frame: HashSet<i64>,
    pub marked_frame_result: HashSet<i64>,
    pub decreases: Option<SExpr>,
    pub wrote: Option<PlaceWrote>,
    pub lanes: Vec<PlaceLane>,
    pub cells: Vec<PlaceCell>,
    pub is_join: bool,
}

impl Place {
    pub fn carries_output(&self) -> bool {
        self.wrote.is_none()
    }
    pub fn has_frame_off(&self, o: i64) -> bool {
        self.frame_vars.iter().any(|(_, off)| *off == o)
    }
    pub fn is_dropped_frame(&self, o: i64) -> bool {
        (self.has_frame_off(o) && !self.frame_keep.contains(&o)) || self.frame_drop.contains(&o)
    }
    pub fn is_dropped_frame_run(&self, off: i64, len: usize) -> bool {
        let end = (off as i128) + (len as i128);
        let overlaps = |o: i64| (off as i128) < (o as i128) + 8 && (o as i128) < end;
        self.frame_vars
            .iter()
            .any(|(_, o)| !self.frame_keep.contains(o) && overlaps(*o))
            || self.frame_drop.iter().any(|&o| overlaps(o))
    }
    pub fn gen_frame_vars(&self) -> Vec<i64> {
        self.frame_vars
            .iter()
            .filter(|(_, o)| !self.frame_keep.contains(o))
            .map(|(_, o)| *o)
            .collect()
    }
}

#[derive(Clone, Debug)]
pub struct CheckBlock {
    pub names: Vec<(String, String)>,
    pub frame_vars: Vec<(String, i64)>,
    pub facts: Vec<SExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofItem {
    Tag(String, usize),
    Know(Row),
    Clear(u64, String, SExpr),
    RefuteRows(Vec<Row>, Vec<RefuteStep>),
}

#[derive(Clone, Debug)]
pub struct ProofSection {
    pub places: HashMap<u64, Place>,
    pub checks: HashMap<u64, Vec<CheckBlock>>,
    pub items: Vec<ProofItem>,
}

pub struct ProofStream<'a> {
    items: &'a [ProofItem],
    pub pos: usize,
}

impl<'a> ProofStream<'a> {
    pub fn new(items: &'a [ProofItem]) -> Self {
        Self { items, pos: 0 }
    }
    pub fn pop(&mut self) -> Result<&'a ProofItem, String> {
        let it = self.items.get(self.pos).ok_or_else(|| "proof ended early".to_string())?;
        self.pos += 1;
        Ok(it)
    }
    pub fn peek(&self) -> Option<&'a ProofItem> {
        self.items.get(self.pos)
    }
    pub fn finished(&self) -> bool {
        self.pos >= self.items.len()
    }
    pub fn pop_tag(&mut self) -> Result<(&'a str, usize), String> {
        match self.pop()? {
            ProofItem::Tag(tag, arg) => Ok((tag.as_str(), *arg)),
            other => Err(format!("expected tag proof item, got {other:?}")),
        }
    }
}

// ---------------------------------------------------------------------------
// Shared Chumsky primitives
// ---------------------------------------------------------------------------

type ParseErr<'src> = extra::Err<Rich<'src, char>>;

pub(crate) fn format_errs(context: &str, text: &str, errs: Vec<Rich<'_, char>>) -> String {
    let msg = errs
        .into_iter()
        .map(|e| format!("{e} at {:?}", e.span()))
        .collect::<Vec<_>>()
        .join("; ");
    format!("{context} `{text}`: {msg}")
}

// str::lines consumes LF or CRLF, not a CR at EOF. Check the entire
// record before trimming, including identifiers and nested expressions.
fn record<'a>(raw: &'a str, kind: &str, n: usize) -> Result<&'a str, String> {
    if raw.chars().any(|c| matches!(c as u32,
        0..=31 | 127..=160 | 0x1680 | 0x2000..=0x200a | 0x2028 | 0x2029 | 0x202f | 0x205f | 0x3000
    )) {
        return Err(format!("{kind} line {n}: use ASCII spaces in a record and LF or CRLF between records"));
    }
    Ok(raw.trim_matches(' '))
}

fn ws1<'src>() -> impl Parser<'src, &'src str, (), ParseErr<'src>> + Clone {
    just(' ').repeated().at_least(1).ignored()
}

fn ws0<'src>() -> impl Parser<'src, &'src str, (), ParseErr<'src>> + Clone {
    just(' ').repeated().ignored()
}

/// A non-whitespace token (for statement/proof keywords, register names, identifiers).
fn word<'src>() -> impl Parser<'src, &'src str, String, ParseErr<'src>> + Clone {
    any()
        .filter(|c: &char| *c != ' ')
        .repeated()
        .at_least(1)
        .to_slice()
        .map(|s: &str| s.to_string())
}

/// An S-expression atom (no whitespace, no `(` or `)`).
fn sexpr_atom<'src>() -> impl Parser<'src, &'src str, String, ParseErr<'src>> + Clone {
    any()
        .filter(|c: &char| *c != ' ' && *c != '(' && *c != ')')
        .repeated()
        .at_least(1)
        .to_slice()
        .map(|s: &str| s.to_string())
}

fn sexpr_parser<'src>() -> impl Parser<'src, &'src str, SExpr, ParseErr<'src>> + Clone {
    let ws = ws0();
    recursive(move |expr| {
        let list = expr
            .padded_by(ws.clone())
            .repeated()
            .collect::<Vec<_>>()
            .delimited_by(just('('), just(')'))
            .map(SExpr::List);
        let atom = sexpr_atom().map(SExpr::Atom);
        choice((list, atom))
    })
}

fn uint_tok<'src, T>() -> impl Parser<'src, &'src str, T, ParseErr<'src>> + Clone
where
    T: std::str::FromStr,
    T::Err: std::fmt::Display,
{
    word().try_map(|s, span| {
        if !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Rich::custom(span, format!("expected unsigned integer, got `{s}`")));
        }
        s.parse::<T>()
            .map_err(|e| Rich::custom(span, format!("bad integer `{s}`: {e}")))
    })
}

fn u64_tok<'src>() -> impl Parser<'src, &'src str, u64, ParseErr<'src>> + Clone {
    uint_tok::<u64>()
}

fn usize_tok<'src>() -> impl Parser<'src, &'src str, usize, ParseErr<'src>> + Clone {
    uint_tok::<usize>()
}

fn i64_tok<'src>() -> impl Parser<'src, &'src str, i64, ParseErr<'src>> + Clone {
    word().try_map(|s, span| {
        let digits = s.strip_prefix('-').unwrap_or(&s);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Rich::custom(span, format!("expected signed integer, got `{s}`")));
        }
        s.parse::<i64>()
            .map_err(|e| Rich::custom(span, format!("bad i64 `{s}`: {e}")))
    })
}

fn bigint_tok<'src>() -> impl Parser<'src, &'src str, Int, ParseErr<'src>> + Clone {
    word().try_map(|s, span| parse_int(&s).map_err(|e| Rich::custom(span, e)))
}

fn hex_bytes_tok<'src>() -> impl Parser<'src, &'src str, Vec<u8>, ParseErr<'src>> + Clone {
    word().try_map(|s, span| parse_hex_bytes(&s).map_err(|e| Rich::custom(span, e)))
}

fn kw<'src>(lit: &'static str) -> impl Parser<'src, &'src str, (), ParseErr<'src>> + Clone {
    just(lit)
        .then(any().filter(|c: &char| *c != ' ').not().rewind())
        .ignored()
}

pub fn parse_sexpr(text: &str) -> Result<SExpr, String> {
    sexpr_parser()
        .padded_by(ws0())
        .then_ignore(end())
        .parse(text)
        .into_result()
        .map_err(|errs| format_errs("cannot read s-expression", text, errs))
}

fn parse_hex_bytes(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.is_ascii() {
        return Err(format!("non-ASCII character in hex data: `{hex}`"));
    }
    if hex.len() % 2 != 0 {
        return Err(format!("odd-length hex data: `{hex}`"));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let bs = hex.as_bytes();
    for pair in bs.chunks_exact(2) {
        let s = std::str::from_utf8(pair).map_err(|_| format!("invalid hex data: `{hex}`"))?;
        let v = u8::from_str_radix(s, 16).map_err(|e| format!("bad hex byte `{s}`: {e}"))?;
        out.push(v);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Statement record parser
// ---------------------------------------------------------------------------

enum StmtRecord {
    Fn(String),
    Piece(u64, Vec<u8>),
    Def(String, Vec<String>, SExpr),
    Machine(String),
    Data(usize),
    Instr(u64, u64, Option<String>, String),
    Arg(FnArg),
    Valspec(String, String, SExpr),
    Ensures(String, SExpr, SExpr, SExpr),
    EnsuresW(String, Option<(usize, usize)>, SExpr),
    Needs(String),
    NeedsIf(String, String, i64),
    Requires(SExpr),
    Below(String, Int),
    RetBelow(u64),
    RetFrom(u64),
    OutBelow(String, usize, usize, Int),
    RBelow(String, usize, usize, Int),
    MBelow(String, i64, Int),
    Lanes(String, String),
    AtLeast(String, Int),
    Align(String, Int),
    Disjoint(String, String, Int),
    LinPre(Int, Vec<(String, Int)>),
    Returns(SExpr),
    ResultName(String),
    Stack(i64),
    Scale(StackScale),
    FnDecreases(String),
    Hidden(Vec<String>),
    TraceExpr(SExpr),
    ResultDep(Vec<String>),
    ArgRegs(Vec<String>),
    Keeps(Vec<String>),
    RetReg(String),
    KeepsVec(Vec<String>),
}

fn stmt_line_parser<'src>() -> impl Parser<'src, &'src str, StmtRecord, ParseErr<'src>> {
    let s1 = ws1();
    let w = word();
    let sx = sexpr_parser();
    let u64p = u64_tok();
    let usp = usize_tok();
    let i64p = i64_tok();
    let bi = bigint_tok();

    let fn_rec = kw("fn")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .map(StmtRecord::Fn);

    let piece_rec = kw("piece")
        .ignore_then(s1.clone())
        .ignore_then(u64p.clone())
        .then(s1.clone().ignore_then(hex_bytes_tok()).or_not())
        .map(|(al, bs)| StmtRecord::Piece(al, bs.unwrap_or_default()));

    let non_eq_word = w.clone().filter(|s| s != "=");
    let def_rec = kw("def")
        .ignore_then(s1.clone())
        .ignore_then(non_eq_word.clone())
        .then(s1.clone().ignore_then(non_eq_word).repeated().collect::<Vec<_>>())
        .then_ignore(s1.clone())
        .then_ignore(kw("="))
        .then_ignore(s1.clone())
        .then(sx.clone())
        .map(|((nm, params), body)| StmtRecord::Def(nm, params, body));

    let machine_rec = kw("machine")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .map(StmtRecord::Machine);

    let data_rec = kw("data")
        .ignore_then(s1.clone())
        .ignore_then(usp.clone())
        .map(StmtRecord::Data);

    let instr_rec = kw("i")
        .ignore_then(s1.clone())
        .ignore_then(u64p.clone())
        .then_ignore(s1.clone())
        .then(u64p.clone())
        .then_ignore(s1.clone())
        .then(w.clone().separated_by(s1.clone()).at_least(1).collect::<Vec<_>>())
        .try_map(|((pc, nxt), ws), span| {
            if let Some(feat) = ws[0].strip_prefix("needs=") {
                if feat.is_empty() || ws.len() < 2 {
                    return Err(Rich::custom(span, "malformed `needs=` on instruction line"));
                }
                Ok(StmtRecord::Instr(pc, nxt, Some(feat.to_string()), ws[1..].join(" ")))
            } else {
                Ok(StmtRecord::Instr(pc, nxt, None, ws.join(" ")))
            }
        });

    let arg_kind = choice((
        kw("number").to(ArgKind::Number),
        kw("bytes")
            .ignore_then(s1.clone())
            .ignore_then(w.clone())
            .try_map(|tok: String, span| {
                if !tok.is_empty() && tok.bytes().all(|b| b.is_ascii_digit()) {
                    tok.parse::<usize>()
                        .map(ArgKind::BytesConst)
                        .map_err(|_| Rich::custom(span, "bytes constant length out of range"))
                } else {
                    Ok(ArgKind::Bytes(tok))
                }
            }),
        kw("out").ignore_then(s1.clone()).ignore_then(w.clone()).map(ArgKind::Out),
        kw("fixed").ignore_then(s1.clone()).ignore_then(w.clone()).map(ArgKind::Fixed),
        kw("inout").ignore_then(s1.clone()).ignore_then(w.clone()).map(ArgKind::Inout),
        kw("valarray")
            .ignore_then(s1.clone())
            .ignore_then(w.clone())
            .then_ignore(s1.clone())
            .then(u64p.clone())
            .then_ignore(s1.clone())
            .then(u64p.clone())
            .try_map(|((len_name, chunk), elem), span| {
                if chunk == 0 || elem == 0 || (elem % 4) != 0 {
                    return Err(Rich::custom(span, "malformed valarray arg"));
                }
                Ok(ArgKind::ValArray { len_name, chunk, elem })
            }),
    ));
    let arg_rec = kw("arg")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(arg_kind)
        .map(|(name, kind)| StmtRecord::Arg(FnArg { name, kind }));

    let valspec_rec = kw("valspec")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .map(|((a, b), e)| StmtRecord::Valspec(a, b, e));

    let ensures_rec = kw("ensures")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .map(|(((run, e0), e1), e2)| StmtRecord::Ensures(run, e0, e1, e2));

    let ensuresw_with_part = usp
        .clone()
        .then_ignore(s1.clone())
        .then(usp.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .map(|((a, b), e)| (Some((a, b)), e));
    let ensuresw_plain = sx.clone().map(|e| (None, e));
    let ensuresw_rec = kw("ensuresw")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(choice((ensuresw_with_part, ensuresw_plain)))
        .map(|(run, (part, ex))| StmtRecord::EnsuresW(run, part, ex));

    let needs_rec = kw("needs")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .map(StmtRecord::Needs);

    let needsif_rec = kw("needsif")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(i64p.clone())
        .map(|((a, b), v)| StmtRecord::NeedsIf(a, b, v));

    let requires_rec = kw("requires")
        .ignore_then(s1.clone())
        .ignore_then(sx.clone())
        .map(StmtRecord::Requires);

    let below_rec = kw("below")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .try_map(|(a, b), span| {
            if b.is_negative() {
                return Err(Rich::custom(span, "below bound must be non-negative"));
            }
            Ok(StmtRecord::Below(a, b))
        });

    let endpoint = s1.clone().ignore_then(w.clone()).try_map(|word, span| {
        let n = word.parse::<u64>().map_err(|_| Rich::custom(span, "invalid result bound"))?;
        if n == 0 || n.to_string() != word {
            return Err(Rich::custom(span, "expected a positive decimal result bound"));
        }
        Ok(n)
    });
    let result_bound = choice((
        kw("retbelow").ignore_then(endpoint.clone()).map(StmtRecord::RetBelow),
        kw("retfrom").ignore_then(endpoint).map(StmtRecord::RetFrom),
    ));

    let outbelow_rec = kw("outbelow")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(u64p.clone())
        .then_ignore(s1.clone())
        .then(u64p.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .try_map(|(((nm, off), sz), bnd), span| {
            let off_u = usize::try_from(off).map_err(|_| Rich::custom(span, "outbelow offset overflow"))?;
            let sz_u = usize::try_from(sz).map_err(|_| Rich::custom(span, "outbelow width overflow"))?;
            if !matches!(sz_u, 1 | 2 | 4 | 8) || !bnd.is_positive() || off_u.checked_add(sz_u).is_none() {
                return Err(Rich::custom(span, "invalid outbelow width, offset, or bound"));
            }
            Ok(StmtRecord::OutBelow(nm, off_u, sz_u, bnd))
        });

    let rbelow_rec = kw("rbelow")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(u64p.clone())
        .then_ignore(s1.clone())
        .then(u64p.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .try_map(|(((nm, off), sz), bnd), span| {
            let off_u = usize::try_from(off).map_err(|_| Rich::custom(span, "rbelow offset overflow"))?;
            let sz_u = usize::try_from(sz).map_err(|_| Rich::custom(span, "rbelow width overflow"))?;
            if !matches!(sz_u, 1 | 2 | 4 | 8) || !bnd.is_positive() || off_u.checked_add(sz_u).is_none() {
                return Err(Rich::custom(span, "invalid rbelow width, offset, or bound"));
            }
            Ok(StmtRecord::RBelow(nm, off_u, sz_u, bnd))
        });

    let mbelow_rec = kw("mbelow")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(i64p.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .try_map(|((nm, off), bnd), span| {
            if off < 0 || bnd.is_negative() {
                return Err(Rich::custom(span, "mbelow offset and bound must be non-negative"));
            }
            Ok(StmtRecord::MBelow(nm, off, bnd))
        });

    let lanes_rec = kw("lanes")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(w.clone())
        .map(|(a, b)| StmtRecord::Lanes(a, b));

    let atleast_rec = kw("atleast")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .map(|(a, b)| StmtRecord::AtLeast(a, b));

    let align_rec = kw("align")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .try_map(|(nm, al), span| {
            if !al.is_positive() {
                return Err(Rich::custom(span, "align must be positive"));
            }
            Ok(StmtRecord::Align(nm, al))
        });

    let disjoint_rec = kw("disjoint")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .try_map(|((a, b), ln), span| {
            if !ln.is_positive() {
                return Err(Rich::custom(span, "disjoint length must be positive"));
            }
            Ok(StmtRecord::Disjoint(a, b, ln))
        });

    let linpre_pair = s1.clone().ignore_then(w.clone()).then_ignore(s1.clone()).then(bi.clone());
    let linpre_rec = kw("linpre")
        .ignore_then(s1.clone())
        .ignore_then(bi.clone())
        .then(linpre_pair.repeated().collect::<Vec<_>>())
        .map(|(k, terms)| StmtRecord::LinPre(k, terms));

    let returns_rec = kw("returns")
        .ignore_then(s1.clone())
        .ignore_then(sx.clone())
        .map(StmtRecord::Returns);

    let result_rec = kw("result")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .map(StmtRecord::ResultName);

    let stack_rec = kw("stack")
        .ignore_then(s1.clone())
        .ignore_then(i64p.clone())
        .try_map(|s, span| {
            if s < 0 {
                return Err(Rich::custom(span, "stack budget must be non-negative"));
            }
            Ok(StmtRecord::Stack(s))
        });

    let scale_rec = choice((kw("stacklin").to(true), kw("stackbits").to(false)))
        .then_ignore(s1.clone())
        .then(i64p.clone())
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(i64p.clone())
        .then_ignore(s1.clone())
        .then(i64p.clone())
        .try_map(|((((linear, step), arg), sub), div), span| {
            if step < 0 || sub < 0 || div <= 0 {
                return Err(Rich::custom(span, "stack scale step/sub must be non-negative and divisor positive"));
            }
            Ok(StmtRecord::Scale(StackScale { linear, step, arg, sub, div }))
        });

    let fndec_rec = kw("fndecreases")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .map(StmtRecord::FnDecreases);

    let opt_words = s1.clone().ignore_then(w.clone()).repeated().collect::<Vec<_>>();
    let hidden_rec = kw("hidden").ignore_then(opt_words.clone()).map(StmtRecord::Hidden);
    let traceexpr_rec = kw("traceexpr")
        .ignore_then(s1.clone())
        .ignore_then(sx)
        .map(StmtRecord::TraceExpr);
    let resultdep_rec = kw("resultdep").ignore_then(opt_words.clone()).map(StmtRecord::ResultDep);
    let argregs_rec = kw("argregs").ignore_then(opt_words.clone()).map(StmtRecord::ArgRegs);
    let keeps_rec = kw("keeps").ignore_then(opt_words.clone()).map(StmtRecord::Keeps);
    let retreg_rec = kw("retreg")
        .ignore_then(s1)
        .ignore_then(w)
        .map(StmtRecord::RetReg);
    let keepsvec_rec = choice((kw("keeps_vec"), kw("keepsvec")))
        .ignore_then(opt_words)
        .map(StmtRecord::KeepsVec);

    choice(vec![
        fn_rec.boxed(),
        piece_rec.boxed(),
        def_rec.boxed(),
        machine_rec.boxed(),
        data_rec.boxed(),
        instr_rec.boxed(),
        arg_rec.boxed(),
        valspec_rec.boxed(),
        ensures_rec.boxed(),
        ensuresw_rec.boxed(),
        needs_rec.boxed(),
        needsif_rec.boxed(),
        requires_rec.boxed(),
        below_rec.boxed(),
        result_bound.boxed(),
        outbelow_rec.boxed(),
        rbelow_rec.boxed(),
        mbelow_rec.boxed(),
        lanes_rec.boxed(),
        atleast_rec.boxed(),
        align_rec.boxed(),
        disjoint_rec.boxed(),
        linpre_rec.boxed(),
        returns_rec.boxed(),
        result_rec.boxed(),
        stack_rec.boxed(),
        scale_rec.boxed(),
        fndec_rec.boxed(),
        hidden_rec.boxed(),
        traceexpr_rec.boxed(),
        resultdep_rec.boxed(),
        argregs_rec.boxed(),
        keeps_rec.boxed(),
        retreg_rec.boxed(),
        keepsvec_rec.boxed(),
    ])
    .padded_by(ws0())
    .then_ignore(end())
}

pub fn parse_statement_str(text: &str) -> Result<Statement, String> {
    let line_parser = stmt_line_parser();
    let mut fns: Vec<FnDecl> = Vec::new();
    let mut has_stack = false;
    let mut defs: HashMap<String, DefDecl> = HashMap::new();
    let mut pieces: Vec<(u64, Vec<u8>)> = Vec::new();

    for (line_no, raw) in text.lines().enumerate() {
        let line = record(raw, "statement", line_no + 1)?;
        if line.is_empty() {
            continue;
        }
        let rec = line_parser
            .parse(line)
            .into_result()
            .map_err(|errs| format_errs(&format!("statement line {}", line_no + 1), line, errs))?;
        match rec {
            StmtRecord::Fn(name) => {
                has_stack = false;
                fns.push(FnDecl {
                    name,
                    machine: "x86-64".to_string(),
                    ..Default::default()
                });
            }
            StmtRecord::Piece(al, bytes) => pieces.push((al, bytes)),
            StmtRecord::Def(name, params, body) => {
                if defs.contains_key(&name) {
                    return Err(format!("duplicate definition `{name}`: {line}"));
                }
                defs.insert(name, DefDecl { params, body });
            }
            other => {
                let cur = fns
                    .last_mut()
                    .ok_or_else(|| format!("statement line {} before `fn`: {line}", line_no + 1))?;
                match other {
                    StmtRecord::Machine(m) => {
                        if m != "x86-64" && m != "arm64" {
                            return Err(format!("unknown machine `{m}` (expected `x86-64` or `arm64`): {line}"));
                        }
                        if !cur.instrs.is_empty() || !cur.args.is_empty() {
                            return Err(format!("`machine` after instructions or arguments: {line}"));
                        }
                        cur.machine = m;
                    }
                    StmtRecord::Data(k) => {
                        if !cur.instrs.is_empty() {
                            return Err(format!("`data` after an instruction of the function: {line}"));
                        }
                        if k >= pieces.len() {
                            return Err(format!("no read-only data of number {k} stands before: {line}"));
                        }
                        cur.piece = Some(k);
                    }
                    StmtRecord::Instr(pc, nxt, need, ins) => {
                        if cur.instrs.contains_key(&pc) {
                            return Err(format!("duplicate instruction at pc {pc}: {line}"));
                        }
                        cur.instrs.insert(pc, (nxt, need, ins));
                    }
                    StmtRecord::Arg(a) => cur.args.push(a),
                    StmtRecord::Valspec(a, b, e) => cur.valspecs.push((a, b, e)),
                    StmtRecord::Ensures(r, e0, e1, e2) => cur.ensures.push((r, e0, e1, e2)),
                    StmtRecord::EnsuresW(r, part, e) => cur.ensuresw.push((r, part, e)),
                    StmtRecord::Needs(n) => cur.needs.push(n),
                    StmtRecord::NeedsIf(a, b, v) => cur.needsif.push((a, b, v)),
                    StmtRecord::Requires(e) => cur.requires.push(e),
                    StmtRecord::Below(a, b) => cur.below.push((a, b)),
                    StmtRecord::RetBelow(hi) => {
                        if (cur.returns.is_none() && cur.result.is_none()) || cur.ret_range.hi.is_some() || cur.ret_range.lo != 0 {
                            return Err(format!("invalid result interval: {line}"));
                        }
                        cur.ret_range.hi = Some(hi);
                    }
                    StmtRecord::RetFrom(lo) => {
                        if (cur.returns.is_none() && cur.result.is_none()) || cur.ret_range.lo != 0 || cur.ret_range.hi.is_some_and(|hi| lo >= hi) {
                            return Err(format!("invalid result interval: {line}"));
                        }
                        cur.ret_range.lo = lo;
                    }
                    StmtRecord::OutBelow(nm, off, sz, bnd) => cur.out_bounds.push((nm, off, sz, bnd)),
                    StmtRecord::RBelow(nm, off, sz, bnd) => cur.reg_bounds.push((nm, off, sz, bnd)),
                    StmtRecord::MBelow(nm, off, bnd) => cur.mbounds.push((nm, off, bnd)),
                    StmtRecord::Lanes(a, b) => cur.lanes.push((a, b)),
                    StmtRecord::AtLeast(a, b) => cur.atleast.push((a, b)),
                    StmtRecord::Align(a, b) => cur.aligns.push((a, b)),
                    StmtRecord::Disjoint(a, b, ln) => cur.disjoint.push((a, b, ln)),
                    StmtRecord::LinPre(k, terms) => cur.linpre.push((k, terms)),
                    StmtRecord::Returns(_) | StmtRecord::ResultName(_) if cur.returns.is_some() || cur.result.is_some() => {
                        return Err(format!("duplicate result: {line}"));
                    }
                    StmtRecord::Returns(e) => cur.returns = Some(e),
                    StmtRecord::ResultName(n) => cur.result = Some(n),
                    StmtRecord::Stack(s) => {
                        if has_stack {
                            return Err(format!("duplicate stack base: {line}"));
                        }
                        cur.stack = s;
                        has_stack = true;
                    }
                    StmtRecord::Scale(ss) => {
                        if cur.scale.replace(ss).is_some() {
                            return Err(format!("duplicate stack term: {line}"));
                        }
                    }
                    StmtRecord::FnDecreases(d) => {
                        if cur.decreases.replace(d).is_some() {
                            return Err(format!("duplicate measure: {line}"));
                        }
                    }
                    StmtRecord::Hidden(hs) => {
                        for h in hs {
                            cur.hidden.insert(h);
                        }
                    }
                    StmtRecord::TraceExpr(e) => cur.trace_exprs.push(e),
                    StmtRecord::ResultDep(ds) => cur.result_dep = Some(ds),
                    StmtRecord::ArgRegs(rs) => cur.argregs = Some(rs),
                    StmtRecord::Keeps(ks) => cur.keeps = Some(ks),
                    StmtRecord::RetReg(r) => cur.retreg = Some(r),
                    StmtRecord::KeepsVec(kv) => cur.keeps_vec = Some(kv),
                    StmtRecord::Fn(_) | StmtRecord::Piece(_, _) | StmtRecord::Def(_, _, _) => unreachable!(),
                }
            }
        }
    }

    Ok(Statement { fns, defs, pieces })
}

pub fn parse_statement(path: &Path) -> Result<Statement, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    parse_statement_str(&text)
}

// ---------------------------------------------------------------------------
// Proof record parser
// ---------------------------------------------------------------------------

enum ProofRecord {
    For(String),
    Place { pc: u64, is_join: bool },
    Check(u64),
    Name(String, String),
    Slot(String, i64),
    Fact(SExpr),
    Keep(Vec<String>),
    KeepSlot(Vec<i64>),
    DropSlot(Vec<i64>),
    DropWrote,
    KeepVec(Vec<usize>),
    Marked(Vec<String>),
    MarkedResult(Vec<String>),
    MarkedFrame(Vec<i64>),
    MarkedFrameResult(Vec<i64>),
    Decreases(SExpr),
    Lane(PlaceLane),
    Cell(PlaceCell),
    Wrote(PlaceWrote),
    Tag(String, usize),
    Know(Row),
    Clear(u64, String, SExpr),
    RefuteR(Int, Vec<Int>),
    Step(RefuteStep),
    EndRefute,
}

fn proof_line_parser<'src>() -> impl Parser<'src, &'src str, ProofRecord, ParseErr<'src>> {
    let s1 = ws1();
    let w = word();
    let sx = sexpr_parser();
    let u64p = u64_tok();
    let usp = usize_tok();
    let i64p = i64_tok();
    let bi = bigint_tok();

    let for_rec = kw("for").ignore_then(s1.clone()).ignore_then(w.clone()).map(ProofRecord::For);
    let place_rec = kw("place")
        .ignore_then(s1.clone())
        .ignore_then(u64p.clone())
        .map(|pc| ProofRecord::Place { pc, is_join: false });
    let join_rec = kw("join")
        .ignore_then(s1.clone())
        .ignore_then(u64p.clone())
        .map(|pc| ProofRecord::Place { pc, is_join: true });
    let check_rec = kw("check").ignore_then(s1.clone()).ignore_then(u64p.clone()).map(ProofRecord::Check);
    let name_rec = kw("name")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(w.clone())
        .map(|(a, b)| ProofRecord::Name(a, b));
    let slot_rec = kw("slot")
        .ignore_then(s1.clone())
        .ignore_then(w.clone())
        .then_ignore(s1.clone())
        .then(i64p.clone())
        .map(|(a, o)| ProofRecord::Slot(a, o));
    let fact_rec = kw("fact").ignore_then(s1.clone()).ignore_then(sx.clone()).map(ProofRecord::Fact);

    let opt_words = s1.clone().ignore_then(w.clone()).repeated().collect::<Vec<_>>();
    let opt_i64s = s1.clone().ignore_then(i64p.clone()).repeated().collect::<Vec<_>>();
    let keep_slot_rec = kw("keep_slot").ignore_then(opt_i64s.clone()).map(ProofRecord::KeepSlot);
    let drop_slot_rec = kw("drop_slot").ignore_then(opt_i64s.clone()).map(ProofRecord::DropSlot);
    let drop_wrote_rec = kw("drop_wrote").map(|_| ProofRecord::DropWrote);
    let keep_vec_rec = kw("keep_vec")
        .ignore_then(opt_words.clone())
        .try_map(|vr_names, span| {
            let mut vregs = Vec::with_capacity(vr_names.len());
            for vr_nm in vr_names {
                let vr_i = vec_reg_index(&vr_nm)
                    .ok_or_else(|| Rich::custom(span, format!("invalid vector register `{vr_nm}` in `keep_vec`")))?;
                vregs.push(vr_i);
            }
            Ok(ProofRecord::KeepVec(vregs))
        });
    let keep_rec = kw("keep").ignore_then(opt_words.clone()).map(ProofRecord::Keep);
    let marked_frame_res_rec = kw("marked_frame_result")
        .ignore_then(opt_i64s.clone())
        .map(ProofRecord::MarkedFrameResult);
    let marked_frame_rec = kw("marked_frame").ignore_then(opt_i64s).map(ProofRecord::MarkedFrame);
    let marked_res_rec = kw("marked_result").ignore_then(opt_words.clone()).map(ProofRecord::MarkedResult);
    let marked_rec = kw("marked").ignore_then(opt_words).map(ProofRecord::Marked);
    let dec_rec = kw("decreases")
        .ignore_then(s1.clone())
        .ignore_then(sx.clone())
        .map(ProofRecord::Decreases);

    let non_eq_word = w.clone().filter(|s| s != "=");
    let lane_rec = kw("lane")
        .ignore_then(s1.clone())
        .ignore_then(non_eq_word.clone())
        .then(s1.clone().ignore_then(non_eq_word).repeated().at_least(1).collect::<Vec<_>>())
        .then_ignore(s1.clone())
        .then_ignore(kw("="))
        .then_ignore(s1.clone())
        .then(sx.clone())
        .try_map(|((x_var, vr_names), call_ex), span| {
            let mut vregs = Vec::with_capacity(vr_names.len());
            for vr_nm in vr_names {
                let vr_i = vec_reg_index(&vr_nm)
                    .ok_or_else(|| Rich::custom(span, format!("invalid vector register `{vr_nm}` in `lane`")))?;
                vregs.push(vr_i);
            }
            match call_ex {
                SExpr::List(items) if items.len() >= 2 && items[0].as_atom() == Some("call") => {
                    let f_name = items[1]
                        .as_atom()
                        .ok_or_else(|| Rich::custom(span, "malformed `lane` call target"))?
                        .to_string();
                    Ok(ProofRecord::Lane(PlaceLane {
                        vregs,
                        x_var,
                        f_name,
                        arg_exprs: items[2..].to_vec(),
                    }))
                }
                _ => Err(Rich::custom(span, "malformed `lane` call expression")),
            }
        });

    let cell_rec = kw("cell")
        .ignore_then(s1.clone())
        .ignore_then(i64p)
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .map(|((offset, var), expr)| ProofRecord::Cell(PlaceCell { offset, var, expr }));

    let wrote_rec = choice((kw("wrote_pre").to(true), kw("wrote").to(false)))
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(sx.clone())
        .try_map(|((from_start, run_name), ex), span| match ex {
            SExpr::List(items) if items.len() == 3 && items[0].as_atom() == Some("index") => match &items[1] {
                SExpr::List(c_items) if c_items.len() >= 2 && c_items[0].as_atom() == Some("call") => {
                    let f_name = c_items[1]
                        .as_atom()
                        .ok_or_else(|| Rich::custom(span, "malformed `wrote` call target"))?
                        .to_string();
                    Ok(ProofRecord::Wrote(PlaceWrote {
                        run_name,
                        lo_expr: items[2].clone(),
                        f_name,
                        arg_exprs: c_items[2..].to_vec(),
                        from_start,
                    }))
                }
                _ => Err(Rich::custom(span, "malformed `wrote` inner call")),
            },
            _ => Err(Rich::custom(span, "malformed `wrote` expression")),
        });

    let clear_rec = kw("clear")
        .ignore_then(s1.clone())
        .ignore_then(u64p)
        .then_ignore(s1.clone())
        .then(w.clone())
        .then_ignore(s1.clone())
        .then(sx)
        .map(|((pc, reg), ex)| ProofRecord::Clear(pc, reg, ex));

    let tag_rec = kw("t")
        .ignore_then(s1.clone())
        .ignore_then(w)
        .then(s1.clone().ignore_then(usp.clone()).or_not())
        .map(|(tag, arg)| ProofRecord::Tag(tag, arg.unwrap_or(0)));

    let know_rec = kw("k")
        .ignore_then(s1.clone())
        .ignore_then(bi.clone())
        .then(s1.clone().ignore_then(bi.clone()).repeated().collect::<Vec<_>>())
        .map(|(c, v)| ProofRecord::Know(r_new(c, v)));

    let refute_r_rec = kw("r")
        .ignore_then(s1.clone())
        .ignore_then(bi.clone())
        .then(s1.clone().ignore_then(bi.clone()).repeated().collect::<Vec<_>>())
        .map(|(c, v)| ProofRecord::RefuteR(c, v));

    let step_rec = kw("s")
        .ignore_then(s1.clone())
        .ignore_then(usp.clone())
        .then_ignore(s1.clone())
        .then(bi.clone())
        .then_ignore(s1.clone())
        .then(usp)
        .then_ignore(s1.clone())
        .then(bi.clone())
        .then_ignore(s1)
        .then(bi)
        .map(|((((i, a), j), b), d)| ProofRecord::Step(RefuteStep { i, a, j, b, d }));

    let end_refute_rec = kw("q").map(|_| ProofRecord::EndRefute);

    choice(vec![
        for_rec.boxed(),
        place_rec.boxed(),
        join_rec.boxed(),
        check_rec.boxed(),
        name_rec.boxed(),
        slot_rec.boxed(),
        fact_rec.boxed(),
        keep_slot_rec.boxed(),
        drop_slot_rec.boxed(),
        drop_wrote_rec.boxed(),
        keep_vec_rec.boxed(),
        keep_rec.boxed(),
        marked_frame_res_rec.boxed(),
        marked_frame_rec.boxed(),
        marked_res_rec.boxed(),
        marked_rec.boxed(),
        dec_rec.boxed(),
        lane_rec.boxed(),
        cell_rec.boxed(),
        wrote_rec.boxed(),
        clear_rec.boxed(),
        tag_rec.boxed(),
        know_rec.boxed(),
        refute_r_rec.boxed(),
        step_rec.boxed(),
        end_refute_rec.boxed(),
    ])
    .padded_by(ws0())
    .then_ignore(end())
}

enum CurProofBlock {
    None,
    Place(u64),
    Check(u64, usize),
}

fn cur_place<'s>(
    sec: &'s mut ProofSection,
    blk: &CurProofBlock,
    kw: &str,
    line: &str,
) -> Result<&'s mut Place, String> {
    let CurProofBlock::Place(pc) = *blk else {
        return Err(format!("`{kw}` outside place: {line}"));
    };
    Ok(sec.places.get_mut(&pc).unwrap())
}

fn cur_names_slots<'s>(
    sec: &'s mut ProofSection,
    blk: &CurProofBlock,
    kw: &str,
    line: &str,
) -> Result<(&'static str, &'s mut Vec<(String, String)>, &'s mut Vec<(String, i64)>), String> {
    match *blk {
        CurProofBlock::Check(pc, idx) => {
            let c = &mut sec.checks.get_mut(&pc).unwrap()[idx];
            Ok(("check", &mut c.names, &mut c.frame_vars))
        }
        CurProofBlock::Place(pc) => {
            let p = sec.places.get_mut(&pc).unwrap();
            Ok(("place", &mut p.names, &mut p.frame_vars))
        }
        CurProofBlock::None => Err(format!("`{kw}` outside place/check: {line}")),
    }
}

pub fn parse_proof_str(text: &str) -> Result<HashMap<String, ProofSection>, String> {
    let line_parser = proof_line_parser();
    let mut proofs: HashMap<String, ProofSection> = HashMap::new();
    let mut cur_fn: Option<String> = None;
    let mut cur_blk = CurProofBlock::None;
    let mut rows = Vec::new();
    let mut steps = Vec::new();

    for (line_no, raw) in text.lines().enumerate() {
        let line = record(raw, "proof", line_no + 1)?;
        if line.is_empty() {
            continue;
        }
        let rec = line_parser
            .parse(line)
            .into_result()
            .map_err(|errs| format_errs(&format!("proof line {}", line_no + 1), line, errs))?;

        let is_arith_cont = matches!(rec, ProofRecord::RefuteR(..) | ProofRecord::Step(_) | ProofRecord::EndRefute);
        if !rows.is_empty() && !is_arith_cont {
            return Err(format!(
                "proof line {}: unclosed arithmetic proof before `{line}`",
                line_no + 1
            ));
        }

        if let ProofRecord::For(fn_nm) = rec {
            if proofs.contains_key(&fn_nm) {
                return Err(format!("proof line {}: duplicate `for {fn_nm}`", line_no + 1));
            }
            proofs.insert(
                fn_nm.clone(),
                ProofSection {
                    places: HashMap::new(),
                    checks: HashMap::new(),
                    items: Vec::new(),
                },
            );
            cur_fn = Some(fn_nm);
            cur_blk = CurProofBlock::None;
            continue;
        }

        let sec = cur_fn
            .as_deref()
            .and_then(|n| proofs.get_mut(n))
            .ok_or_else(|| format!("proof line {} before `for`: {line}", line_no + 1))?;

        match rec {
            ProofRecord::For(_) => unreachable!(),
            ProofRecord::Place { pc, is_join } => {
                if sec.places.contains_key(&pc) {
                    return Err(format!("proof line {}: duplicate place/join at pc {pc}", line_no + 1));
                }
                sec.places.insert(pc, Place { pc, is_join, ..Default::default() });
                cur_blk = CurProofBlock::Place(pc);
            }
            ProofRecord::Check(pc) => {
                let list = sec.checks.entry(pc).or_default();
                let idx = list.len();
                list.push(CheckBlock { names: Vec::new(), frame_vars: Vec::new(), facts: Vec::new() });
                cur_blk = CurProofBlock::Check(pc, idx);
            }
            // A place or a check gives a name once, and a register or a stack slot one name
            // (`Reader.lean:nameOnce`, `slotOnce`): so a name in a fact means one thing.
            ProofRecord::Name(a, b) => {
                let (what, names, slots) = cur_names_slots(sec, &cur_blk, "name", line)?;
                if names.iter().any(|(n, _)| *n == a) || slots.iter().any(|(n, _)| *n == a) {
                    return Err(format!("a {what} gives the name {a} twice: {line}"));
                }
                if names.iter().any(|(_, r)| *r == b) {
                    return Err(format!("a {what} gives register {b} two names: {line}"));
                }
                names.push((a, b));
            }
            ProofRecord::Slot(a, o) => {
                let (what, names, slots) = cur_names_slots(sec, &cur_blk, "slot", line)?;
                if names.iter().any(|(n, _)| *n == a) || slots.iter().any(|(n, _)| *n == a) {
                    return Err(format!("a {what} gives the name {a} twice: {line}"));
                }
                if slots.iter().any(|(_, x)| *x == o) {
                    return Err(format!("a {what} gives stack slot {o} two names: {line}"));
                }
                slots.push((a, o));
            }
            ProofRecord::Fact(ex) => match cur_blk {
                CurProofBlock::Check(pc, idx) => sec.checks.get_mut(&pc).unwrap()[idx].facts.push(ex),
                CurProofBlock::Place(pc) => sec.places.get_mut(&pc).unwrap().facts.push(ex),
                CurProofBlock::None => return Err(format!("`fact` outside place/check: {line}")),
            },
            ProofRecord::Keep(rs) => cur_place(sec, &cur_blk, "keep", line)?.keep.extend(rs),
            ProofRecord::KeepSlot(os) => cur_place(sec, &cur_blk, "keep_slot", line)?.frame_keep.extend(os),
            ProofRecord::DropSlot(os) => cur_place(sec, &cur_blk, "drop_slot", line)?.frame_drop.extend(os),
            ProofRecord::DropWrote => cur_place(sec, &cur_blk, "drop_wrote", line)?.drop_wrote = true,
            ProofRecord::KeepVec(vs) => cur_place(sec, &cur_blk, "keep_vec", line)?.keep_vec.extend(vs),
            ProofRecord::Marked(rs) => cur_place(sec, &cur_blk, "marked", line)?.marked.extend(rs),
            ProofRecord::MarkedResult(rs) => cur_place(sec, &cur_blk, "marked_result", line)?.marked_result.extend(rs),
            ProofRecord::MarkedFrame(os) => cur_place(sec, &cur_blk, "marked_frame", line)?.marked_frame.extend(os),
            ProofRecord::MarkedFrameResult(os) => cur_place(sec, &cur_blk, "marked_frame_result", line)?.marked_frame_result.extend(os),
            ProofRecord::Decreases(ex) => cur_place(sec, &cur_blk, "decreases", line)?.decreases = Some(ex),
            ProofRecord::Lane(ln) => cur_place(sec, &cur_blk, "lane", line)?.lanes.push(ln),
            ProofRecord::Cell(cl) => cur_place(sec, &cur_blk, "cell", line)?.cells.push(cl),
            ProofRecord::Wrote(wr) => cur_place(sec, &cur_blk, "wrote", line)?.wrote = Some(wr),
            ProofRecord::Tag(tag, arg) => {
                cur_blk = CurProofBlock::None;
                sec.items.push(ProofItem::Tag(tag, arg));
            }
            ProofRecord::Know(row) => {
                cur_blk = CurProofBlock::None;
                sec.items.push(ProofItem::Know(row));
            }
            ProofRecord::Clear(pc, reg, ex) => {
                cur_blk = CurProofBlock::None;
                sec.items.push(ProofItem::Clear(pc, reg, ex));
            }
            ProofRecord::RefuteR(c, v) => {
                cur_blk = CurProofBlock::None;
                if !steps.is_empty() {
                    return Err(format!("premise after arithmetic step: {line}"));
                }
                if v.last().is_some_and(Zero::is_zero) {
                    return Err(format!("trailing zero coefficient in arithmetic premise: {line}"));
                }
                rows.push(r_new(c, v));
            }
            ProofRecord::Step(step) => {
                if rows.is_empty() {
                    return Err(format!("arithmetic step without a premise: {line}"));
                }
                steps.push(step);
            }
            ProofRecord::EndRefute => {
                if rows.is_empty() {
                    return Err("arithmetic conclusion without a premise".to_string());
                }
                sec.items.push(ProofItem::RefuteRows(std::mem::take(&mut rows), std::mem::take(&mut steps)));
            }
        }
    }

    if !rows.is_empty() {
        return Err("unclosed arithmetic proof at end of proof file".to_string());
    }

    Ok(proofs)
}

pub fn parse_proof(path: &Path) -> Result<HashMap<String, ProofSection>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    parse_proof_str(&text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raw_record_boundaries() {
        for end in ["", "\n", "\r\n"] {
            let st = parse_statement_str(&format!("\r\n  fn   δ  \nreturns  (name   café) {end}")).unwrap();
            assert_eq!(st.fns[0].name, "δ");
            let pf = parse_proof_str(&format!(" for   δ\r\n\n t   open  03 {end}")).unwrap();
            assert_eq!(pf["δ"].items, vec![ProofItem::Tag("open".into(), 3)]);
        }
        for n in (0..=31).chain(127..=160).chain(0x2000..=0x200a)
            .chain([0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000])
        {
            let c = char::from_u32(n).unwrap();
            assert!(record(&format!("a{c}b"), "proof", 1).is_err());
        }
        for c in ["\t", "\r", "\u{a0}", "\u{2028}", "\0"] {
            assert!(parse_proof_str(&format!("for a\nt open 0{c}3")).is_err());
            assert!(parse_statement_str(&format!("fn a\nreturns (name {c}x)")).is_err());
            assert!(parse_proof_str(&format!("for a{c}")).is_err());
        }
        assert!(parse_proof_str("for a\r\r\n").is_err());
    }

    #[test]
    fn sexpr_valid_and_invalid() {
        assert_eq!(parse_sexpr("x").unwrap(), SExpr::Atom("x".to_string()));
        assert_eq!(
            parse_sexpr("(add x (mul 2 y))").unwrap(),
            SExpr::List(vec![
                SExpr::Atom("add".to_string()),
                SExpr::Atom("x".to_string()),
                SExpr::List(vec![
                    SExpr::Atom("mul".to_string()),
                    SExpr::Atom("2".to_string()),
                    SExpr::Atom("y".to_string()),
                ]),
            ])
        );
        // Rejects stray `)`, unclosed `(`, empty input, trailing tokens.
        assert!(parse_sexpr(")").is_err());
        assert!(parse_sexpr("x )").is_err());
        assert!(parse_sexpr("(add x").is_err());
        assert!(parse_sexpr("").is_err());
        assert!(parse_sexpr("a b").is_err());
    }

    #[test]
    fn statement_rejects_short_malformed_and_non_ascii_hex() {
        assert!(parse_statement_str("fn\n").is_err());
        assert!(parse_statement_str("fn f extra\n").is_err());
        assert!(parse_statement_str("piece 16 éé\n").is_err());
        assert!(parse_statement_str("piece 16 abc\n").is_err());
        assert!(parse_statement_str("fn f\nmachine\n").is_err());
        assert!(parse_statement_str("fn f\narg x number extra\n").is_err());
        assert!(parse_statement_str("fn f\nstack\n").is_err());
        assert!(parse_statement_str("fn f\nretbelow 0\n").is_err());
        assert!(parse_statement_str("fn f\nalign p -8\n").is_err());
        assert!(parse_statement_str("fn f\nlinpre 1 x\n").is_err());
        assert!(parse_statement_str("fn f\nunknown_kw 1\n").is_err());
    }

    #[test]
    fn statement_parses_records_cleanly() {
        let src = "\
piece 16 0102ff
piece 8
def add1 x = (+ x 1)
fn f
machine arm64
data 0
i 0 4 .mov 64 (.reg .x0) (.imm 0x1)
arg x number
arg buf bytes n
ensures buf 0 n (call add1 x)
ensuresw buf 0 4 (call add1 x)
ensuresw buf (call add1 x)
linpre 10 x -1 y 2
keeps
hidden x y
returns (+ x 1)
";
        let st = parse_statement_str(src).unwrap();
        assert_eq!(st.pieces.len(), 2);
        assert_eq!(st.pieces[0], (16, vec![0x01, 0x02, 0xff]));
        assert_eq!(st.pieces[1], (8, vec![]));
        assert_eq!(st.defs["add1"].params, vec!["x".to_string()]);
        assert_eq!(st.fns.len(), 1);
        assert_eq!(st.fns[0].ensures.len(), 1);
        assert_eq!(st.fns[0].ensuresw.len(), 2);
        assert_eq!(st.fns[0].ensuresw[0].1, Some((0, 4)));
        assert_eq!(st.fns[0].ensuresw[1].1, None);
        assert_eq!(st.fns[0].linpre[0].1.len(), 2);
        assert_eq!(st.fns[0].keeps, Some(vec![]));
    }

    #[test]
    fn proof_rejects_unclosed_overlapping_and_malformed_groups() {
        // Unclosed arithmetic group at EOF
        assert!(parse_proof_str("for f\np 0 1\n").is_err());
        assert!(parse_proof_str("for f\nr 1 -2\ns 0 1 0 1 2\n").is_err());
        // Overlapping p inside p
        assert!(parse_proof_str("for f\np 0\np 1\nq\n").is_err());
        // Tag interrupting an open arithmetic group
        assert!(parse_proof_str("for f\np 0\nt ret\nq\n").is_err());
        // Mixed p and r
        assert!(parse_proof_str("for f\np 0\nr 1 0\nq\n").is_err());
        // r after s
        assert!(parse_proof_str("for f\nr 1 -2\ns 0 1 0 1 2\nr -1 2\nq\n").is_err());
        // Stray q
        assert!(parse_proof_str("for f\nq\n").is_err());
        // Short t / extra args on t
        assert!(parse_proof_str("for f\nt\n").is_err());
        assert!(parse_proof_str("for f\nt ret 1 2\n").is_err());
        // Duplicate for
        assert!(parse_proof_str("for f\nt ret\nfor f\nt ret\n").is_err());
        // Empty p / empty k
        assert!(parse_proof_str("for f\np\nq\n").is_err());
        assert!(parse_proof_str("for f\nk\n").is_err());
    }

    #[test]
    fn proof_parses_frame_slot_records_and_rejects_them_outside_a_place() {
        let pf = "\
for f
place 4
slot i -32
slot acc -24
keep_slot -24
drop_slot -8
keep_vec xmm1 xmm2
marked_frame -32
marked_frame_result -24
keep rsp
decreases (- n i)
check 9
slot j -16
fact (<= 0 j)
t ret
";
        let map = parse_proof_str(pf).unwrap();
        let sec = &map["f"];
        let pl = &sec.places[&4];
        assert_eq!(pl.frame_vars, vec![("i".to_string(), -32), ("acc".to_string(), -24)]);
        assert_eq!(pl.frame_keep, HashSet::from([-24]));
        assert_eq!(pl.frame_drop, HashSet::from([-8]));
        assert_eq!(pl.keep_vec, vec![1, 2]);
        assert_eq!(pl.marked_frame, HashSet::from([-32]));
        assert_eq!(pl.marked_frame_result, HashSet::from([-24]));
        assert_eq!(sec.checks[&9][0].frame_vars, vec![("j".to_string(), -16)]);
        // Each frame record needs an enclosing place (`slot`: a place or a check).
        assert!(parse_proof_str("for f\nslot i -32\nt ret\n").is_err());
        for rec in ["keep_slot -8", "drop_slot -8", "keep_vec xmm1", "marked_frame -8", "marked_frame_result -8"] {
            assert!(parse_proof_str(&format!("for f\n{rec}\nt ret\n")).is_err(), "{rec} outside a place");
            assert!(parse_proof_str(&format!("for f\ncheck 9\n{rec}\nt ret\n")).is_err(), "{rec} in a check");
        }
        // A slot offset is one integer; a name alone, or a word for the offset, is malformed.
        assert!(parse_proof_str("for f\nplace 4\nslot i\nt ret\n").is_err());
        assert!(parse_proof_str("for f\nplace 4\nslot i x\nt ret\n").is_err());
        assert!(parse_proof_str("for f\nplace 4\nkeep_slot rax\nt ret\n").is_err());
    }

    #[test]
    fn proof_refuses_a_name_a_register_or_a_slot_given_twice_in_one_block() {
        // The same names in a place, a join and a check are as they should be: three blocks.
        let ok = "for f\nplace 4\nname i rax\nslot s -8\nkeep rsp\ndecreases (- n i)\njoin 9\nname i rax\nslot s -8\nkeep rsp\n\
                  check 9\nname i rax\nslot s -8\nfact (<= 0 i)\nt ret\n";
        assert!(parse_proof_str(ok).is_ok());
        for (extra, why) in [
            ("name i rbx", "gives the name i twice"),
            ("slot i -16", "gives the name i twice"),
            ("name s rbx", "gives the name s twice"),
            ("slot s -16", "gives the name s twice"),
            ("name i rax", "gives the name i twice"), // (the very record again: the name is looked at first)
            ("slot s -8", "gives the name s twice"),
            ("name j rax", "gives register rax two names"),
            ("slot u -8", "gives stack slot -8 two names"),
        ] {
            for (head, what) in [("place 4", "place"), ("join 4", "place"), ("check 4", "check")] {
                let pf = format!("for f\n{head}\nname i rax\nslot s -8\n{extra}\nt ret\n");
                let err = parse_proof_str(&pf).err().unwrap_or_else(|| panic!("{head}: `{extra}` is read"));
                assert!(err.contains(&format!("a {what} {why}")), "{head}: `{extra}`: {err}");
            }
            // (one more record of another name, register and slot is read)
            assert!(parse_proof_str(&format!("for f\nplace 4\nname i rax\nslot s -8\n{}\nt ret\n",
                extra.replace(" i ", " k ").replace(" s ", " k ").replace(" j ", " k ").replace(" u ", " k ")
                     .replace(" rax", " rcx").replace(" -8", " -24"))).is_ok(), "{extra}");
        }
    }

    #[test]
    fn proof_parses_adjacent_refutations() {
        let pf = "\
for f
place 4
name i rax
fact (<= 0 i)
keep rax rbx
decreases (- n i)
t step 2
k 10 -1 2
r 1 -2
r -1 2
s 0 1 0 1 4
s 1 1 1 1 4
s 2 1 3 1 1
q
r -1
q
";
        let map = parse_proof_str(pf).unwrap();
        let sec = &map["f"];
        assert!(sec.places.contains_key(&4));
        assert_eq!(sec.items.len(), 4);
        assert_eq!(sec.items[0], ProofItem::Tag("step".to_string(), 2));
        assert!(matches!(sec.items[2], ProofItem::RefuteRows(ref rs, ref ss) if rs.len() == 2 && ss.len() == 3));
        assert!(matches!(sec.items[3], ProofItem::RefuteRows(ref rs, ref ss) if rs.len() == 1 && ss.is_empty()));
    }

    #[test]
    fn proof_requires_premises_then_steps_then_conclusion() {
        for bad in ["p", "p 0 1\nq", "p 1\nr -1\nq", "r 1 0\nq", "r 1 2 -0\nq",
                    "s 0 1 1 1 1\nq", "q", "r 1\ns 0 1 0 1 1\nr -1\nq",
                    "r 1\nt dead\nq", "r 1\nfor g\nq", "r 1"] {
            assert!(parse_proof_str(&format!("for f\n{bad}\n")).is_err(), "{bad}");
        }
    }

    #[test]
    fn bytes_const_decoded_once_and_rejects_overflow() {
        let ok_stmt = "\
fn f
machine x86-64
arg buf bytes 16
arg n number
arg dyn bytes n
i 0 1 .ret
";
        let st = parse_statement_str(ok_stmt).unwrap();
        assert_eq!(st.fns[0].args[0].kind, ArgKind::BytesConst(16));
        assert_eq!(st.fns[0].args[2].kind, ArgKind::Bytes("n".to_string()));

        let bad_stmt = "\
fn g
machine x86-64
arg buf bytes 99999999999999999999999999999
i 0 1 .ret
";
        let err = parse_statement_str(bad_stmt).unwrap_err();
        assert!(err.contains("bytes constant length out of range"), "unexpected err: {err}");
    }
}
