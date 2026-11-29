//! Chumsky-based parser and pattern matcher for Ode instruction tables (`core/x86.tab`, `arm64/arm64.tab`).

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use chumsky::prelude::*;

pub const PLACEHOLDER_REGS: &[&str] = &["D", "S", "B", "P"];
pub const PLACEHOLDER_VECS: &[&str] = &["X", "Y", "Z"];
pub const PLACEHOLDER_NUMS: &[&str] = &["I", "J", "K", "L", "N"];
pub const PLACEHOLDER_MASKS: &[&str] = &["M"];
pub const PLACEHOLDER_WIDE: &[(&str, &str)] = &[("X512", "X"), ("Y512", "Y"), ("Z512", "Z")];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pat {
    Atom(String),
    List(Vec<Pat>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BindVal {
    Reg(String),
    Vec(usize),
    Num(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EffExpr {
    Number(u64),
    Name(String),
    Lane(String, usize),
    Call(String, Vec<EffExpr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EffStmt {
    Set(EffExpr, EffExpr),
    Jump(EffExpr, Option<(String, bool)>),
    Call(EffExpr, Option<String>),
    Return(Option<String>),
    Touch(Vec<EffExpr>),
    Nothing,
}

#[derive(Clone, Debug)]
pub struct TabRow {
    #[cfg(test)]
    pub name: String,
    pub pattern: Vec<Pat>,
    pub effect: Vec<EffStmt>,
}

#[derive(Clone, Debug)]
pub struct Table {
    pub rows: Vec<TabRow>,
    pub by_head: HashMap<String, Vec<usize>>,
}

pub fn vec_reg_index(name: &str) -> Option<usize> {
    let rest = if let Some(s) = name
        .strip_prefix("zmm")
        .or_else(|| name.strip_prefix("xmm"))
        .or_else(|| name.strip_prefix("ymm"))
    {
        s
    } else if let Some(s) = name.strip_prefix('v') {
        s
    } else {
        return None;
    };
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let idx: usize = rest.parse().ok()?;
    if idx < 32 { Some(idx) } else { None }
}

pub fn wide_to_vec(name: &str) -> Option<&'static str> {
    for &(w, v) in PLACEHOLDER_WIDE {
        if name == w {
            return Some(v);
        }
    }
    None
}

pub fn is_vec_placeholder(name: &str) -> bool {
    PLACEHOLDER_VECS.contains(&name)
}

pub fn is_mask_placeholder(name: &str) -> bool {
    PLACEHOLDER_MASKS.contains(&name)
}

pub fn is_num_placeholder(name: &str) -> bool {
    PLACEHOLDER_NUMS.contains(&name)
}

fn format_errs(context: &str, text: &str, errs: Vec<Rich<'_, char>>) -> String {
    let msg = errs
        .into_iter()
        .map(|e| format!("{e} at {:?}", e.span()))
        .collect::<Vec<_>>()
        .join("; ");
    format!("{context} `{text}`: {msg}")
}

fn pat_row_parser<'src>() -> impl Parser<'src, &'src str, Vec<Pat>, extra::Err<Rich<'src, char>>> {
    let ws = text::whitespace();
    let atom = any()
        .filter(|c: &char| !c.is_whitespace() && *c != '(' && *c != ')')
        .repeated()
        .at_least(1)
        .to_slice()
        .map(|s: &str| Pat::Atom(s.to_string()));

    let pat = recursive(|pat| {
        let list = pat
            .padded_by(ws)
            .repeated()
            .collect::<Vec<_>>()
            .delimited_by(just('('), just(')'))
            .map(Pat::List);
        choice((list, atom))
    });

    pat.padded_by(ws)
        .repeated()
        .at_least(1)
        .collect::<Vec<_>>()
        .then_ignore(end())
}

/// Parse a decoded instruction pattern such as `.mov 64 (.reg .rax) (.imm 0x4)`.
pub fn parse_row(text: &str) -> Result<Vec<Pat>, String> {
    pat_row_parser()
        .parse(text)
        .into_result()
        .map_err(|errs| format_errs("cannot read instruction pattern", text, errs))
}

fn eff_ident<'src>() -> impl Parser<'src, &'src str, String, extra::Err<Rich<'src, char>>> + Clone {
    any()
        .filter(|c: &char| c.is_ascii_alphabetic() || *c == '_')
        .then(
            any()
                .filter(|c: &char| c.is_ascii_alphanumeric() || *c == '_')
                .repeated(),
        )
        .to_slice()
        .map(|s: &str| s.to_string())
}

fn eff_expr_parser<'src>() -> impl Parser<'src, &'src str, EffExpr, extra::Err<Rich<'src, char>>> + Clone {
    let ws = text::inline_whitespace();
    let ident = eff_ident();
    let uint_u64 = text::digits(10)
        .to_slice()
        .try_map(|s: &str, span| {
            s.parse::<u64>()
                .map_err(|_| Rich::custom(span, format!("integer out of u64 range: `{s}`")))
        });
    let uint_usize = text::digits(10)
        .to_slice()
        .try_map(|s: &str, span| {
            s.parse::<usize>()
                .map_err(|_| Rich::custom(span, format!("lane index out of range: `{s}`")))
        });

    recursive(move |expr| {
        let call = ident
            .clone()
            .then(
                expr.padded_by(ws)
                    .separated_by(just(','))
                    .collect::<Vec<_>>()
                    .delimited_by(just('(').padded_by(ws), just(')')),
            )
            .map(|(nm, args)| EffExpr::Call(nm, args));
        let lane = ident
            .clone()
            .then_ignore(just('.'))
            .then(uint_usize)
            .map(|(nm, idx)| EffExpr::Lane(nm, idx));
        let num = uint_u64.map(EffExpr::Number);
        let name = ident.map(EffExpr::Name);
        choice((call, lane, num, name))
    })
}

fn eff_kw<'src>(lit: &'static str) -> impl Parser<'src, &'src str, (), extra::Err<Rich<'src, char>>> + Clone {
    just(lit)
        .then(
            any()
                .filter(|c: &char| c.is_ascii_alphanumeric() || *c == '_')
                .not()
                .rewind(),
        )
        .ignored()
}

fn eff_stmt_parser<'src>() -> impl Parser<'src, &'src str, EffStmt, extra::Err<Rich<'src, char>>> {
    let ws = text::inline_whitespace();
    let ws1 = one_of(" \t").repeated().at_least(1).ignored();
    let ident = eff_ident();
    let expr = eff_expr_parser();

    let set = expr
        .clone()
        .then_ignore(just('=').padded_by(ws))
        .then(expr.clone())
        .map(|(lhs, rhs)| EffStmt::Set(lhs, rhs));

    let flag = choice((
        eff_kw("zf").map(|_| "zf".to_string()),
        eff_kw("cf").map(|_| "cf".to_string()),
        eff_kw("hi").map(|_| "hi".to_string()),
    ));

    let cond = ws1
        .then_ignore(eff_kw("if"))
        .then_ignore(ws1)
        .ignore_then(
            eff_kw("not")
                .then_ignore(ws1)
                .to(false)
                .or_not()
                .map(|opt| opt.unwrap_or(true)),
        )
        .then(flag)
        .map(|(want, fl)| (fl, want));

    let jump = eff_kw("jump")
        .ignore_then(ws1)
        .ignore_then(expr.clone())
        .then(cond.or_not())
        .map(|(tgt, c)| EffStmt::Jump(tgt, c));

    let call = eff_kw("call")
        .ignore_then(ws1)
        .ignore_then(expr.clone())
        .then(
            ws1.ignore_then(eff_kw("link"))
                .ignore_then(ws1)
                .ignore_then(ident.clone())
                .or_not(),
        )
        .map(|(tgt, link)| EffStmt::Call(tgt, link));

    let ret = eff_kw("return")
        .ignore_then(ws1.ignore_then(ident).or_not())
        .map(EffStmt::Return);

    let nothing = eff_kw("nothing").map(|_| EffStmt::Nothing);

    let touch = eff_kw("touch")
        .ignore_then(
            expr.padded_by(ws)
                .separated_by(just(','))
                .at_least(1)
                .collect::<Vec<_>>()
                .delimited_by(just('(').padded_by(ws), just(')')),
        )
        .map(EffStmt::Touch);

    choice((set, jump, call, ret, nothing, touch))
        .padded_by(ws)
        .then_ignore(end())
}

pub fn parse_eff_stmt(text: &str) -> Result<EffStmt, String> {
    eff_stmt_parser()
        .parse(text)
        .into_result()
        .map_err(|errs| format_errs("cannot read effect statement", text, errs))
}

fn unify_pat(pat: &Pat, ins: &Pat, bind: &mut HashMap<String, BindVal>) -> bool {
    match (pat, ins) {
        (Pat::List(ps), Pat::List(xs)) => {
            ps.len() == xs.len() && ps.iter().zip(xs.iter()).all(|(p, x)| unify_pat(p, x, bind))
        }
        (Pat::Atom(p), Pat::Atom(x)) => {
            if let Some(reg_ph) = p.strip_prefix('.') {
                if PLACEHOLDER_REGS.contains(&reg_ph) {
                    if !x.starts_with('.') || (p == ".P" && x == ".rsp") || x == ".sp" {
                        return false;
                    }
                    let val = BindVal::Reg(x[1..].to_string());
                    return insert_or_eq(bind, reg_ph, val);
                }
            }
            if PLACEHOLDER_VECS.contains(&p.as_str()) || PLACEHOLDER_MASKS.contains(&p.as_str()) {
                if x.is_empty() || !x.bytes().all(|b| b.is_ascii_digit()) {
                    return false;
                }
                let Ok(n) = x.parse::<usize>() else { return false };
                return insert_or_eq(bind, p, BindVal::Vec(n));
            }
            if PLACEHOLDER_NUMS.contains(&p.as_str()) {
                return insert_or_eq(bind, p, BindVal::Num(x.clone()));
            }
            p == x
        }
        _ => false,
    }
}

fn insert_or_eq(bind: &mut HashMap<String, BindVal>, key: &str, val: BindVal) -> bool {
    match bind.get(key) {
        Some(prev) => *prev == val,
        None => {
            bind.insert(key.to_string(), val);
            true
        }
    }
}

impl Table {
    pub fn read(path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
        let mut rows = Vec::new();
        for (line_no, raw) in text.lines().enumerate() {
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.is_empty() || line.starts_with('=') {
                continue;
            }
            let parts: Vec<&str> = line.split('|').map(|s| s.trim()).collect();
            if parts.len() != 4 || parts[0].is_empty() {
                return Err(format!(
                    "{}:{}: row is not NAME | ASM | ROW | EFFECT: {line}",
                    path.display(),
                    line_no + 1
                ));
            }
            let pattern = parse_row(parts[2])?;
            let mut effect = Vec::new();
            for s in parts[3].split(';') {
                let st = s.trim();
                if !st.is_empty() {
                    effect.push(parse_eff_stmt(st)?);
                }
            }
            if effect.is_empty() {
                return Err(format!(
                    "{}:{}: row `{}` has empty effect",
                    path.display(),
                    line_no + 1,
                    parts[0]
                ));
            }
            rows.push(TabRow {
                #[cfg(test)]
                name: parts[0].to_string(),
                pattern,
                effect,
            });
        }
        let mut by_head: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, row) in rows.iter().enumerate() {
            if let Some(Pat::Atom(head)) = row.pattern.first() {
                by_head.entry(head.clone()).or_default().push(idx);
            }
        }
        Ok(Table { rows, by_head })
    }

    pub fn find(&self, ins: &[Pat]) -> Option<(&TabRow, HashMap<String, BindVal>)> {
        let head = match ins.first()? {
            Pat::Atom(h) => h,
            Pat::List(_) => return None,
        };
        let cands = self.by_head.get(head)?;
        for &idx in cands {
            let row = &self.rows[idx];
            if row.pattern.len() != ins.len() {
                continue;
            }
            let mut bind = HashMap::new();
            if row.pattern.iter().zip(ins.iter()).all(|(p, x)| unify_pat(p, x, &mut bind)) {
                return Some((row, bind));
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_both_isa_tables() {
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        let x86 = Table::read(&manifest.join("../../core/x86.tab")).unwrap();
        let arm = Table::read(&manifest.join("../../arm64/arm64.tab")).unwrap();
        assert_eq!(x86.rows.len(), 115);
        assert_eq!(arm.rows.len(), 71);
        let ins = parse_row(".mov 64 (.reg .rax) (.imm 0x4)").unwrap();
        let (row, bind) = x86.find(&ins).expect("mov64_ri must match");
        assert_eq!(row.name, "mov64_ri");
        assert_eq!(bind.get("D"), Some(&BindVal::Reg("rax".to_string())));
        assert_eq!(bind.get("I"), Some(&BindVal::Num("0x4".to_string())));
    }

    #[test]
    fn rejects_malformed_patterns_and_effects() {
        assert!(parse_row("").is_err());
        assert!(parse_row("(.mov 64").is_err());
        assert!(parse_row(".mov 64 )").is_err());
        assert!(parse_eff_stmt("").is_err());
        assert!(parse_eff_stmt("D = S @ 1").is_err());
        assert!(parse_eff_stmt("jump I if badflag").is_err());
        assert!(parse_eff_stmt("return 123").is_err());
        assert!(parse_eff_stmt("touch()").is_err());
        assert!(parse_eff_stmt("D = S extra").is_err());
        assert!(parse_eff_stmt("nothing extra").is_err());
    }

    #[test]
    fn parses_valid_effects() {
        assert_eq!(parse_eff_stmt("nothing").unwrap(), EffStmt::Nothing);
        assert_eq!(parse_eff_stmt("return").unwrap(), EffStmt::Return(None));
        assert_eq!(parse_eff_stmt("return x30").unwrap(), EffStmt::Return(Some("x30".to_string())));
        assert_eq!(
            parse_eff_stmt("call I link x30").unwrap(),
            EffStmt::Call(EffExpr::Name("I".to_string()), Some("x30".to_string()))
        );
        assert_eq!(
            parse_eff_stmt("jump I if not zf").unwrap(),
            EffStmt::Jump(EffExpr::Name("I".to_string()), Some(("zf".to_string(), false)))
        );
        assert_eq!(
            parse_eff_stmt("X.0 = add32(Y.0, Z.0)").unwrap(),
            EffStmt::Set(
                EffExpr::Lane("X".to_string(), 0),
                EffExpr::Call(
                    "add32".to_string(),
                    vec![EffExpr::Lane("Y".to_string(), 0), EffExpr::Lane("Z".to_string(), 0)]
                )
            )
        );
    }
}
