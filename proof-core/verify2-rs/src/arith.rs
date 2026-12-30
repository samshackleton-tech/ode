//! Linear inequalities (`c + sum_i v_i * x_i >= 0`) and the Farkas/Gomory refutation verifier.

use std::collections::{HashMap, HashSet};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Num, One, Signed, ToPrimitive, Zero};

pub type Int = BigInt;

pub const M64_U64: u64 = u64::MAX;
pub const W32_U64: u64 = 1u64 << 32;

#[inline]
pub fn pow2(k: u32) -> Int {
    Int::one() << k
}

/// Signed decimal or hexadecimal with a `0x` prefix, as in `readInt`.
pub fn parse_int(s: &str) -> Result<Int, String> {
    if s.is_empty() {
        return Err("empty integer".to_string());
    }
    let (neg, rest) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    if rest.is_empty() {
        return Err(format!("invalid integer `{s}`"));
    }
    let mag = if let Some(hex) = rest.strip_prefix("0x") {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid hex integer `{s}`"));
        }
        Int::from_str_radix(hex, 16).map_err(|e| format!("invalid hex integer `{s}`: {e}"))?
    } else {
        if !rest.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal integer `{s}`"));
        }
        Int::from_str_radix(rest, 10).map_err(|e| format!("invalid decimal integer `{s}`: {e}"))?
    };
    Ok(if neg { -mag } else { mag })
}

#[inline]
pub fn div_floor_pos(a: &Int, d: &Int) -> Int {
    debug_assert!(d.is_positive());
    a.div_floor(d)
}

#[inline]
pub fn rem_floor_pos(a: &Int, d: &Int) -> Int {
    debug_assert!(d.is_positive());
    a.mod_floor(d)
}

#[inline]
pub fn div_exact_pos(a: &Int, d: &Int) -> Option<Int> {
    if !d.is_positive() {
        return None;
    }
    let (q, r) = a.div_rem(d);
    if r.is_zero() {
        Some(q)
    } else {
        None
    }
}

#[inline]
pub fn rem_u64_pos(a: &Int, m: u64) -> u64 {
    debug_assert!(m > 0);
    a.mod_floor(&Int::from(m))
        .to_u64()
        .expect("mod_floor by u64 fits in u64")
}

/// A canonical linear expression `c + sum_{(i, coeff) in v} coeff * x_i`,
/// stored sparsely with strictly ascending variable indices and non-zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Row {
    pub c: Int,
    pub v: Vec<(usize, Int)>,
}

impl Row {
    #[inline]
    pub fn coeff(&self, idx: usize) -> Option<&Int> {
        self.v
            .binary_search_by_key(&idx, |&(i, _)| i)
            .ok()
            .map(|p| &self.v[p].1)
    }

    #[inline]
    pub fn coeff_is_one(&self, idx: usize) -> bool {
        self.coeff(idx).map_or(false, |c| c.is_one())
    }

    /// Strict upper bound on variable indices present (`max_idx + 1`, or `0` if constant).
    #[inline]
    pub fn max_var(&self) -> usize {
        self.v.last().map_or(0, |&(i, _)| i + 1)
    }
}

/// One Farkas/Gomory combination step: `(a * rows[i] + b * rows[j]) / d`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefuteStep {
    pub i: usize,
    pub a: Int,
    pub j: usize,
    pub b: Int,
    pub d: Int,
}

#[inline]
pub fn r_const(k: Int) -> Row {
    Row { c: k, v: Vec::new() }
}

#[inline]
pub fn r_const_i64(k: i64) -> Row {
    Row { c: Int::from(k), v: Vec::new() }
}

#[inline]
pub fn r_const_u64(k: u64) -> Row {
    Row { c: Int::from(k), v: Vec::new() }
}

#[inline]
pub fn r_var(idx: usize) -> Row {
    Row { c: Int::zero(), v: vec![(idx, Int::one())] }
}

/// Build a canonical sparse `Row` from a dense coefficient list.
#[cfg(test)]
pub fn r_new(c: Int, dense: Vec<Int>) -> Row {
    let v = dense
        .into_iter()
        .enumerate()
        .filter(|(_, x)| !x.is_zero())
        .collect();
    Row { c, v }
}

fn r_comb(a: &Row, b: &Row, sub: bool) -> Row {
    let mut v = Vec::with_capacity(a.v.len() + b.v.len());
    let (mut i, mut j) = (0, 0);
    while i < a.v.len() && j < b.v.len() {
        let (ia, ref ca) = a.v[i];
        let (ib, ref cb) = b.v[j];
        if ia < ib {
            v.push((ia, ca.clone()));
            i += 1;
        } else if ib < ia {
            v.push((ib, if sub { -cb } else { cb.clone() }));
            j += 1;
        } else {
            let s = if sub { ca - cb } else { ca + cb };
            if !s.is_zero() {
                v.push((ia, s));
            }
            i += 1;
            j += 1;
        }
    }
    if i < a.v.len() {
        v.extend_from_slice(&a.v[i..]);
    }
    while j < b.v.len() {
        let (ib, ref cb) = b.v[j];
        v.push((ib, if sub { -cb } else { cb.clone() }));
        j += 1;
    }
    Row { c: if sub { &a.c - &b.c } else { &a.c + &b.c }, v }
}

pub fn r_add(a: &Row, b: &Row) -> Row {
    r_comb(a, b, false)
}

pub fn r_scale(k: &Int, a: &Row) -> Row {
    if k.is_zero() {
        return r_const(Int::zero());
    }
    if k.is_one() {
        return a.clone();
    }
    let v: Vec<(usize, Int)> = a.v.iter().map(|(i, x)| (*i, k * x)).collect();
    Row { c: k * &a.c, v }
}

pub fn r_scale_i64(k: i64, a: &Row) -> Row {
    r_scale(&Int::from(k), a)
}

pub fn r_sub(a: &Row, b: &Row) -> Row {
    r_comb(a, b, true)
}

/// Negation of integer inequality `g >= 0` is `-g - 1 >= 0` (i.e. `g < 0`).
pub fn r_neg(g: &Row) -> Row {
    let v: Vec<(usize, Int)> = g.v.iter().map(|(i, x)| (*i, -x)).collect();
    Row { c: Int::from(-1i32) - &g.c, v }
}

/// Positive GCD of all non-zero variable coefficients (`0` if `r` is constant).
fn coeff_gcd(r: &Row) -> Int {
    let mut g = Int::zero();
    for (_, coeff) in &r.v {
        g = g.gcd(&coeff.abs());
        if g.is_one() {
            return g;
        }
    }
    g
}

/// Mirror `Core.lean:tightenRow`: divide every coefficient by `g = coeff_gcd(r)` and floor-divide
/// the constant by `g` when `g > 1` (`g * S + k >= 0 <-> S + floor(k / g) >= 0` over Z).
pub fn r_tighten(r: &Row) -> Row {
    let g = coeff_gcd(r);
    if g > Int::one() {
        let v: Vec<(usize, Int)> = r.v.iter().map(|(i, x)| (*i, x / &g)).collect();
        Row { c: div_floor_pos(&r.c, &g), v }
    } else {
        r.clone()
    }
}

/// Mirror `Core.lean:primNeqRow`: divide all coefficients and constant by their positive GCD when `> 1`.
pub fn r_prim_neq(r: &Row) -> Row {
    let g = coeff_gcd(r).gcd(&r.c.abs());
    if g > Int::one() {
        let v: Vec<(usize, Int)> = r.v.iter().map(|(i, x)| (*i, x / &g)).collect();
        Row { c: &r.c / &g, v }
    } else {
        r.clone()
    }
}

/// A remainder by 2^64 is a wrap, and what all of `x` has in common with 2^64 is taken out of it, `(g * b) % (g * n) = g * (b % n)`: so what a
/// contract says as `u64(b << 13)` or `b *% 8192` and what the machine shifts are one number. (`g`, `b`, `n`; `Core.wrapBy`)
pub fn wrap_by(x: &Row, m: &Int) -> (Int, Row, Int) {
    let g = if *m == pow2(64) { coeff_gcd(x).gcd(&x.c.abs()).gcd(m) } else { Int::one() };
    if g.is_one() {
        return (g, x.clone(), m.clone());
    }
    let left = Row { c: &x.c / &g, v: x.v.iter().map(|(i, k)| (*i, k / &g)).collect() };
    let n = m / &g;
    (g, left, n)
}

/// Match `Core.lean:signed`: signed displacement constants (`>= 3 * 2^62`) wrap below 0.
pub fn r_signed(r: &Row) -> Row {
    if r.v.is_empty() {
        let thresh = Int::from(3u64) << 62u32;
        if r.c >= thresh {
            return r_const(&r.c - pow2(64));
        }
    }
    r.clone()
}

/// Reduce a row's constant and coefficients modulo `2^32`.
pub fn r_word(r: &Row) -> Row {
    let w32 = Int::from(W32_U64);
    let v: Vec<(usize, Int)> = r
        .v
        .iter()
        .filter_map(|(i, c)| {
            let rem = rem_floor_pos(c, &w32);
            if rem.is_zero() { None } else { Some((*i, rem)) }
        })
        .collect();
    Row { c: rem_floor_pos(&r.c, &w32), v }
}

/// Quotient row by `2^32` (floor division on constant; exact divisibility on coefficients).
pub fn r_high(r: &Row) -> Row {
    let w32 = Int::from(W32_U64);
    let v: Vec<(usize, Int)> = r
        .v
        .iter()
        .filter_map(|(i, c)| {
            let q = div_floor_pos(c, &w32);
            if q.is_zero() { None } else { Some((*i, q)) }
        })
        .collect();
    Row { c: div_floor_pos(&r.c, &w32), v }
}

/// Whether `r` has any non-zero coefficient that is a multiple of `2^32`.
pub fn r_has_high(r: &Row) -> bool {
    let w32 = Int::from(W32_U64);
    r.v.iter().any(|(_, c)| rem_floor_pos(c, &w32).is_zero())
}

/// If `r` is `1 * v_i + 0`, return `Some(i)`, else `None`.
#[inline]
pub fn r_var_idx(r: &Row) -> Option<usize> {
    if r.c.is_zero() && r.v.len() == 1 && r.v[0].1.is_one() {
        Some(r.v[0].0)
    } else {
        None
    }
}

/// Return the low run of one-bits (start and width) and all higher runs.
pub fn mask_field(mask: u64) -> Option<(u32, u32, u64)> {
    if mask == 0 {
        return None;
    }
    let k = mask.trailing_zeros();
    let w = (mask >> k).trailing_ones();
    let field = (u64::MAX >> (64 - w)) << k;
    Some((k, w, mask - field))
}

/// A single contiguous field, as in the specification evaluator.
pub fn mask_span(m: &Int) -> Option<(u32, u32)> {
    let (k, w, rest) = mask_field(m.to_u64()?)?;
    (rest == 0).then_some((k, w))
}

/// Ordered list of linear facts with `O(1)` minimum-constant and exact-membership indices.
#[derive(Clone, Debug, Default)]
pub struct FactList {
    pub items: Vec<Row>,
    min_by_v: HashMap<Vec<(usize, Int)>, Int>,
    exact: HashSet<Row>,
}

impl FactList {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, row: Row) {
        match self.min_by_v.get_mut(&row.v) {
            Some(prev) => {
                if row.c < *prev {
                    *prev = row.c.clone();
                }
            }
            None => {
                self.min_by_v.insert(row.v.clone(), row.c.clone());
            }
        }
        self.exact.insert(row.clone());
        self.items.push(row);
    }

    pub fn extend_rows<I: IntoIterator<Item = Row>>(&mut self, rows: I) {
        for r in rows {
            self.push(r);
        }
    }

    pub fn plain(&self, g: &Row) -> bool {
        if g.v.is_empty() {
            return !g.c.is_negative();
        }
        self.min_by_v.get(&g.v).map_or(false, |cf| *cf <= g.c)
    }

    pub fn const_of(&self, r: &Row) -> Option<Int> {
        if r.v.is_empty() {
            return Some(r.c.clone());
        }
        let cf = self.min_by_v.get(&r.v)?;
        let k = &r.c - cf;
        let neg_v: Vec<(usize, Int)> = r.v.iter().map(|(i, c)| (*i, -c)).collect();
        let cf2 = self.min_by_v.get(&neg_v)?;
        if *cf2 <= &k - &r.c {
            Some(k)
        } else {
            None
        }
    }

    /// Upper bound `u` such that `u - row >= 0` is in `self` (`min_{f: f.v == -row.v} (f.c + row.c)`).
    pub fn bound_of(&self, row: &Row) -> Option<Int> {
        let neg_v: Vec<(usize, Int)> = row.v.iter().map(|(i, c)| (*i, -c)).collect();
        self.min_by_v.get(&neg_v).map(|cf| cf + &row.c)
    }

    /// Seen immediately to satisfy `ev r <= hi`: either `self.plain(hi - r)` or variable-wise upper bound
    /// `r.c + sum_{c > 0} c * var_hi(v) <= hi` (with `plain(v >= 0)` for `c < 0`). (`Core.plainBelow`)
    pub fn plain_below(&self, r: &Row, hi: &Int) -> bool {
        if self.plain(&r_sub(&r_const(hi.clone()), r)) {
            return true;
        }
        let mut ub = r.c.clone();
        for (v, c) in &r.v {
            if c.is_positive() {
                let Some(u) = self.min_by_v.get(&vec![(*v, Int::from(-1))]) else {
                    return false;
                };
                ub += c * u;
            } else if c.is_negative() {
                if !self.plain(&r_var(*v)) {
                    return false;
                }
            }
        }
        ub <= *hi
    }

    /// Tightest single-variable upper bound `x_i <= u` read from unit facts `u - x_i >= 0`.
    pub fn var_upper(&self, i: usize) -> Option<&Int> {
        self.min_by_v.get(&vec![(i, Int::from(-1))])
    }

    /// Tightest single-variable lower bound `l <= x_i` read from unit facts `x_i - l >= 0`.
    pub fn var_lower(&self, i: usize) -> Option<Int> {
        self.min_by_v.get(&vec![(i, Int::one())]).map(|c| -c)
    }

    /// Sound interval upper bound on `row` deduced from single-variable bounds in `self`,
    /// mirroring `Core.lean:rowUpperBound`.
    pub fn row_upper_bound(&self, row: &Row) -> Option<Int> {
        let mut acc = row.c.clone();
        for (i, c) in &row.v {
            if c.is_positive() {
                let u = self.var_upper(*i)?;
                acc += c * u;
            } else if c.is_negative() {
                let l = self.var_lower(*i)?;
                acc += c * l;
            }
        }
        Some(acc)
    }

    /// True when `row <= hi` follows immediately from `plain` or `row_upper_bound`,
    /// mirroring `Core.lean:rowBoundedBy`.
    pub fn row_bounded_by(&self, row: &Row, hi: &Int) -> bool {
        if self.plain(&r_sub(&r_const(hi.clone()), row)) {
            return true;
        }
        match self.row_upper_bound(row) {
            Some(u) => u <= *hi,
            None => false,
        }
    }

    pub fn contains_exact(&self, row: &Row) -> bool {
        self.exact.contains(row)
    }
}

/// Independent verifier of explicit-row Farkas/Gomory refutations (`r ...`),
/// checking start rows in `O(1)` against a `FactList` plus any extra premise rows.
pub fn r_refutes_rows_in(
    facts: &FactList,
    extra: &[Row],
    start_rows: &[Row],
    steps: &[RefuteStep],
) -> bool {
    let mut rows = Vec::with_capacity(start_rows.len() + steps.len());
    for r in start_rows {
        if !facts.contains_exact(r) && !extra.contains(r) {
            return false;
        }
        rows.push(r.clone());
    }
    run_refute_steps(&mut rows, steps)
}

fn run_refute_steps(rows: &mut Vec<Row>, steps: &[RefuteStep]) -> bool {
    for st in steps {
        if !st.a.is_positive() || !st.b.is_positive() || !st.d.is_positive() {
            return false;
        }
        if st.i >= rows.len() || st.j >= rows.len() {
            return false;
        }
        let sum = r_add(&r_scale(&st.a, &rows[st.i]), &r_scale(&st.b, &rows[st.j]));
        let mut new_v = Vec::with_capacity(sum.v.len());
        for &(vi, ref coeff) in &sum.v {
            match div_exact_pos(coeff, &st.d) {
                Some(q) => {
                    if !q.is_zero() {
                        new_v.push((vi, q));
                    }
                }
                None => return false,
            }
        }
        let new_c = div_floor_pos(&sum.c, &st.d);
        rows.push(Row { c: new_c, v: new_v });
    }
    match rows.last() {
        Some(last) => last.v.is_empty() && last.c.is_negative(),
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_rows(given: &[Row], starts: &[Row], steps: &[RefuteStep]) -> bool {
        let mut facts = FactList::new();
        facts.extend_rows(given.iter().cloned());
        r_refutes_rows_in(&facts, &[], starts, steps)
    }

    #[test]
    fn premise_membership_and_last_row() {
        let zero = r_const_i64(0);
        let bad = r_const_i64(-1);
        let facts = FactList::new();
        assert!(r_refutes_rows_in(&facts, &[bad.clone()], &[bad.clone(), bad.clone()], &[]));
        assert!(!check_rows(&[bad.clone(), zero.clone()], &[bad.clone(), zero], &[]));
        assert!(!check_rows(&[], &[bad], &[]));
    }

    #[test]
    fn farkas_gomory_refutation() {
        // 2*x <= 1  => 1 - 2*x >= 0
        // 2*x >= 1  => -1 + 2*x >= 0
        let r0 = r_new(Int::from(1), vec![Int::from(-2)]);
        let r1 = r_new(Int::from(-1), vec![Int::from(2)]);
        let given = vec![r0.clone(), r1.clone()];
        let steps = vec![
            RefuteStep { i: 0, a: Int::one(), j: 0, b: Int::one(), d: Int::from(4) },
            RefuteStep { i: 1, a: Int::one(), j: 1, b: Int::one(), d: Int::from(4) },
            RefuteStep { i: 2, a: Int::one(), j: 3, b: Int::one(), d: Int::one() },
        ];
        assert!(check_rows(&given, &given, &steps));
    }

    #[test]
    fn farkas_negative_cut_uses_floor_not_trunc() {
        // From -1 + 2*x >= 0 and 0 - 2*x >= 0:
        // dividing -1 + 2*x >= 0 by 2 yields floor(-1/2) + x = -1 + x >= 0 (x >= 1),
        // NOT trunc(-1/2) = 0 (which would only yield x >= 0 and fail to contradict x <= 0).
        let r0 = r_new(Int::from(-1), vec![Int::from(2)]);
        let r1 = r_new(Int::from(0), vec![Int::from(-2)]);
        let given = vec![r0, r1];
        let steps = vec![
            RefuteStep { i: 0, a: Int::one(), j: 0, b: Int::one(), d: Int::from(4) }, // floor(-2/4) + x = -1 + x >= 0
            RefuteStep { i: 1, a: Int::one(), j: 1, b: Int::one(), d: Int::from(4) }, // 0 - x >= 0
            RefuteStep { i: 2, a: Int::one(), j: 3, b: Int::one(), d: Int::one() },   // -1 >= 0
        ];
        assert!(check_rows(&given, &given, &steps));
    }

    #[test]
    fn farkas_beyond_128_bits() {
        let big = pow2(150);
        // big * x >= 1  => -1 + big*x >= 0
        // big * x <= 0  =>  0 - big*x >= 0
        let r0 = r_new(Int::from(-1), vec![big.clone()]);
        let r1 = r_new(Int::zero(), vec![-&big]);
        let given = vec![r0.clone(), r1.clone()];
        let steps = vec![
            RefuteStep { i: 0, a: Int::one(), j: 1, b: Int::one(), d: Int::one() },
        ];
        assert!(check_rows(&given, &given, &steps));
        assert!(check_rows(&given, &[r1, r0], &steps));

        // Gomory cut with >128-bit divisor:
        // -(2^150 - 1) + 2^150 * x >= 0 => floor(-(2^150-1) / 2^150) + x = -1 + x >= 0
        let c_neg = Int::one() - &big;
        let g0 = r_new(c_neg, vec![big.clone()]);
        let g1 = r_new(Int::zero(), vec![-Int::one()]);
        let given2 = vec![g0, g1];
        let steps2 = vec![
            RefuteStep { i: 0, a: Int::one(), j: 0, b: Int::one(), d: &big * 2 },
            RefuteStep { i: 2, a: Int::one(), j: 1, b: Int::one(), d: Int::one() },
        ];
        assert!(check_rows(&given2, &given2, &steps2));
    }

    #[test]
    fn farkas_rejects_bad_steps() {
        let r0 = r_new(Int::from(-1), vec![Int::from(3)]);
        let r1 = r_new(Int::from(0), vec![Int::from(-3)]);
        let given = vec![r0.clone(), r1.clone()];
        // Non-exact variable coefficient division (6 not divisible by 4).
        let bad_div = vec![
            RefuteStep { i: 0, a: Int::one(), j: 0, b: Int::one(), d: Int::from(4) },
        ];
        assert!(!check_rows(&given, &given, &bad_div));
        // Non-positive multiplier / divisor.
        let bad_a = vec![
            RefuteStep { i: 0, a: Int::zero(), j: 1, b: Int::one(), d: Int::one() },
        ];
        assert!(!check_rows(&given, &given, &bad_a));
        let bad_d = vec![
            RefuteStep { i: 0, a: Int::one(), j: 1, b: Int::one(), d: Int::from(-1) },
        ];
        assert!(!check_rows(&given, &given, &bad_d));
        // An invalid local index or a premise missing from the context.
        let bad_index = vec![
            RefuteStep { i: 0, a: Int::one(), j: 99, b: Int::one(), d: Int::one() },
        ];
        assert!(!check_rows(&given, &given, &bad_index));
        let forged = r_new(Int::from(-1), vec![]);
        assert!(!check_rows(&given, &[forged], &[]));
    }

    #[test]
    fn mask_span_checks() {
        assert_eq!(mask_span(&Int::from(0xffu64)), Some((0, 8)));
        assert_eq!(mask_span(&Int::from(0xff00u64)), Some((8, 8)));
        assert_eq!(mask_span(&Int::from(u64::MAX)), Some((0, 64)));
        assert_eq!(mask_span(&Int::from(1u64 << 63)), Some((63, 1)));
        assert_eq!(mask_span(&Int::from(0x101u64)), None);
        assert_eq!(mask_field(0x101), Some((0, 1, 0x100)));
        assert_eq!(mask_field(0x100), Some((8, 1, 0)));
        assert_eq!(mask_field(0xef), Some((0, 4, 0xe0)));
        assert_eq!(mask_field(0), None);
        for k in 0..64 {
            for w in 1..=64-k {
                let run = (u64::MAX >> (64-w)) << k;
                assert_eq!(mask_span(&Int::from(run)), Some((k, w)));
                if k+w < 63 {
                    let tail = u64::MAX << (k+w+1);
                    assert_eq!(mask_field(run | tail), Some((k, w, tail)));
                }
            }
        }
        assert_eq!(mask_span(&Int::zero()), None);
        assert_eq!(mask_span(&Int::from(-1)), None);
        assert_eq!(mask_span(&pow2(64)), None);
    }

    #[test]
    fn parse_int_strict() {
        assert_eq!(parse_int("0").unwrap(), Int::zero());
        assert_eq!(parse_int("-42").unwrap(), Int::from(-42));
        assert_eq!(parse_int("0xff").unwrap(), Int::from(255));
        assert_eq!(parse_int("-0x10").unwrap(), Int::from(-16));
        assert_eq!(parse_int("0xAF").unwrap(), Int::from(175));
        assert!(parse_int("-0X10").is_err());
        assert_eq!(
            parse_int("340282366920938463463374607431768211456").unwrap(),
            pow2(128)
        );
        assert!(parse_int("").is_err());
        assert!(parse_int("-").is_err());
        assert!(parse_int("+1").is_err());
        assert!(parse_int("0x").is_err());
        assert!(parse_int("1_000").is_err());
        assert!(parse_int("12a").is_err());
    }

    #[test]
    fn word_high_and_signed_checks() {
        let neg = r_new(Int::from(-1), vec![Int::from(-1)]);
        assert_eq!(r_word(&neg), r_new(Int::from(W32_U64 - 1), vec![Int::from(W32_U64 - 1)]));
        assert_eq!(r_high(&neg), r_new(Int::from(-1), vec![Int::from(-1)]));
        let below = r_const((Int::from(3u64) << 62u32) - Int::one());
        assert_eq!(r_signed(&below), below);
        let at_thresh = r_const(Int::from(3u64) << 62u32);
        assert_eq!(r_signed(&at_thresh), r_const(-(Int::one() << 62u32)));
        let non_const = r_new(Int::from(3u64) << 62u32, vec![Int::one()]);
        assert_eq!(r_signed(&non_const), non_const);
    }

    #[test]
    fn tighten_and_prim_neq_checks() {
        // 8*x - 1 >= 0  <->  x - 1 >= 0  (floor(-1/8) = -1)
        let r1 = r_new(Int::from(-1), vec![Int::from(8)]);
        assert_eq!(r_tighten(&r1), r_new(Int::from(-1), vec![Int::from(1)]));
        // 8*x - 9 >= 0  <->  x - 2 >= 0  (floor(-9/8) = -2)
        let r2 = r_new(Int::from(-9), vec![Int::from(8)]);
        assert_eq!(r_tighten(&r2), r_new(Int::from(-2), vec![Int::from(1)]));
        // -8*x + 7 >= 0  <->  -x + 0 >= 0 (floor(7/8) = 0)
        let r3 = r_new(Int::from(7), vec![Int::from(-8)]);
        assert_eq!(r_tighten(&r3), r_new(Int::from(0), vec![Int::from(-1)]));
        // 6*x + 4*y - 1 >= 0  <->  3*x + 2*y - 1 >= 0
        let r4 = r_new(Int::from(-1), vec![Int::from(6), Int::from(4)]);
        assert_eq!(r_tighten(&r4), r_new(Int::from(-1), vec![Int::from(3), Int::from(2)]));
        // prim_neq divides constant too only when divisible
        let n1 = r_new(Int::from(0), vec![Int::from(8)]);
        assert_eq!(r_prim_neq(&n1), r_new(Int::from(0), vec![Int::from(1)]));
        let n2 = r_new(Int::from(16), vec![Int::from(8)]);
        assert_eq!(r_prim_neq(&n2), r_new(Int::from(2), vec![Int::from(1)]));
        let n3 = r_new(Int::from(1), vec![Int::from(8)]);
        assert_eq!(r_prim_neq(&n3), n3);
    }
}
