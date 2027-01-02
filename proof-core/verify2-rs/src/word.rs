//! Hash-consed 32-bit word term DAG (`WordTab`) and `KnownMap` for SIMD/word verification.

use std::borrow::Cow;
use std::collections::HashMap;
use std::hash::Hash;

use num_traits::Zero;

use crate::arith::{r_add, r_const_u64, r_scale, r_sub, r_var, r_word, rem_u64_pos, FactList, Int, Row, W32_U64};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordBinOp { Xor, Mul, Band, Ult }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordShiftOp { Rotr, Shl, Shr }

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum WordNode {
    Atom(Row),
    Input(usize, usize),
    Add(Vec<(usize, u32)>),
    Bin(WordBinOp, usize, usize),
    Shift(WordShiftOp, usize, u32),
    Sel(usize, usize, usize),
}

/// A word as a sum, wrapping: terms, each so many times, and a row.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WordSum {
    pub ts: Vec<(usize, u32)>,
    pub row: Row,
}

impl WordSum {
    pub fn one(i: usize) -> Self {
        WordSum { ts: vec![(i, 1)], row: r_const_u64(0) }
    }

    pub fn of_row(row: Row) -> Self {
        WordSum { ts: Vec::new(), row }
    }

    /// The same word with the rows among its terms added to its row: said in one way, however it came about. (`WordSum.flat`)
    pub fn flat(&self, tab: &WordTab) -> Self {
        let (ts, row) = tab.split_atoms(&self.ts);
        WordSum { ts, row: r_word(&r_add(&row, &self.row)) }
    }

    pub fn add(&self, tab: &WordTab, y: &Self) -> Self {
        WordSum { ts: merge_add(&tab.addends(&self.ts), &tab.addends(&y.ts)), row: r_word(&r_add(&self.row, &y.row)) }
    }

    pub fn scale(&self, tab: &WordTab, c: u32) -> Self {
        WordSum { ts: scale_terms(c, &tab.addends(&self.ts)), row: r_word(&r_scale(&Int::from(c), &self.row)) }
    }
}

/// A sum with each of its numbers of times multiplied by `c`.
pub fn scale_terms(c: u32, xs: &[(usize, u32)]) -> Vec<(usize, u32)> {
    xs.iter().map(|&(i, k)| (i, k.wrapping_mul(c))).filter(|&(_, k)| k != 0).collect()
}

/// Canonical sorted linear combination of 32-bit word term IDs modulo `2^32`.
pub fn merge_add(xs: &[(usize, u32)], ys: &[(usize, u32)]) -> Vec<(usize, u32)> {
    let mut out = Vec::with_capacity(xs.len() + ys.len());
    let (mut i, mut j) = (0, 0);
    while i < xs.len() && j < ys.len() {
        let (a, ca) = xs[i];
        let (b, cb) = ys[j];
        if a < b {
            out.push((a, ca));
            i += 1;
        } else if b < a {
            out.push((b, cb));
            j += 1;
        } else {
            let c = ca.wrapping_add(cb);
            if c != 0 {
                out.push((a, c));
            }
            i += 1;
            j += 1;
        }
    }
    if i < xs.len() {
        out.extend_from_slice(&xs[i..]);
    }
    if j < ys.len() {
        out.extend_from_slice(&ys[j..]);
    }
    out
}

#[derive(Clone, Debug, Default)]
pub struct WordTab {
    pub arr: Vec<WordNode>,
    idx: HashMap<WordNode, usize>,
}

impl WordTab {
    pub fn find(&self, node: &WordNode) -> Option<usize> {
        let &i = self.idx.get(node)?;
        if i < self.arr.len() && self.arr[i] == *node {
            Some(i)
        } else {
            None
        }
    }

    pub fn intern(&mut self, node: WordNode) -> usize {
        if let Some(i) = self.find(&node) {
            return i;
        }
        let i = self.arr.len();
        self.arr.push(node.clone());
        self.idx.insert(node, i);
        i
    }

    pub fn node_ok(nvars: usize, i: usize, nd: &WordNode) -> bool {
        match nd {
            WordNode::Atom(r) => r.max_var() <= nvars,
            WordNode::Input(_, _) => true,
            WordNode::Add(xs) => xs.iter().all(|(a, _)| *a < i),
            WordNode::Bin(_, a, b) => *a < i && *b < i,
            WordNode::Shift(WordShiftOp::Rotr, a, k) => *a < i && *k <= 32,
            WordNode::Shift(_, a, _) => *a < i,
            WordNode::Sel(m, a, b) => *m < i && *a < i && *b < i,
        }
    }

    pub fn prefix_bounded(&self, nvars: usize) -> Self {
        let mut k = 0;
        while k < self.arr.len() && Self::node_ok(nvars, k, &self.arr[k]) {
            k += 1;
        }
        let arr = self.arr[..k].to_vec();
        let mut idx = HashMap::with_capacity(arr.len());
        for (i, nd) in arr.iter().enumerate() {
            idx.insert(nd.clone(), i);
        }
        Self { arr, idx }
    }

    pub fn all_ok(&self, nvars: usize) -> bool {
        self.arr.iter().enumerate().all(|(i, nd)| Self::node_ok(nvars, i, nd))
    }

    pub fn extends(&self, other: &Self) -> bool {
        self.arr.len() <= other.arr.len() && self.arr.iter().zip(other.arr.iter()).all(|(a, b)| a == b)
    }

    /// Look through a single term before adding. A literal zero is the empty sum.
    pub fn addends<'a>(&'a self, xs: &'a [(usize, u32)]) -> Cow<'a, [(usize, u32)]> {
        if let [(i, c)] = xs {
            match self.arr.get(*i) {
                Some(WordNode::Add(ts)) if *c == 1 => return Cow::Borrowed(ts),
                Some(WordNode::Add(ts)) => return Cow::Owned(scale_terms(*c, ts)),
                Some(WordNode::Atom(r)) if r.c.is_zero() && r.v.is_empty() => return Cow::Borrowed(&[]),
                _ => {}
            }
        }
        Cow::Borrowed(xs)
    }

    /// A sum of terms: those that are no rows, and the sum of the rows, as one row.
    fn split_atoms(&self, xs: &[(usize, u32)]) -> (Vec<(usize, u32)>, Row) {
        let mut row = r_const_u64(0);
        let mut ts = Vec::with_capacity(xs.len());
        for &(i, c) in xs {
            match self.arr.get(i) {
                Some(WordNode::Atom(x)) => row = r_add(&row, &r_scale(&Int::from(c), x)),
                _ => ts.push((i, c)),
            }
        }
        (ts, r_word(&row))
    }

    /// The term of a sum: its rows are one row. So a sum has one term, in whatever order it was added up.
    fn w_sum(&mut self, xs: Vec<(usize, u32)>) -> usize {
        if let [(i, 1)] = xs.as_slice() {
            return *i;
        }
        let (mut ts, row) = self.split_atoms(&xs);
        if !(row.c.is_zero() && row.v.is_empty()) {
            let i = self.intern(WordNode::Atom(row));
            ts = merge_add(&[(i, 1)], &ts);
        }
        match ts.as_slice() {
            [] => self.w_atom(&r_const_u64(0)),
            [(i, 1)] => *i,
            _ => self.intern(WordNode::Add(ts)),
        }
    }

    pub fn w_atom(&mut self, r: &Row) -> usize {
        self.intern(WordNode::Atom(r_word(r)))
    }

    /// A row as a word is a sum of terms and a row: its remainders by multiples of `2^32` that have no term followed
    /// (`known_div_rem`),
    /// and each unknown that is a word with a term (`var_to_term`) taken as that term.
    pub fn row_terms(
        &self,
        known_div_rem: &HashMap<usize, Row>,
        var_to_term: &HashMap<usize, usize>,
        r: &Row,
    ) -> WordSum {
        // Each remainder in the row is written as the number it is the remainder of. What that was made from has
        // lower variables, so going down from the highest follows it to the end.
        let mut w = r_word(r);
        let mut below = usize::MAX;
        while let Some((v, c, x)) =
            w.v.iter().rev().filter(|(v, _)| *v < below && !var_to_term.contains_key(v)).find_map(|(v, c)| Some((*v, c.clone(), known_div_rem.get(v)?)))
        {
            w = r_word(&r_add(&w, &r_scale(&c, &r_sub(x, &r_var(v)))));
            below = v;
        }
        let mut ts: Vec<(usize, u32)> = Vec::new();
        let mut rest: Vec<(usize, Int)> = Vec::with_capacity(w.v.len());
        for (v, c) in w.v {
            match var_to_term.get(&v) {
                Some(&tid) if tid < self.arr.len() => {
                    let c = rem_u64_pos(&c, W32_U64) as u32;
                    ts = merge_add(&self.addends(&[(tid, c)]), &ts);
                }
                _ => rest.push((v, c)),
            }
        }
        WordSum { ts, row: Row { c: w.c, v: rest } }
    }

    /// The word that a row is, as a term: made where it is not in the table.
    pub fn w_atom_k(
        &mut self,
        known_div_rem: &HashMap<usize, Row>,
        var_to_term: &HashMap<usize, usize>,
        r: &Row,
    ) -> usize {
        let WordSum { ts, row: rest } = self.row_terms(known_div_rem, var_to_term, r);
        if rest.c.is_zero() && rest.v.is_empty() {
            return self.w_sum(ts);
        }
        let rid = self.w_atom(&rest);
        self.w_sum(merge_add(&[(rid, 1)], &ts))
    }

    /// The term of a sum, where that is in the table: found as `w_sum` makes it.
    pub fn find_sum(&self, w: &WordSum) -> Option<usize> {
        let zero = |r: &Row| r.c.is_zero() && r.v.is_empty();
        if let ([(i, 1)], true) = (w.ts.as_slice(), zero(&w.row)) {
            return Some(*i);
        }
        let WordSum { mut ts, row } = w.flat(self);
        if !zero(&row) {
            ts = merge_add(&[(self.find(&WordNode::Atom(row))?, 1)], &ts);
        }
        match ts.as_slice() {
            [] => self.find(&WordNode::Atom(r_const_u64(0))),
            [(i, 1)] => Some(*i),
            _ => self.find(&WordNode::Add(ts)),
        }
    }

    pub fn w_add(&mut self, a: usize, b: usize) -> usize {
        self.w_sum(merge_add(&self.addends(&[(a, 1)]), &self.addends(&[(b, 1)])))
    }

    pub fn w_xor(&mut self, a: usize, b: usize) -> usize {
        self.intern(WordNode::Bin(WordBinOp::Xor, a.min(b), a.max(b)))
    }

    pub fn w_mul(&mut self, a: usize, b: usize) -> usize {
        self.intern(WordNode::Bin(WordBinOp::Mul, a.min(b), a.max(b)))
    }

    pub fn w_and(&mut self, a: usize, b: usize) -> usize {
        self.intern(WordNode::Bin(WordBinOp::Band, a.min(b), a.max(b)))
    }

    /// The bits of either: `a + b - (a & b)`, so that sums and this are one kind of term.
    pub fn w_or(&mut self, a: usize, b: usize) -> usize {
        let c = self.w_and(a, b);
        let sum = merge_add(&self.addends(&[(a, 1)]), &self.addends(&[(b, 1)]));
        self.w_sum(merge_add(&sum, &[(c, u32::MAX)]))
    }

    pub fn w_rotr(&mut self, a: usize, n: u32) -> usize {
        self.intern(WordNode::Shift(WordShiftOp::Rotr, a, n))
    }

    pub fn w_shl(&mut self, a: usize, n: u32) -> usize {
        self.intern(WordNode::Shift(WordShiftOp::Shl, a, n))
    }

    pub fn w_shr(&mut self, a: usize, n: u32) -> usize {
        self.intern(WordNode::Shift(WordShiftOp::Shr, a, n))
    }

    pub fn w_ult(&mut self, a: usize, b: usize) -> usize {
        if a == b {
            return self.w_atom(&r_const_u64(0));
        }
        self.intern(WordNode::Bin(WordBinOp::Ult, a, b))
    }

    pub fn w_sel(&mut self, m: usize, a: usize, b: usize) -> usize {
        if let Some(WordNode::Atom(r)) = self.arr.get(m) {
            if r.c.is_zero() && r.v.is_empty() {
                return b;
            }
        }
        self.intern(WordNode::Sel(m, a, b))
    }

    pub fn or_turns(&self, pairs: &[(usize, usize)]) -> Option<Vec<(usize, u32)>> {
        let mut out = Vec::with_capacity(pairs.len());
        for &(a, b) in pairs {
            let na = self.arr.get(a)?;
            let nb = self.arr.get(b)?;
            match (na, nb) {
                (WordNode::Shift(WordShiftOp::Shl, x1, s1), WordNode::Shift(WordShiftOp::Shr, x2, s2))
                    if x1 == x2 && s1 + s2 == 32 && *s2 > 0 && *s2 < 32 =>
                {
                    out.push((*x1, *s2));
                }
                (WordNode::Shift(WordShiftOp::Shr, x1, s1), WordNode::Shift(WordShiftOp::Shl, x2, s2))
                    if x1 == x2 && s1 + s2 == 32 && *s1 > 0 && *s1 < 32 =>
                {
                    out.push((*x1, *s1));
                }
                _ => return None,
            }
        }
        Some(out)
    }

    /// Return a common rotation only when all sixteen selectors agree.
    /// Bit 7 requests zero instead of a byte. Bits 4..6 are immaterial.
    pub fn shuffle_turn(&self, ids: &[usize]) -> Option<u32> {
        if ids.len() != 4 {
            return None;
        }
        let mut turn = 0;
        for (lane, &id) in ids.iter().enumerate() {
            let word = match self.arr.get(id)? {
                WordNode::Atom(r) if r.v.is_empty() => rem_u64_pos(&r.c, W32_U64) as u32,
                _ => return None,
            };
            if lane == 0 {
                turn = word & 3;
            }
            for (i, byte) in word.to_le_bytes().iter().enumerate() {
                let expected = 4 * lane + (i + turn as usize) % 4;
                if byte & 0x8f != expected as u8 {
                    return None;
                }
            }
        }
        Some(turn * 8)
    }

    // Hardware SHA-256 word combinators (x86 SHA-NI and AArch64 SHA2)
    pub fn w_sha256_ch(&mut self, e: usize, f: usize, g: usize) -> usize {
        let fg = self.w_xor(f, g);
        let efg = self.w_and(e, fg);
        self.w_xor(g, efg)
    }

    pub fn w_sha256_maj(&mut self, a: usize, b: usize, c: usize) -> usize {
        let ab = self.w_and(a, b);
        let axb = self.w_xor(a, b);
        let axbc = self.w_and(axb, c);
        self.w_xor(ab, axbc)
    }

    pub fn w_sha256_big_s0(&mut self, a: usize) -> usize {
        let r2 = self.w_rotr(a, 2);
        let r13 = self.w_rotr(a, 13);
        let r22 = self.w_rotr(a, 22);
        let t = self.w_xor(r2, r13);
        self.w_xor(t, r22)
    }

    pub fn w_sha256_big_s1(&mut self, e: usize) -> usize {
        let r6 = self.w_rotr(e, 6);
        let r11 = self.w_rotr(e, 11);
        let r25 = self.w_rotr(e, 25);
        let t = self.w_xor(r6, r11);
        self.w_xor(t, r25)
    }

    pub fn w_sha256_small_s0(&mut self, x: usize) -> usize {
        let r7 = self.w_rotr(x, 7);
        let r18 = self.w_rotr(x, 18);
        let s3 = self.w_shr(x, 3);
        let t = self.w_xor(r7, r18);
        self.w_xor(t, s3)
    }

    pub fn w_sha256_small_s1(&mut self, x: usize) -> usize {
        let r17 = self.w_rotr(x, 17);
        let r19 = self.w_rotr(x, 19);
        let s10 = self.w_shr(x, 10);
        let t = self.w_xor(r17, r19);
        self.w_xor(t, s10)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn w_sha256_round(
        &mut self,
        a: usize, b: usize, c: usize, d: usize,
        e: usize, f: usize, g: usize, h: usize,
        wk: usize,
    ) -> [usize; 8] {
        let s1 = self.w_sha256_big_s1(e);
        let ch = self.w_sha256_ch(e, f, g);
        let t1 = self.w_add(h, s1);
        let t1 = self.w_add(t1, ch);
        let t1 = self.w_add(t1, wk);
        let s0 = self.w_sha256_big_s0(a);
        let mj = self.w_sha256_maj(a, b, c);
        let t2 = self.w_add(s0, mj);
        [self.w_add(t1, t2), a, b, c, self.w_add(d, t1), e, f, g]
    }

    pub fn w_sha256_msg1(&mut self, x: &[usize], y: &[usize]) -> [usize; 4] {
        let s0 = self.w_sha256_small_s0(x[1]);
        let r0 = self.w_add(x[0], s0);
        let s1 = self.w_sha256_small_s0(x[2]);
        let r1 = self.w_add(x[1], s1);
        let s2 = self.w_sha256_small_s0(x[3]);
        let r2 = self.w_add(x[2], s2);
        let s3 = self.w_sha256_small_s0(y[0]);
        let r3 = self.w_add(x[3], s3);
        [r0, r1, r2, r3]
    }

    pub fn w_sha256_msg2(&mut self, x: &[usize], z: &[usize]) -> [usize; 4] {
        let s0 = self.w_sha256_small_s1(z[2]);
        let r0 = self.w_add(x[0], s0);
        let s1 = self.w_sha256_small_s1(z[3]);
        let r1 = self.w_add(x[1], s1);
        let s2 = self.w_sha256_small_s1(r0);
        let r2 = self.w_add(x[2], s2);
        let s3 = self.w_sha256_small_s1(r1);
        let r3 = self.w_add(x[3], s3);
        [r0, r1, r2, r3]
    }

    pub fn w_sha256_su1(&mut self, x: &[usize], y: &[usize], z: &[usize]) -> [usize; 4] {
        let t0 = self.w_add(x[0], y[1]);
        let t1 = self.w_add(x[1], y[2]);
        let t2 = self.w_add(x[2], y[3]);
        let t3 = self.w_add(x[3], z[0]);
        self.w_sha256_msg2(&[t0, t1, t2, t3], z)
    }

    pub fn w_sha256_rnds2(&mut self, x: &[usize], z: &[usize], wk: &[usize]) -> [usize; 4] {
        let r1 = self.w_sha256_round(z[3], z[2], x[3], x[2], z[1], z[0], x[1], x[0], wk[0]);
        let r2 = self.w_sha256_round(r1[0], r1[1], r1[2], r1[3], r1[4], r1[5], r1[6], r1[7], wk[1]);
        [r2[5], r2[4], r2[1], r2[0]]
    }

    pub fn w_sha256_h(&mut self, x: &[usize], y: &[usize], wk: &[usize]) -> [usize; 4] {
        let r1 = self.w_sha256_round(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3], wk[0]);
        let r2 = self.w_sha256_round(r1[0], r1[1], r1[2], r1[3], r1[4], r1[5], r1[6], r1[7], wk[1]);
        let r3 = self.w_sha256_round(r2[0], r2[1], r2[2], r2[3], r2[4], r2[5], r2[6], r2[7], wk[2]);
        let r4 = self.w_sha256_round(r3[0], r3[1], r3[2], r3[3], r3[4], r3[5], r3[6], r3[7], wk[3]);
        [r4[0], r4[1], r4[2], r4[3]]
    }

    pub fn w_sha256_h2(&mut self, x: &[usize], y: &[usize], wk: &[usize]) -> [usize; 4] {
        let r1 = self.w_sha256_round(y[0], y[1], y[2], y[3], x[0], x[1], x[2], x[3], wk[0]);
        let r2 = self.w_sha256_round(r1[0], r1[1], r1[2], r1[3], r1[4], r1[5], r1[6], r1[7], wk[1]);
        let r3 = self.w_sha256_round(r2[0], r2[1], r2[2], r2[3], r2[4], r2[5], r2[6], r2[7], wk[2]);
        let r4 = self.w_sha256_round(r3[0], r3[1], r3[2], r3[3], r3[4], r3[5], r3[6], r3[7], wk[3]);
        [r4[4], r4[5], r4[6], r4[7]]
    }

    fn w_xar64_rot(&mut self, lo: usize, hi: usize, r: u32) -> (usize, usize) {
        if lo == hi {
            let rot = self.w_rotr(lo, r);
            (rot, rot)
        } else {
            let lo1 = self.w_shr(lo, r);
            let lo2 = self.w_shl(hi, 32 - r);
            let r0 = self.w_xor(lo1, lo2);
            let hi1 = self.w_shr(hi, r);
            let hi2 = self.w_shl(lo, 32 - r);
            let r1 = self.w_xor(hi1, hi2);
            (r0, r1)
        }
    }

    pub fn w_xar64_pair(&mut self, a0: usize, a1: usize, b0: usize, b1: usize, k: u64) -> (usize, usize) {
        let l = self.w_xor(a0, b0);
        let h = self.w_xor(a1, b1);
        let s = (k % 64) as u32;
        if s == 0 {
            (l, h)
        } else if s == 32 {
            (h, l)
        } else if s < 32 {
            self.w_xar64_rot(l, h, s)
        } else {
            self.w_xar64_rot(h, l, s - 32)
        }
    }

    pub fn w_xar64(&mut self, x: &[usize], y: &[usize], k: u64) -> [usize; 4] {
        let (r0, r1) = self.w_xar64_pair(x[0], x[1], y[0], y[1], k);
        let (r2, r3) = self.w_xar64_pair(x[2], x[3], y[2], y[3], k);
        [r0, r1, r2, r3]
    }

    pub fn w_sri32_lane(&mut self, a: usize, b: usize, n: u64) -> usize {
        if n == 0 {
            return b;
        }
        if n >= 32 {
            return a;
        }
        let n32 = n as u32;
        if let Some(&WordNode::Shift(WordShiftOp::Shl, x, k)) = self.arr.get(a) {
            if x == b && k + n32 == 32 {
                return self.w_rotr(b, n32);
            }
        }
        let mask_val = (W32_U64 - (1u64 << (32 - n32))) % W32_U64;
        let mask = self.w_atom(&r_const_u64(mask_val));
        let hi = self.w_and(a, mask);
        let lo = self.w_shr(b, n32);
        self.w_or(hi, lo)
    }

    pub fn w_sri32(&mut self, x: &[usize], y: &[usize], n: u64) -> [usize; 4] {
        [
            self.w_sri32_lane(x[0], y[0], n),
            self.w_sri32_lane(x[1], y[1], n),
            self.w_sri32_lane(x[2], y[2], n),
            self.w_sri32_lane(x[3], y[3], n),
        ]
    }
}

/// Ordered map of `(fn_nm, keys) -> val`, newest-first, with `O(1)` exact and per-fn lookup.
#[derive(Clone, Debug)]
pub struct KnownMap<K: Clone + Eq + Hash, V: Clone> {
    pub by_fn: HashMap<String, Vec<(Vec<K>, V)>>,
    exact: HashMap<(String, Vec<K>), V>,
}

impl<K: Clone + Eq + Hash, V: Clone> Default for KnownMap<K, V> {
    fn default() -> Self {
        Self { by_fn: HashMap::new(), exact: HashMap::new() }
    }
}

impl<K: Clone + Eq + Hash, V: Clone> KnownMap<K, V> {
    pub fn add(&mut self, fn_nm: &str, keys: Vec<K>, val: V) {
        self.by_fn.entry(fn_nm.to_string()).or_default().push((keys.clone(), val.clone()));
        self.exact.insert((fn_nm.to_string(), keys), val);
    }

    pub fn has_fn(&self, fn_nm: &str) -> bool {
        self.by_fn.contains_key(fn_nm)
    }

    pub fn find<F>(&self, facts: &FactList, fn_nm: &str, keys: &[K], same_keys: F) -> Option<&V>
    where
        F: Fn(&FactList, &[K], &[K]) -> bool,
    {
        let bucket = self.by_fn.get(fn_nm)?;
        if let Some(hit) = self.exact.get(&(fn_nm.to_string(), keys.to_vec())) {
            return Some(hit);
        }
        for (ks0, val0) in bucket.iter().rev() {
            if same_keys(facts, ks0, keys) {
                return Some(val0);
            }
        }
        None
    }
}
