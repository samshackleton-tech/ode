"""Dual-ISA, dual-verifier tests for multi-word local stack-buffer proof reuse
(Option A of paper/PROPOSALS/packed-return-projection-bound.md: M1=0, M2=0).

Covers:
1. Direct 2x64-bit word sum from one byte-ensuring call (`tmp.u64(0) +% tmp.u64(8)`),
   exercising `derive_divmod` nested Euclidean division cuts + linear-form quotient cuts
   and `need held`-aware `nearGoal` wrapper collapse.
2. Full 8-limb (64-byte) opaque recursive computation reused via `buf tmp[64]` + `place`,
   exercising `Advice.lean` `nearGoal` filtering across 64 byte hypotheses.
3. 4x32-bit word reuse via `tmp.u32(0..12)` + `place`.
4. Multi-`place` `buf` reuse inside a multi-invariant recursive loop, asserting both
   dual-ISA/dual-verifier soundness and low verifier query count (`_spec_open_order`,
   recursive `hyps`/`other_wraps` filtering, newest-first `t carry`, `seed_proof` reuse).
5. Negative check: claiming the wrong limb index (`rec_w(a, 11)` for `tmp.u64(0)`) is refused.
"""

import os
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]
import ode_audit
import prove

TARGETS = ("x86_64", "arm64")

SRC_U64 = """
def rec_w(a, n) {
    if n == 0 then (a * 3 + 7) % 18446744073709551616
    else (rec_w(a, n - 1) + 1234567890123) % 18446744073709551616
}
def eight_byte(a, i) {
    if i % 8 == 0 then rec_w(a, 10 + i / 8) % 256
    else if i % 8 == 1 then (rec_w(a, 10 + i / 8) / 256) % 256
    else if i % 8 == 2 then (rec_w(a, 10 + i / 8) / 65536) % 256
    else if i % 8 == 3 then (rec_w(a, 10 + i / 8) / 16777216) % 256
    else if i % 8 == 4 then (rec_w(a, 10 + i / 8) / 4294967296) % 256
    else if i % 8 == 5 then (rec_w(a, 10 + i / 8) / 1099511627776) % 256
    else if i % 8 == 6 then (rec_w(a, 10 + i / 8) / 281474976710656) % 256
    else rec_w(a, 10 + i / 8) / 72057594037927936
}
def eight_bytes(a) { [eight_byte(a, i) for i in 0..64] }
def two_sum(a) { (rec_w(a, 10) + rec_w(a, 11)) % 18446744073709551616 }
def eight_sum(a) {
    (rec_w(a, 10) + rec_w(a, 11) + rec_w(a, 12) + rec_w(a, 13)
     + rec_w(a, 14) + rec_w(a, 15) + rec_w(a, 16) + rec_w(a, 17)) % 18446744073709551616
}

fn compute_8limbs(out: 64 bytes, a: u64)
    requires a < 100000
    ensures out[0..64] = eight_bytes(a)
    trace depends on
{
    var x: u64 := a * 3 + 7
    for k in 0..10
        maintains x == rec_w(a, k)
    {
        x := x +% 1234567890123
    }
    for limb in 0..8
        maintains x == rec_w(a, 10 + limb)
        writes out[.. limb * 8] = eight_bytes(a)
    {
        let base: u64 := limb * 8
        unroll j in 0..8 {
            out[base + j] := (x >> (j * 8)) & 255
        }
        x := x +% 1234567890123
    }
    return
}

fn use_2limbs_direct(a: u64) -> u64
    requires a < 100000
    returns two_sum(a)
    trace depends on
    stack 256
{
    buf tmp[64] align 8
    compute_8limbs(tmp, a)
    let w0: u64 := tmp.u64(0)
    let w1: u64 := tmp.u64(8)
    return w0 +% w1
}

fn use_8limbs_place(a: u64) -> u64
    requires a < 100000
    returns eight_sum(a)
    trace depends on
    stack 256
{
    buf tmp[64] align 8
    compute_8limbs(tmp, a)
    stack let w0: u64 := tmp.u64(0)
    stack let w1: u64 := tmp.u64(8)
    stack let w2: u64 := tmp.u64(16)
    stack let w3: u64 := tmp.u64(24)
    stack let w4: u64 := tmp.u64(32)
    stack let w5: u64 := tmp.u64(40)
    stack let w6: u64 := tmp.u64(48)
    let w7: u64 := tmp.u64(56)
    place {
        w0 == rec_w(a, 10)
        w1 == rec_w(a, 11)
        w2 == rec_w(a, 12)
        w3 == rec_w(a, 13)
        w4 == rec_w(a, 14)
        w5 == rec_w(a, 15)
        w6 == rec_w(a, 16)
        w7 == rec_w(a, 17)
    }
    let s01: u64 := w0 +% w1
    let s23: u64 := w2 +% w3
    let s45: u64 := w4 +% w5
    let s67: u64 := w6 +% w7
    return (s01 +% s23) +% (s45 +% s67)
}

fn bad_wrong_limb(a: u64) -> u64
    requires a < 100000
    returns rec_w(a, 11)
    trace depends on
    stack 256
{
    buf tmp[64] align 8
    compute_8limbs(tmp, a)
    let w0: u64 := tmp.u64(0)
    return w0
}
"""

SRC_U32 = """
def rec32(a, n) {
    if n == 0 then (a * 3 + 7) % 4294967296
    else (rec32(a, n - 1) + 1234567) % 4294967296
}
def pair32_byte(a, i) {
    if i % 4 == 0 then rec32(a, 6 + i / 4) % 256
    else if i % 4 == 1 then (rec32(a, 6 + i / 4) / 256) % 256
    else if i % 4 == 2 then (rec32(a, 6 + i / 4) / 65536) % 256
    else rec32(a, 6 + i / 4) / 16777216
}
def pair32_bytes(a) { [pair32_byte(a, i) for i in 0..16] }
def sum4_u32(a) { (rec32(a, 6) + rec32(a, 7) + rec32(a, 8) + rec32(a, 9)) % 4294967296 }

fn compute_4x32(out: 16 bytes, a: u64)
    requires a < 100000
    ensures out[0..16] = pair32_bytes(a)
    trace depends on
{
    var x: u64 := (a * 3 + 7) & 4294967295
    for k in 0..6
        maintains x == rec32(a, k), x < 4294967296
    {
        x := (x +% 1234567) & 4294967295
    }
    for w in 0..4
        maintains x == rec32(a, 6 + w), x < 4294967296
        writes out[.. w * 4] = pair32_bytes(a)
    {
        let base: u64 := w * 4
        unroll j in 0..4 {
            out[base + j] := (x >> (j * 8)) & 255
        }
        x := (x +% 1234567) & 4294967295
    }
    return
}

fn use_4x32(a: u64) -> u64
    requires a < 100000
    returns sum4_u32(a)
    trace depends on
    stack 128
{
    buf tmp[16] align 4
    compute_4x32(tmp, a)
    let w0: u64 := tmp.u32(0)
    let w1: u64 := tmp.u32(4)
    let w2: u64 := tmp.u32(8)
    let w3: u64 := tmp.u32(12)
    place {
        w0 == rec32(a, 6)
        w1 == rec32(a, 7)
        w2 == rec32(a, 8)
        w3 == rec32(a, 9)
    }
    return ((w0 +% w1) +% (w2 +% w3)) & 4294967295
}
"""


SRC_MULTI_PLACE_LOOP = """
def step_w(a, b, k) {
    if k == 0 then (a + b) % 18446744073709551616
    else (b + 11) % 18446744073709551616
}
def step_byte(a, b, i) {
    if i % 8 == 0 then step_w(a, b, i / 8) % 256
    else if i % 8 == 1 then (step_w(a, b, i / 8) / 256) % 256
    else if i % 8 == 2 then (step_w(a, b, i / 8) / 65536) % 256
    else if i % 8 == 3 then (step_w(a, b, i / 8) / 16777216) % 256
    else if i % 8 == 4 then (step_w(a, b, i / 8) / 4294967296) % 256
    else if i % 8 == 5 then (step_w(a, b, i / 8) / 1099511627776) % 256
    else if i % 8 == 6 then (step_w(a, b, i / 8) / 281474976710656) % 256
    else step_w(a, b, i / 8) / 72057594037927936
}
def step_bytes(a, b) { [step_byte(a, b, i) for i in 0..16] }
def loop_pair(a, b, st, slot) {
    if st >= 8 then (if slot == 0 then a else b)
    else if st % 2 == 0 then loop_pair(step_w(a, b, 0), step_w(a, b, 1), st + 1, slot)
    else loop_pair(step_w(b, a, 0), step_w(b, a, 1), st + 1, slot)
}
def loop_pair_sum(a, b) { (loop_pair(a, b, 0, 0) + loop_pair(a, b, 0, 1)) % 18446744073709551616 }

fn step_pair_buf(out: 16 bytes, a: u64, b: u64)
    ensures out[0..16] = step_bytes(a, b)
    trace depends on
{
    let w0: u64 := a +% b
    let w1: u64 := b +% 11
    unroll j in 0..8 {
        out[j] := (w0 >> (j * 8)) & 255
        out[8 + j] := (w1 >> (j * 8)) & 255
    }
    return
}

fn run_multi_place_loop(a_in: u64, b_in: u64) -> u64
    returns loop_pair_sum(a_in, b_in)
    trace depends on
    stack 256
{
    buf tmp[16] align 8
    stack var a: u64 := a_in
    stack var b: u64 := b_in
    stack var st: u64 := 0
    while st < 8
        maintains st <= 8
        maintains loop_pair(a_in, b_in, 0, 0) == loop_pair(a, b, st, 0)
        maintains loop_pair(a_in, b_in, 0, 1) == loop_pair(a, b, st, 1)
        decreases 8 - st
    {
        let ph: u64 := st & 1
        if ph == 0 {
            step_pair_buf(tmp, a, b)
            stack let na: u64 := tmp.u64(0)
            stack let nb: u64 := tmp.u64(8)
            place {
                st < 8; st % 2 == 0
                na == step_w(a, b, 0); nb == step_w(a, b, 1)
                loop_pair(a_in, b_in, 0, 0) == loop_pair(a, b, st, 0)
                loop_pair(a_in, b_in, 0, 1) == loop_pair(a, b, st, 1)
            }
            a := na; b := nb
        } else {
            step_pair_buf(tmp, b, a)
            stack let na: u64 := tmp.u64(0)
            stack let nb: u64 := tmp.u64(8)
            place {
                st < 8; st % 2 == 1
                na == step_w(b, a, 0); nb == step_w(b, a, 1)
                loop_pair(a_in, b_in, 0, 0) == loop_pair(a, b, st, 0)
                loop_pair(a_in, b_in, 0, 1) == loop_pair(a, b, st, 1)
            }
            a := na; b := nb
        }
        st := st + 1
    }
    return a +% b
}
"""


def _pack_and_dual_verify(src, fn_name, target):
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "case.ode"
        p.write_text(src)
        obj = os.path.join(td, "a.o")
        prf = os.path.join(td, "a.proof")
        ode_audit.pack_verified(
            str(p), out_obj=obj, out_proof=prf, fn_name=fn_name,
            target=target, c_abi=True, verifier="odeverify",
        )
        r1 = ode_audit.audit_binary(obj, prf, verifier="odeverify")
        r2 = ode_audit.audit_binary(obj, prf, verifier="verify2")
        return r1.get("verdict"), r2.get("verdict")


class BufWordReuseTest(unittest.TestCase):
    def test_u64_two_word_direct_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_U64, "use_2limbs_direct", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_u64_eight_limb_place_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_U64, "use_8limbs_place", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_u32_four_word_place_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_U32, "use_4x32", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_multi_place_loop_buf_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_MULTI_PLACE_LOOP, "run_multi_place_loop", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_prover_search_order_and_seed_reuse(self):
        # `_spec_open_order`: keep `in_goal` recursive invariants duplicated across `place`
        # (`deg >= 2, is_rec == 1`) ahead of isolated `deg == 0` and off-goal `p2`, while
        # keeping interior non-recursive (`deg >= 2, is_rec == 0`) strictly after frontier `p1`.
        meta = [
            (0, 1, 1, 0, 2, 0),   # in_goal, interior non-recursive
            (2, 2, 1, 0, 1, 1),   # in_goal, frontier recursive
            (11, 2, 1, 0, 2, 1),  # in_goal, duplicated recursive invariant
            (30, 2, 0, 0, 1, 1),  # off-goal frontier recursive
            (31, 2, 1, 0, 0, 1),  # in_goal, isolated recursive back-edge
        ]
        self.assertEqual(
            prove._spec_open_order(meta, 32, include_interior=True, prefer_chain=False),
            [2, 11, 31, 0, 30],
        )
        # Verify `run_multi_place_loop` (with proof cache off) uses `seed_proof` restarts,
        # avoids duplicate `t carry` queries, and stays well below the previous budget (`435`).
        orig_ask = prove.Prover.ask
        old_cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROOF_CACHE"] = "0"
        stats = {"asks": 0, "dup_carry": 0, "seed_starts": 0, "prev_key": None, "provers": set()}

        def tracked_ask(prover_self, proof):
            pid = id(prover_self)
            if pid not in stats["provers"]:
                stats["provers"].add(pid)
                if proof:
                    stats["seed_starts"] += 1
            key = (pid, tuple(proof))
            if proof and proof[-1].startswith("t carry ") and key == stats["prev_key"]:
                stats["dup_carry"] += 1
            stats["prev_key"] = key
            stats["asks"] += 1
            return orig_ask(prover_self, proof)

        prove.Prover.ask = tracked_ask
        try:
            v1, v2 = _pack_and_dual_verify(SRC_MULTI_PLACE_LOOP, "run_multi_place_loop", "x86_64")
        finally:
            prove.Prover.ask = orig_ask
            if old_cache is None:
                os.environ.pop("ODE_PROOF_CACHE", None)
            else:
                os.environ["ODE_PROOF_CACHE"] = old_cache
        summary = {k: stats[k] for k in ("asks", "dup_carry", "seed_starts")}
        self.assertEqual((v1, v2), ("shown", "shown"))
        self.assertEqual(stats["dup_carry"], 0, f"duplicate t carry asks: {summary}")
        self.assertGreaterEqual(stats["seed_starts"], 1, f"expected seed_proof restart: {summary}")
        self.assertLessEqual(stats["asks"], 160, f"too many verifier asks: {summary}")

    def test_deepest_said_preserves_depth0_refusal_without_probe_overwrite(self):
        class _FakeSession:
            def __init__(self, replies):
                self._replies = list(replies)
            def ask(self, _proof):
                return self._replies.pop(0)
            def close(self):
                pass

        p = prove.Prover("stmt", ["for f"], "/tmp/unused.proof")
        p.session = _FakeSession([
            "refused: depth-0 contract error\nin f\n",
            "need entail\ngs 0 1:-1\nin f\n",
            "refused: lt or ge is expected\nin f\n",
        ])
        p.ask([])
        self.assertEqual(p.deepest_said, "refused: depth-0 contract error\nin f\n")
        p.ask(["t live"])
        self.assertTrue(p.deepest_said.startswith("need entail"))
        p.ask(["t live", "t split"])
        self.assertTrue(p.deepest_said.startswith("need entail"))

    def test_derive_divmod_multi_coeff_bound_and_immediate_contra(self):
        import klin
        # 10-step 5-limb carry+fold chain matching X25519 normalize: s_i <= 3*2^51 => chained q_k <= 1 => 18*q10 <= 2^64 - 1.
        # Negated goal `18*q10 - 2^64 >= 0` has non-unit coeff 18; Step 1 must normalize & refute immediately before FM.
        M = 1 << 51
        U = 3 * M
        def L(terms, k=0):
            return klin.Lin(terms, k)
        rows = []
        for idx in range(5):
            rows.extend([L([(f"s{idx}", 1)], 0), L([(f"s{idx}", -1)], U)])
        def add_dm(terms, q, r):
            rows.extend([L([(q, 1)], 0), L([(r, 1)], 0), L([(r, -1)], M - 1)])
            rows.append(L(terms + [(q, -M), (r, -1)], 0))
            rows.append(L([(v, -c) for v, c in terms] + [(q, M), (r, 1)], 0))
        add_dm([("s0", 1)], "q0", "r0")
        add_dm([("s1", 1), ("q0", 1)], "q1", "r1")
        add_dm([("s2", 1), ("q1", 1)], "q2", "r2")
        add_dm([("s3", 1), ("q2", 1)], "q3", "r3")
        add_dm([("s4", 1), ("q3", 1)], "q4", "r4")
        add_dm([("r0", 1), ("q4", 19)], "q5", "r5")
        add_dm([("r1", 1), ("q5", 1)], "q6", "r6")
        add_dm([("r2", 1), ("q6", 1)], "q7", "r7")
        add_dm([("r3", 1), ("q7", 1)], "q8", "r8")
        add_dm([("r4", 1), ("q8", 1)], "q9", "r9")
        rows.append(L([("q9", 18)], -(1 << 64)))  # negated goal: 18*q9 >= 2^64
        st = [0]
        ref = prove.derive_divmod(rows, 4000, stats=st)
        self.assertIsNotNone(ref, "derive_divmod must refute 18*q9 >= 2^64 from 10-step carry chain")
        self.assertLess(st[0], 500, f"Step 1 should refute immediately without FM blowup (work={st[0]})")
        # Satisfiable system (goal: 18*q9 >= 18, holds when q9 == 1) must NOT be refuted.
        sat_rows = rows[:-1] + [L([("q9", 18)], -18)]
        self.assertIsNone(prove.derive_divmod(sat_rows, 4000), "derive_divmod must not refute satisfiable 18*q9 >= 18")

    def test_wrong_limb_refused(self):
        for tgt in TARGETS:
            with self.assertRaises(BaseException, msg=f"wrong limb should fail on {tgt}"):
                _pack_and_dual_verify(SRC_U64, "bad_wrong_limb", tgt)


if __name__ == "__main__":
    unittest.main()
