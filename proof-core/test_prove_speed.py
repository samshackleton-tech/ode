#!/usr/bin/env python3
"""Causal tests for prover replay and place-refinement speedups:
  1. `Core.lean` `reach` early fixed-point exit + `samePairs` argument pre-filter
     omits provably unequal spec-call pairs while keeping genuinely matchable pairs.
  2. `ProveMain.lean` `checkPlaceArrival` + `prove.py` batch `all-unkept` / `all-marked`
     handling updates all failing registers at a loop/join place in a single restart.
  3. `prove.py` skips the `preseeded` full-`keep` fallback and redundant `locate()` on
     straight-line fact-cap refusals (`prover resource limit reached`), avoiding wasted restarts.
"""
import os
import re
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for _d in ("lang", "core", "kcheck", "proof-core"):
    _p = os.path.join(ROOT, _d)
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_audit
import prove


class TestProveSpeed(unittest.TestCase):
    def test_1_same_pairs_filters_provably_unequal_args(self):
        """`samePairs` omits constant/linear/region unequal call pairs while keeping matchable ones."""
        # A helper `get_g` populates `s.spec` with 5 held calls of `g`:
        #   - g(a, 0) vs g(a, 1)       (constant diff -1 != 0 -> filtered out)
        #   - g(a, n) vs g(a, n + 1)   (linear diff -1 != 0 -> filtered out)
        #   - g(b, 0) vs g(a, 0)       (distinct region -> filtered out)
        #   - g(a, m) vs g(a, n)       (n <= m, m <= n -> matchable, MUST be kept)
        src = """def g(buf, idx) {
  if idx <= 0 then buf[0] else buf[1]
}

fn get_g(buf: sz bytes, sz: number, idx: u64) -> u64
  requires sz >= 16, sz <= 16, 0 <= idx, idx <= 4
  returns g(buf, idx)
  trace depends on sz, idx
{
  if idx == 0 {
    return buf[0]
  }
  return buf[1]
}

fn same_filter_demo(a: sz bytes, b: sz bytes, sz: number, n: u64, m: u64) -> u64
  requires sz >= 16, sz <= 16, n == 0, m == 0
  returns g(a, n)
  trace depends on sz, n, m
{
  let r0: u64 := get_g(a, sz, 0)
  let r1: u64 := get_g(a, sz, 1)
  let r2: u64 := get_g(a, sz, n + 1)
  let r3: u64 := get_g(b, sz, 0)
  let r4: u64 := get_g(a, sz, m)
  return r4
}
"""
        replies = []
        orig_ask = prove.Prover.ask

        def _spy_ask(self, proof):
            r = orig_ask(self, proof)
            if not self.later and r.startswith("need spec"):
                replies.append(r)
            return r

        prove.Prover.ask = _spy_ask
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "sf.ode")
                op = os.path.join(td, "sf.o")
                pp = os.path.join(td, "sf.proof")
                with open(sp, "w") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    sp, None, op, pp,
                    fn_name="same_filter_demo", target="x86_64", c_abi=True,
                    verifier="odeverify",
                )
                self.assertEqual(res["verdict"], "shown")
                res2 = ode_audit.pack_verified(
                    sp, None, op, pp,
                    fn_name="same_filter_demo", target="x86_64", c_abi=True,
                    verifier="verify2",
                )
                self.assertEqual(res2["verdict"], "shown")
        finally:
            prove.Prover.ask = orig_ask

        self.assertTrue(replies, "expected at least one `need spec` query during proof")
        first = replies[0]
        cm = re.search(r"^c (\d+)$", first, re.M)
        self.assertIsNotNone(cm, f"missing c line:\n{first}")
        self.assertGreaterEqual(int(cm.group(1)), 5, f"expected >=5 calls of g:\n{first}")
        pm = re.search(r"^p (.+)$", first, re.M)
        self.assertIsNotNone(pm, f"expected matchable pair in p line:\n{first}")
        nums = [int(x) for x in pm.group(1).split()]
        pairs = list(zip(nums[0::2], nums[1::2]))
        # Call indices: 0=g(a,0), 1=g(a,1), 2=g(a,n+1), 3=g(b,0), 4=g(a,m), 5=g(a,n).
        # Without `callArgsCouldMatch`, all C(6, 2) = 15 pairs are emitted.
        # With the filter:
        #   - constant-unequal (0, 1) is omitted,
        #   - linear-unequal (2, 5) (`n+1` vs `n`) is omitted,
        #   - every pair involving distinct-region call 3 (`g(b, 0)`) is omitted,
        #   - matchable goal pair (4, 5) (`g(a, m)` vs `g(a, n)`) IS kept!
        self.assertNotIn((0, 1), pairs, f"constant-unequal (0,1) leaked:\n{first}")
        self.assertNotIn((2, 5), pairs, f"linear-unequal (2,5) leaked:\n{first}")
        self.assertTrue(all(3 not in pr for pr in pairs), f"distinct-region call 3 leaked in {pairs}:\n{first}")
        self.assertIn((4, 5), pairs, f"matchable goal pair (4,5) missing from {pairs}:\n{first}")
        self.assertLessEqual(
            len(pairs), 5,
            f"samePairs leaked provably unequal pairs ({len(pairs)} pairs: {pairs}):\n{first}",
        )

    def test_2_batch_marked_single_restart(self):
        """`ProveMain.lean` + `prove.py` batch all failing marked registers in a single restart."""
        # A loop function where 4 accumulator registers become dependent on `buf` (kept out of
        # the trace) on the back-edge. Without batch `all-marked`, prove.py needs 5 Prover
        # sessions (1 initial + 4 single-register Marked restarts); with batching it needs <= 2.
        src = """def mix_sum(buf, n) {
  if n <= 0 then 0
  else (mix_sum(buf, n - 1) + buf[n - 1] + buf[n - 1] + buf[n - 1] + buf[n - 1]) % 256
}

fn batch_mark_demo(buf: n bytes, n: u64) -> u64
  requires 0 <= n, n <= 64
  returns mix_sum(buf, n)
  trace depends on n
{
  var a: u64 := 0
  var b: u64 := 0
  var c: u64 := 0
  var d: u64 := 0
  for i in 0 .. n
    maintains 0 <= i, i <= n
    maintains a < 256, b < 256, c < 256, d < 256
    maintains (a + b + c + d) % 256 == mix_sum(buf, i)
  {
    let v: u64 := buf[i]
    a := (a + v) & 255
    b := (b + v) & 255
    c := (c + v) & 255
    d := (d + v) & 255
  }
  return (a + b + c + d) & 255
}
"""
        starts = []
        orig_init = prove.Prover.__init__

        def _spy_init(self, *a, **kw):
            orig_init(self, *a, **kw)
            starts.append(len(self.lines))

        prove.Prover.__init__ = _spy_init
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "batch.ode")
                op = os.path.join(td, "batch.o")
                pp = os.path.join(td, "batch.proof")
                with open(sp, "w") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    sp, None, op, pp,
                    fn_name="batch_mark_demo", target="x86_64", c_abi=True,
                    verifier="odeverify",
                )
                self.assertEqual(res["verdict"], "shown")
                res2 = ode_audit.pack_verified(
                    sp, None, op, pp,
                    fn_name="batch_mark_demo", target="x86_64", c_abi=True,
                    verifier="verify2",
                )
                self.assertEqual(res2["verdict"], "shown")
        finally:
            prove.Prover.__init__ = orig_init

        self.assertLessEqual(
            len(starts), 4,
            f"expected <= 4 Prover starts across 2 packs (<=2 per pack), got {len(starts)}",
        )

    def test_3_batch_unkept_on_all_keep_loop_place(self):
        """When preseeded keep is disabled, a loop modifying 4 regs drops all 4 in ONE restart."""
        src = """def mix4(buf, n) {
  if n <= 0 then 0
  else (mix4(buf, n - 1) + buf[n - 1] + buf[n - 1] + buf[n - 1] + buf[n - 1]) % 256
}

fn batch_unkept_demo(buf: n bytes, n: u64) -> u64
  requires 0 <= n, n <= 64
  returns mix4(buf, n)
  trace depends on n
{
  var a: u64 := 0
  var b: u64 := 0
  var c: u64 := 0
  var d: u64 := 0
  for i in 0 .. n
    maintains 0 <= i, i <= n
    maintains a < 256, b < 256, c < 256, d < 256
    maintains (a + b + c + d) % 256 == mix4(buf, i)
  {
    let v: u64 := buf[i]
    a := (a + v) & 255
    b := (b + v) & 255
    c := (c + v) & 255
    d := (d + v) & 255
  }
  return (a + b + c + d) & 255
}
"""
        starts = []
        unkept_batches = []
        orig_init = prove.Prover.__init__
        orig_lwr = prove.loop_written_regs
        orig_ask = prove.Prover.ask

        def _spy_init(self, *a, **kw):
            orig_init(self, *a, **kw)
            starts.append(len(self.lines))

        def _spy_ask(self, proof):
            r = orig_ask(self, proof)
            um = re.search(r"^all-unkept ([0-9 ]+)$", r, re.M)
            if um:
                unkept_batches.append([int(x) for x in um.group(1).split()])
            return r

        prove.Prover.__init__ = _spy_init
        prove.loop_written_regs = lambda raw_ins, pat, reg_list: list(reg_list)
        prove.Prover.ask = _spy_ask
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "uk.ode")
                op = os.path.join(td, "uk.o")
                pp = os.path.join(td, "uk.proof")
                with open(sp, "w") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    sp, None, op, pp,
                    fn_name="batch_unkept_demo", target="x86_64", c_abi=True,
                    verifier="odeverify",
                )
                self.assertEqual(res["verdict"], "shown")
        finally:
            prove.Prover.__init__ = orig_init
            prove.loop_written_regs = orig_lwr
            prove.Prover.ask = orig_ask

        self.assertTrue(
            any(len(b) >= 2 for b in unkept_batches),
            f"expected an `all-unkept` batch of >=2 clobbered regs, got {unkept_batches}",
        )
        # 1 initial + 1 batch Unkept + 1 batch Marked = at most 3 Prover starts (vs >= 10 without batching).
        self.assertLessEqual(
            len(starts), 3,
            f"expected <= 3 Prover starts with batch unkept+marked, got {len(starts)}",
        )

    def test_4_no_preseeded_fallback_on_fact_limit(self):
        """`ODE_PROVE_MAX_FACTS` refusal must NOT wipe `keep` or launch fallback/locate restarts."""
        body_lines = [
            "  var acc: u64 := 0",
            "  for i in 0 .. n",
            "    maintains 0 <= i, i <= n",
            "    maintains acc < 256",
            "  {",
            "    acc := (acc + buf[i]) & 255",
            "  }",
        ]
        # 80 straight-line bit-split steps cleanly cross `ODE_PROVE_MAX_FACTS=400`.
        body_lines.append("  var t: u64 := 0")
        for k in range(80):
            body_lines.append("  t := (acc & 1) * 27")
            body_lines.append(f"  acc := ((acc >> 1) ^ t ^ {k & 7}) & 255")
        body_lines.append("  return acc")
        src = (
            "fn fact_cap_loop(buf: n bytes, n: u64) -> u64\n"
            "  requires 0 <= n, n <= 8\n"
            "  returns r below 256\n"
            "  trace depends on buf, n\n"
            "{\n" + "\n".join(body_lines) + "\n}\n"
        )
        starts = []
        locate_calls = []
        orig_init = prove.Prover.__init__
        orig_locate = prove.locate

        def _spy_init(self, *a, **kw):
            orig_init(self, *a, **kw)
            starts.append(len(self.lines))

        def _spy_locate(*a, **kw):
            locate_calls.append(a)
            return orig_locate(*a, **kw)

        prove.Prover.__init__ = _spy_init
        prove.locate = _spy_locate
        old_cap = os.environ.get("ODE_PROVE_MAX_FACTS")
        os.environ["ODE_PROVE_MAX_FACTS"] = "400"
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "cap.ode")
                op = os.path.join(td, "cap.o")
                pp = os.path.join(td, "cap.proof")
                with open(sp, "w") as f:
                    f.write(src)
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    ode_audit.pack_verified(
                        sp, None, op, pp,
                        fn_name="fact_cap_loop", target="x86_64", c_abi=True,
                        verifier="odeverify",
                    )
                import ode_tool
                res_chk = ode_tool.run_check(sp, fn_names=["fact_cap_loop"], target="x86_64")
        finally:
            if old_cap is None:
                os.environ.pop("ODE_PROVE_MAX_FACTS", None)
            else:
                os.environ["ODE_PROVE_MAX_FACTS"] = old_cap
            prove.Prover.__init__ = orig_init
            prove.locate = orig_locate

        msg = str(ctx.exception)
        self.assertIn("prover resource limit reached", msg, f"unexpected error:\n{msg}")
        self.assertIn("ODE_PROVE_MAX_FACTS=0", msg, f"missing actionable cap hint:\n{msg}")
        self.assertEqual(res_chk.get("verdict"), "no proof found", f"unexpected check_file result:\n{res_chk}")
        self.assertIn("prover resource limit reached", (res_chk.get("raw") or "") + (res_chk.get("diagnostic") or ""))
        # Neither pack_verified nor check_file should wipe `keep` (1 Prover start each -> 2 total)
        # or invoke redundant `prove.locate()` after a deterministic fact-cap refusal.
        self.assertEqual(
            len(starts), 2,
            f"expected exactly 2 Prover starts (1 pack + 1 check, zero fallback restarts), got {len(starts)}",
        )
        self.assertEqual(
            len(locate_calls), 0,
            f"expected 0 prove.locate() calls on fact-cap refusal, got {len(locate_calls)}",
        )

    def test_5_fallback_convergence_ignores_named_loop_vars_and_never_replays_identical_places(self):
        """Causal test for rendered-place convergence (`next_place_lines == prev_place_lines`):
        When a loop `place` names modified registers (`i`, `acc`), `places()` already omits them from
        the `keep` line. After a `preseeded` failure triggers the `keep = {}` fallback and batch
        `Unkept` drops all unnamed clobbered registers, the raw `keep[pc]` dict STILL contains the
        named loop registers even though the rendered `places()` header is byte-for-byte identical
        to the failed preseeded run. Comparing rendered places (`next_place_lines == prev_place_lines`)
        must stop immediately so NO two `Prover` sessions ever run with identical `place` headers."""
        src = """def bad_sum(buf, n) {
  if n <= 0 then 0 else bad_sum(buf, n - 1) + buf[n - 1]
}

fn named_loop_converge(buf: n bytes, n: u64) -> u64
  requires 0 <= n, n <= 16
  returns bad_sum(buf, n)
  trace depends on n
{
  var acc: u64 := 0
  for i in 0 .. n
    maintains 0 <= i, i <= n
    maintains acc <= 255 * i
  {
    let b: u64 := buf[i]
    acc := acc + b
  }
  return acc
}
"""
        headers_seen = []
        orig_init = prove.Prover.__init__

        def _spy_init(self, *a, **kw):
            orig_init(self, *a, **kw)
            headers_seen.append((self.fast_fail, tuple(self.lines)))

        prove.Prover.__init__ = _spy_init
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "conv.ode")
                op = os.path.join(td, "conv.o")
                pp = os.path.join(td, "conv.proof")
                with open(sp, "w") as f:
                    f.write(src)
                with self.assertRaises(ode_audit.PackProofError):
                    ode_audit.pack_verified(
                        sp, None, op, pp,
                        fn_name="named_loop_converge", target="x86_64", c_abi=True,
                        verifier="odeverify",
                    )
        finally:
            prove.Prover.__init__ = orig_init

        self.assertGreaterEqual(len(headers_seen), 2, f"expected at least preseeded + fallback probe, got {len(headers_seen)}")
        # Every Prover session must receive a strictly distinct rendered place header:
        # a naive raw `keep[pc]` comparison fails to notice that named loop vars (`i`, `acc`)
        # are already excluded by `places()`, causing a duplicate replay of the failed preseeded header!
        self.assertEqual(
            len(headers_seen), len(set(headers_seen)),
            f"duplicate Prover session launched with identical rendered places ({len(headers_seen)} starts, {len(set(headers_seen))} unique)",
        )

    def test_6_collect_all_extra_uses_bounded_quick_only_budget(self):
        """Causal test for `_check_extra` secondary-diagnostic caps under `collect_all=True`:
        When an early helper fails, secondary checks on downstream callers MUST run ONLY the single
        quick pass (`fast_fail=True`, never the 6,000-ask long pass `fast_fail=False`) with tight
        deterministic secondary caps (`budget <= 64`, `max_facts <= 600`), preventing multi-minute
        stalls on unrolled callers just to print `also, other functions...` footnotes."""
        import ode_audit
        import prove

        steps = "\n".join(
            f"  let b{k}: u64 := (x >> {k % 16}) & 1\n"
            f"  acc := acc ^ b{k}"
            for k in range(64)
        )
        src = f"""fn bad_helper(x: u64) -> u64
  requires x < 100
  returns x
  trace depends on x
  stack 0
{{
  var acc: u64 := 0
  for i in 0..x
    maintains 0 <= i, i <= x
  {{
    acc := acc + 1
  }}
  return acc
}}

fn bloated_caller(x: u64) -> u64
  requires x < 100
  returns x
  trace depends on x
  stack 32
{{
  let h: u64 := bad_helper(x)
  var acc: u64 := h
{steps}
  return acc
}}
"""
        orig_init = prove.Prover.__init__
        caller_calls = []

        def _spy_init(self, *a, **kw):
            orig_init(self, *a, **kw)
            fn_names = [l.split()[1] for l in self.lines if l.split()[:1] == ["for"]]
            caller_calls.append((fn_names[-1] if fn_names else "", self.fast_fail, self.budget, self.max_facts))

        prove.Prover.__init__ = _spy_init
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "extra_cap.ode")
                op = os.path.join(td, "extra_cap.o")
                pp = os.path.join(td, "extra_cap.proof")
                with open(sp, "w") as f:
                    f.write(src)
                with self.assertRaises(ode_audit.PackProofError):
                    ode_audit.pack_verified(
                        sp, None, op, pp,
                        fn_name="bloated_caller", target="x86_64", c_abi=True,
                        verifier="odeverify",
                    )
        finally:
            prove.Prover.__init__ = orig_init

        extra_starts = [c for c in caller_calls if c[0] != caller_calls[0][0]]
        self.assertGreaterEqual(len(extra_starts), 1, f"expected secondary check on caller, got {caller_calls}")
        for sym, fast_fail, budget, max_facts in extra_starts:
            self.assertTrue(fast_fail, f"secondary check on {sym} ran slow pass (fast_fail=False): {extra_starts}")
            self.assertIsNotNone(budget)
            self.assertLessEqual(budget, 64, f"secondary check on {sym} budget too large: {budget}")
            self.assertIsNotNone(max_facts)
            self.assertLessEqual(max_facts, 600, f"secondary check on {sym} max_facts too large: {max_facts}")

    def test_7_primary_prover_budgets_are_empirically_bounded(self):
        """Primary prover default solver-work (40M full / 20M fast) and fact cap (1600) are bounded."""
        src = """fn sym_fail(x: u64) -> u64
  requires x < 100
  returns x
  trace depends on x
  stack 0
{
  var acc: u64 := 0
  for i in 0..x
    maintains 0 <= i, i <= x
  {
    acc := acc + 1
  }
  return acc
}
"""
        seen = []
        orig_init = prove.Prover.__init__

        def _spy_init(self, *a, **kw):
            orig_init(self, *a, **kw)
            seen.append((self.fast_fail, self.max_solver_work, self.max_facts))

        saved_sw = os.environ.pop("ODE_PROVE_MAX_SOLVER_WORK", None)
        saved_mf = os.environ.pop("ODE_PROVE_MAX_FACTS", None)
        prove.Prover.__init__ = _spy_init
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = os.path.join(td, "cap_check.ode")
                op = os.path.join(td, "cap_check.o")
                pp = os.path.join(td, "cap_check.proof")
                with open(sp, "w") as f:
                    f.write(src)
                with self.assertRaises(ode_audit.PackProofError):
                    ode_audit.pack_verified(
                        sp, None, op, pp,
                        fn_name="sym_fail", target="x86_64", c_abi=True,
                        verifier="odeverify",
                    )
        finally:
            prove.Prover.__init__ = orig_init
            if saved_sw is not None:
                os.environ["ODE_PROVE_MAX_SOLVER_WORK"] = saved_sw
            if saved_mf is not None:
                os.environ["ODE_PROVE_MAX_FACTS"] = saved_mf

        self.assertGreaterEqual(len(seen), 1)
        for fast_fail, max_sw, _ in seen:
            self.assertIsNotNone(max_sw)
            if fast_fail:
                self.assertLessEqual(max_sw, 20_000_000, f"fast_fail max_solver_work too high: {max_sw}")
            else:
                self.assertLessEqual(max_sw, 40_000_000, f"full max_solver_work too high: {max_sw}")

        # Verify ProveMain default ODE_PROVE_MAX_FACTS is 1600 (not 2000).
        with open(os.path.join(ROOT, "proof-core", "ProveMain.lean"), encoding="utf-8") as f:
            pm_src = f.read()
        self.assertIn("(maxFacts : Nat := 1600)", pm_src)
        self.assertIn("pure 1600", pm_src)

    def test_8_diamond_spec_held_commit_avoids_exponential_backtracking(self):
        """Committed `t held k` match must not fall back to `t open` and trigger 2^K backtracking."""
        src = """def c44(x) { x / 17592186044416 }
def r44(x) { x % 17592186044416 }
def c42(x) { x / 4398046511104 }
def r42(x) { x % 4398046511104 }

def add_raw_w(a0, a1, a2, b0, b1, b2, which) {
    if which == 0 then r44(a0 + b0)
    else if which == 1 then r44(a1 + b1 + c44(a0 + b0))
    else a2 + b2 + c44(a1 + b1 + c44(a0 + b0))
}
def add_fold_w(s0, s1, s2, which) {
    if which == 0 then r44(s0 + 5 * c42(s2))
    else if which == 1 then r44(s1 + c44(s0 + 5 * c42(s2)))
    else r42(s2) + c44(s1 + c44(s0 + 5 * c42(s2)))
}
def add_red_w(w0, w1, w2, which) {
    if c42(w2 + c44(w1 + c44(w0 + 5))) == 1 then (
        if which == 0 then r44(w0 + 5)
        else if which == 1 then r44(w1 + c44(w0 + 5))
        else r42(w2 + c44(w1 + c44(w0 + 5)))
    ) else (
        if which == 0 then w0
        else if which == 1 then w1
        else r42(w2)
    )
}
def add_mod_p_w(a0, a1, a2, b0, b1, b2, which) {
    add_red_w(
        add_fold_w(
            add_raw_w(a0, a1, a2, b0, b1, b2, 0),
            add_raw_w(a0, a1, a2, b0, b1, b2, 1),
            add_raw_w(a0, a1, a2, b0, b1, b2, 2),
            0
        ),
        add_fold_w(
            add_raw_w(a0, a1, a2, b0, b1, b2, 0),
            add_raw_w(a0, a1, a2, b0, b1, b2, 1),
            add_raw_w(a0, a1, a2, b0, b1, b2, 2),
            1
        ),
        add_fold_w(
            add_raw_w(a0, a1, a2, b0, b1, b2, 0),
            add_raw_w(a0, a1, a2, b0, b1, b2, 1),
            add_raw_w(a0, a1, a2, b0, b1, b2, 2),
            2
        ),
        which
    )
}

fn field_high(a0: u64, a1: u64, a2: u64, b0: u64, b1: u64, b2: u64) -> u64
    requires a0 < 17592186044416, a1 < 17592186044416, a2 < 4398046511104
    requires b0 < 17592186044416, b1 < 17592186044416, b2 < 4398046511104
    returns add_mod_p_w(a0, a1, a2, b0, b1, b2, 2) below 4398046511104
    trace depends on nothing
{
    let t0 := a0 + b0
    let t1 := a1 + b1 + (t0 >> 44)
    let t2 := a2 + b2 + (t1 >> 44)
    let v0 := (t0 & 17592186044415) + 5 * (t2 >> 42)
    let v1 := (t1 & 17592186044415) + (v0 >> 44)
    let v2 := (t2 & 4398046511103) + (v1 >> 44)
    let y0 := (v0 & 17592186044415) + 5
    let y1 := (v1 & 17592186044415) + (y0 >> 44)
    let y2 := v2 + (y1 >> 44)
    return select((y2 >> 42) == 1, y2 & 4398046511103, v2 & 4398046511103)
}
"""
        with tempfile.TemporaryDirectory(prefix="t_held_dag_") as td:
            sp = os.path.join(td, "dag.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    sp, None,
                    os.path.join(td, f"dag_{arch}.o"),
                    os.path.join(td, f"dag_{arch}.proof"),
                    fn_name="field_high", target=arch, c_abi=True,
                    verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

    def test_9_wrapper_over_recursive_loop_invariant_bounds_held_open(self):
        """Causal test for bounding nested `t open` inside `need held` while `in_spec`:
        When a function returns a wrapper `def` (`wrap_res(x) = (loop_state(x) + init_w(x)) % 2^32`)
        whose body calls a spec `def` (`loop_state`) proved by a 20-round loop invariant
        (`loop_state(x) == loop_rec(acc, r)`), opening `wrap_res` first enters `need held` for
        `loop_state` before `loop_rec(..., 20)` has collapsed. Bounding `t open` against
        `spec_max_open` forces immediate backtracking to collapse `loop_rec(..., 20)` first,
        closing the proof in <5s instead of unrolling 20 rounds into the solver-work budget."""
        src = """def step_w(acc, par) {
    if par == 0 then ((acc * 3 + 7) % 4294967296)
    else ((acc * 5 + 11) % 4294967296)
}

def loop_rec(acc, r) {
    if r >= 20 then acc
    else loop_rec(step_w(acc, r % 2), r + 1)
}

def loop_state(x) { loop_rec(x, 0) }
def init_w(x) { (x + 17) % 4294967296 }
def wrap_res(x) { (loop_state(x) + init_w(x)) % 4294967296 }

fn step_fn(acc: u64, par: u64) -> u64
    requires acc < 4294967296, par <= 1
    returns step_w(acc, par) below 4294967296
    trace depends on par
{
    if par == 0 { return (acc * 3 + 7) & 4294967295 }
    return (acc * 5 + 11) & 4294967295
}

fn init_fn(x: u64) -> u64
    requires x < 4294967296
    returns init_w(x) below 4294967296
    trace depends on nothing
{
    return (x + 17) & 4294967295
}

fn wrapped_loop(x: u64) -> u64
    requires x < 4294967296
    returns wrap_res(x) below 4294967296
    trace depends on nothing
    stack 128
{
    var acc: u64 := x
    for r in 0..20
        maintains acc < 4294967296
        maintains loop_state(x) == loop_rec(acc, r)
    {
        let par: u64 := r & 1
        acc := step_fn(acc, par)
    }
    let y: u64 := init_fn(x)
    return (acc + y) & 4294967295
}
"""
        with tempfile.TemporaryDirectory(prefix="t_held_wrap_") as td:
            sp = os.path.join(td, "wrap.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    sp, None,
                    os.path.join(td, f"wrap_{arch}.o"),
                    os.path.join(td, f"wrap_{arch}.proof"),
                    fn_name="wrapped_loop", target=arch, c_abi=True,
                    verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")


if __name__ == "__main__":
    unittest.main()
