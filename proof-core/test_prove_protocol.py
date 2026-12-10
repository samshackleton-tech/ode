#!/usr/bin/env pypy3
"""Protocol & diagnostic consistency guards between `Core.lean`, `prove.py`, and `ode_tool.py`.

Prevents stringly-typed drift:
  1. Every `need "<kind>"` emitted by `proof-core/Core.lean` is in `prove.NEED_KINDS`.
  2. Every prefix in `prove.SPEC_LOCAL_REFUSALS` appears verbatim in `proof-core/Core.lean`.
  3. `prove.parse_reply()` parses every protocol message kind and rejects unknown `need` tags.
  4. `_diagnostic_hint()` and compiler messages never recommend syntax rejected by `ode_unified.py`
     (such as boolean `ensures` range clauses on helper functions).
"""
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "proof-core"), str(ROOT / "lang")]

import prove  # noqa: E402
import ode_hl  # noqa: E402
import ode_tool  # noqa: E402
import ode_unified  # noqa: E402


class TestProveProtocolAndHints(unittest.TestCase):
    def test_core_lean_need_kinds_match_prove_vocabulary(self):
        core = (ROOT / "proof-core" / "Core.lean").read_text(encoding="utf-8")
        lean_needs = set(re.findall(r'\bneed\s+"([a-z_]+)"', core))
        lean_needs.update(re.findall(r's!"need\s+([a-z_]+)\\n', core))
        # `need what` is parameterized over `"entail"` and `"same"` at call sites.
        lean_needs.update(re.findall(r'\bproveEntail\s+"([a-z_]+)"', core))
        self.assertTrue(lean_needs, "failed to extract `need` kinds from Core.lean")
        missing = lean_needs - set(prove.NEED_KINDS)
        self.assertEqual(missing, set(), f"Core.lean emits need kind(s) missing from prove.NEED_KINDS: {missing}")

    def test_spec_local_refusals_exist_in_core_lean(self):
        core = (ROOT / "proof-core" / "Core.lean").read_text(encoding="utf-8")
        for pref in prove.SPEC_LOCAL_REFUSALS:
            self.assertTrue(pref.startswith("refused: "), pref)
            body = pref[len("refused: "):]
            self.assertTrue(
                f'refuse "{body}' in core,
                f"SPEC_LOCAL_REFUSALS entry `{pref}` not found as `refuse \"{body}...` in Core.lean",
            )

    def test_parse_reply_structured_and_exhaustive(self):
        r_ok = prove.parse_reply("shown\n")
        self.assertTrue(r_ok.is_shown)
        self.assertFalse(r_ok.is_refused)
        self.assertFalse(r_ok.is_need())

        r_loc = prove.parse_reply("refused: two uses of a definition with other things\nin foo\n")
        self.assertTrue(r_loc.is_refused)
        self.assertTrue(r_loc.is_spec_local)

        r_fat = prove.parse_reply("refused: a read of a run given only to write\nin foo\n")
        self.assertTrue(r_fat.is_refused)
        self.assertFalse(r_fat.is_spec_local)

        r_spec = prove.parse_reply(
            "need spec\nc 4\no 1\nh 2\ny 0 1\np 0 3 1 3\n"
            "m goal value f0 3\nd 0 f1 1 0 1 1\nd 3 f0 1 0 1 0\n"
        )
        self.assertTrue(r_spec.is_need("spec"))
        self.assertEqual(r_spec.count, 4)
        self.assertEqual(r_spec.opened, 1)
        self.assertEqual(r_spec.held, 2)
        self.assertEqual(r_spec.carry_ks, (0, 1))
        self.assertEqual(r_spec.same_pairs, ((0, 3), (1, 3)))
        self.assertEqual(len(r_spec.spec_meta), 2)

        r_held = prove.parse_reply("need held\nc 3\nm 0 2\n")
        self.assertTrue(r_held.is_need("held"))
        self.assertEqual(r_held.count, 3)
        self.assertEqual(r_held.held_matches, (0, 2))

        r_ent = prove.parse_reply("need entail\nat 44\nf 0 1\ng 1 -1\n")
        self.assertTrue(r_ent.is_need("entail"))
        self.assertEqual(r_ent.at_pc, 44)
        self.assertEqual(r_ent.raw_facts, ("0 1",))
        self.assertEqual(r_ent.raw_goals, ("1 -1",))

        with self.assertRaises(SystemExit):
            prove.parse_reply("need nonexistent_protocol_tag\n")

    def test_what_is_said_when_the_search_stops_for_having_asked_too_much(self):
        """A refusal of the function itself is not got past by asking more: nothing is said of a budget then
        (`lang/ode_audit.py` adds its "try harder" note where the text says "fast-fail:" or "search budget
        exceeded"). A `need`, or a refusal that only says a guess of the prover was wrong, keeps the budget text."""
        why = ", fast-fail: 120 search steps at one goal without advancing"
        for last in ("refused: an and with what is no number of the table: not here yet",
                     "refused: a number is expected (or a use of a definition whose value is held)",
                     "refused: a read of the frame where nothing was written",
                     "refused: a jump on a flag that may depend on values kept out of the trace: which instructions run would depend on them"):
            said = prove.stopped_text("f", last, 1567, why)
            self.assertEqual(said, f"prove: no proof of f found. The verifier's last word:\n{last}")
            self.assertNotIn("fast-fail:", said)
            self.assertNotIn("search budget exceeded", said)
        for last in ("need below\nf 0 1\ng 1 0", "need entail\nf 0 1\ng 1 0", "need spec\ng 1", "prover search budget exceeded", "",
                     *prove.SPEC_LOCAL_REFUSALS):
            said = prove.stopped_text("f", last, 1567, why)
            self.assertIn("(search budget exceeded after 1567 verifier queries, fast-fail: 120 search steps at one goal without advancing;", said, last)
            self.assertTrue(said.endswith("The verifier's last word:\n" + last), last)
        self.assertGreaterEqual(len(prove.SPEC_LOCAL_REFUSALS), 6)

    def test_diagnostic_hints_never_recommend_rejected_syntax(self):
        # Verify `_diagnostic_hint` never emits stale advice recommending boolean `ensures` ranges
        # (rejected by `ode_unified.py`) or `exact '-'` underflow advice for prologue `sub sp/rsp`.
        hl_info = {"hl_meta": {"var_map": []}}
        for reason in ("need entail", "need below", "need compare", "need spec", "need know"):
            for asm in ("add rax, r10", "sub sp, sp, 80", "sub rsp, 64", "sub r8, r9", "lea r10, [rdi + r10]", "ret"):
                h = ode_tool._diagnostic_hint(reason, "x86_64", info=hl_info, row={"line": 10, "asm": asm}) or ""
                self.assertNotIn("`ensures` range", h, f"stale hint on ({reason}, {asm}): {h}")
                self.assertNotIn("range `ensures`)", h.replace("not range `ensures`)", ""), f"stale hint: {h}")
                if reason == "need entail" and asm in ("sub sp, sp, 80", "sub rsp, 64"):
                    self.assertIn("stack", h.lower())
                    self.assertNotIn("subtrahend", h.lower())

    def test_executable_hints_before_and_after(self):
        """Every major refusal hint is executable: `before` triggers the exact hint, and
        applying the hint's advice verbatim (`after`) verifies `shown`."""
        pairs = [
            (
                "wrapping_plus_percent",
                "x86_64",
                "+%",
                """\
def add_mod32(a, b) { (a + b) % 4294967296 }
fn f_wrap(a: number, b: number) -> u64
    returns add_mod32(a, b)
    trace depends on a, b
    stack 0
{
    return (a + b) & 4294967295
}
""",
                """\
def add_mod32(a, b) { (a + b) % 4294967296 }
fn f_wrap(a: number, b: number) -> u64
    returns add_mod32(a, b)
    trace depends on a, b
    stack 0
{
    return (a +% b) & 4294967295
}
""",
            ),
            (
                "buf_scalar_to_vec_punning",
                "x86_64",
                "vec.pack_u64x2",
                """\
def lo_words(x, y) { [lo(x), hi(x), lo(y), hi(y)] }
fn f_pun(out: 4 u32, x: counter, y: counter)
    ensures out = lo_words(x, y)
    trace depends on nothing
    stack 64
{
    buf tmp[16] align 16
    tmp.u64(0) := x
    tmp.u64(8) := y
    let v: u32x4 := tmp.u32x4(0)
    out.u32x4(0) := v
}
""",
                """\
use vec = "7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra"
def lo_words(x, y) { [lo(x), hi(x), lo(y), hi(y)] }
fn f_pun(out: 4 u32, x: counter, y: counter)
    ensures out = lo_words(x, y)
    trace depends on nothing
    stack 64
{
    let v: u32x4 := vec.pack_u64x2(x, y)
    out.u32x4(0) := v
}
""",
            ),
            (
                "stack_budget_bump",
                "x86_64",
                "stack",
                """\
fn f_stk(x: number) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
    stack 0
{
    stack let t: u64 := x + 1
    return t
}
""",
                """\
fn f_stk(x: number) -> u64
    requires x <= 100
    returns x + 1
    trace depends on x
    stack 32
{
    stack let t: u64 := x + 1
    return t
}
""",
            ),
            (
                "vector_stack_var_across_join",
                "x86_64",
                "forgotten at the `join`",
                """\
def cp4(w) { [w[i] for i in 0..4] }
fn f_vec_join(out: 4 u32, b: 4 u32, x: number) -> u64
    requires disjoint(out, b, 1), x <= 100
    ensures out = cp4(b)
    returns x
    trace depends on x
    stack 96
{
    stack let v: u32x4 := b.u32x4(0)
    var r: u64 := x
    if x == 1 { r := 1 } else { r := x }
    join maintains r == x
    out.u32x4(0) := v
    return r
}
""",
                """\
def cp4(w) { [w[i] for i in 0..4] }
fn f_vec_join(out: 4 u32, b: 4 u32, x: number) -> u64
    requires disjoint(out, b, 1), x <= 100
    ensures out = cp4(b)
    returns x
    trace depends on x
    stack 96
{
    var r: u64 := x
    if x == 1 { r := 1 } else { r := x }
    join maintains r == x
    stack let v: u32x4 := b.u32x4(0)
    out.u32x4(0) := v
    return r
}
""",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="ode_hint_exec_") as td:
            std_stores = (str(ROOT / "std"),)
            for name, tgt, expect_substr, before_src, after_src in pairs:
                bp = Path(td) / f"{name}_before.ode"
                ap = Path(td) / f"{name}_after.ode"
                bp.write_text(before_src, encoding="utf-8")
                ap.write_text(after_src, encoding="utf-8")
                try:
                    r_before = ode_tool.run_check(str(bp), target=tgt, stores=std_stores)
                    self.assertNotEqual(r_before["verdict"], "shown", f"{name} before unexpectedly passed")
                    diag = (r_before.get("diagnostic") or "") + " " + (r_before.get("error") or "")
                except (ode_unified.UnifiedErr, ode_hl.HLErr) as exc:
                    diag = str(exc)
                self.assertIn(
                    expect_substr.lower(), diag.lower(),
                    f"{name} before diagnostic missing {expect_substr!r}:\n{diag}",
                )
                r_after = ode_tool.run_check(str(ap), target=tgt, stores=std_stores)
                self.assertEqual(
                    r_after["verdict"], "shown",
                    f"{name} after (following hint verbatim!) failed: {r_after}",
                )

    def test_sparse_need_protocol_digest_cache_and_lin_fast_path(self):
        """Sparse `fs`/`gs` rows parse identically to dense `f`/`g`, `_FILE_DIGEST_CACHE` caches & invalidates, and `Lin.get` works."""
        import tempfile, time
        from pathlib import Path
        import klin, ode_canon, ode_unified

        # 1. Sparse `fs`/`gs` protocol parity with dense `f`/`g` in both `prove.py` and `ode_tool.py`
        dense_msg = "need entail\nat 88\nf 255 0 0 -1\nf 0 0 0 1\ng 10 1 0 -2\n"
        sparse_msg = "need entail\nat 88\nfs 255 2:-1\nfs 0 2:1\ngs 10 0:1 2:-2\n"
        rd = prove.parse_reply(dense_msg)
        rs = prove.parse_reply(sparse_msg)
        self.assertFalse(rd.sparse_rows)
        self.assertTrue(rs.sparse_rows)
        fd = [prove.parse_row(s, rd.sparse_rows) for s in rd.raw_facts]
        fs = [prove.parse_row(s, rs.sparse_rows) for s in rs.raw_facts]
        gd = [prove.parse_row(s, rd.sparse_rows) for s in rd.raw_goals]
        gs = [prove.parse_row(s, rs.sparse_rows) for s in rs.raw_goals]
        self.assertEqual(fd, fs)
        self.assertEqual(gd, gs)
        self.assertEqual(prove.row_text(dict(gs[0].c), gs[0].k), "10 1 0 -2")

        ad = ode_tool.parse_arithmetic_need(dense_msg, "x86_64")
        as_ = ode_tool.parse_arithmetic_need(sparse_msg, "x86_64")
        self.assertEqual(ad, as_)

        # 2. `Lin.get`, `scale`, `__neg__`, and cached `__hash__`
        row = klin.Lin([("v00002", -3), ("v00000", 5)], 7)
        self.assertEqual(row.get("v00000"), 5)
        self.assertEqual(row.get("v00002"), -3)
        self.assertEqual(row.get("v00009", 0), 0)
        self.assertEqual((-row).get("v00000"), -5)
        self.assertEqual(row.scale(2), klin.Lin([("v00000", 10), ("v00002", -6)], 14))
        self.assertEqual(hash(row), hash(klin.Lin([("v00000", 5), ("v00002", -3)], 7)))

        # 3. `ode_unified._FILE_DIGEST_CACHE` hits on unchanged file and invalidates when modified
        with tempfile.TemporaryDirectory() as td:
            mod_p = Path(td) / "mod_a.ode"
            mod_v1 = "def f1(x) { x + 1 }\n"
            mod_v2 = "def f1(x) { x + 22 }\n"
            mod_p.write_text(mod_v1, encoding="utf-8")
            h1 = ode_canon.blake3_b32(mod_v1.encode("utf-8"))
            h2 = ode_canon.blake3_b32(mod_v2.encode("utf-8"))
            caller = f'use m = "{h1}"\nfn g(x: u8) -> u64\n  returns m.f1(x)\n  trace depends on nothing\n{{\n  return x + 1\n}}\n'
            calls = [0]
            orig_b32 = ode_canon.blake3_b32
            def counting_b32(data):
                calls[0] += 1
                return orig_b32(data)
            ode_unified._FILE_DIGEST_CACHE.clear()
            ode_canon.blake3_b32 = counting_b32
            try:
                ode_unified.parse_unified(caller, src=str(Path(td) / "c.ode"), stores=(td,))
                first_calls = calls[0]
                self.assertGreaterEqual(first_calls, 1)
                ode_unified.parse_unified(caller, src=str(Path(td) / "c.ode"), stores=(td,))
                self.assertEqual(calls[0], first_calls, "second parse should reuse _FILE_DIGEST_CACHE")
                # Mutate file (different size guarantees stat key changes) -> cache must miss & resolve new digest
                mod_p.write_text(mod_v2, encoding="utf-8")
                caller2 = f'use m = "{h2}"\nfn g(x: u8) -> u64\n  returns m.f1(x)\n  trace depends on nothing\n{{\n  return x + 22\n}}\n'
                ode_unified.parse_unified(caller2, src=str(Path(td) / "c.ode"), stores=(td,))
                self.assertGreater(calls[0], first_calls)
            finally:
                ode_canon.blake3_b32 = orig_b32

    def test_spec_open_order_prefers_connected_recursive_frontier(self):
        # At a recursive loop back-edge (`maintains target == loop(cur)`, goal `target == loop(next)`):
        # - d 0: target `loop(init)` (in_goal=1, has_val=0, deg=1, is_rec=1)
        # - d 1: hypothesis `loop(cur)` (in_goal=1, has_val=0, deg=1, is_rec=1)
        # - d 10: isolated back-edge `loop(next)` (in_goal=1, has_val=0, deg=0, is_rec=1)
        # - d 11: non-recursive wrapper (in_goal=1, has_val=0, deg=0, is_rec=0)
        # When `prefer_chain=False` (`opened == 0`), non-recursive `d 11` still opens first,
        # and among recursive calls connected hypothesis `d 1` (`deg == 1`) opens BEFORE
        # isolated back-edge `d 10` (`deg == 0`), avoiding useless next-phase expansion.
        meta_rec_only = [
            (0, "f0", 1, 0, 1, 1),
            (1, "f0", 1, 0, 1, 1),
            (10, "f0", 1, 0, 0, 1),
        ]
        order = prove._spec_open_order(meta_rec_only, 11, prefer_chain=False)
        self.assertEqual(order, [1, 0, 10])

        meta_mixed = meta_rec_only + [(11, "f2", 1, 0, 0, 0), (12, "f3", 1, 0, 1, 0)]
        # prefer_chain=False: non-recursive (deg==1 then deg==0) before recursive (deg==1 then deg==0)
        order_mixed_f = prove._spec_open_order(meta_mixed, 13, prefer_chain=False)
        self.assertEqual(order_mixed_f, [12, 11, 1, 0, 10])
        # prefer_chain=True: active chain tips (deg==1, non-rec then rec) before degree-zero (non-rec then rec)
        order_mixed_t = prove._spec_open_order(meta_mixed, 13, prefer_chain=True)
        self.assertEqual(order_mixed_t, [12, 1, 0, 11, 10])

    def test_spec_depth_hit_prunes_dead_branch_and_advances(self):
        # Regression (Crucible 14 `zstd_frame_decode`): hitting Core.lean's 8-deep nesting cap
        # while expanding a wrong `t open k` candidate must prune that branch in O(1) and try
        # the next candidate in `open_order`, without adding `too many deep` to SPEC_LOCAL_REFUSALS.
        self.assertFalse(
            any("too many deep" in s for s in prove.SPEC_LOCAL_REFUSALS),
            "too many deep must not be in SPEC_LOCAL_REFUSALS (causes 2^k t-hold blowup)",
        )

        # Positive 1 (direct depth-1 hit, e.g. `zstd_frame_decode` opening deep `checksum64` before `valid_frame`):
        # d 0 immediately exceeds depth cap; d 1 succeeds.
        asks_pos1 = []

        def fake_ask_pos1(proof):
            asks_pos1.append(list(proof))
            if not proof:
                return "need spec\no 0\nd 0 f_deep 1 0 1 0\nd 1 f_good 1 0 0 0\n"
            if proof == ["t open 0"]:
                return "refused: definitions opened one inside another, too many deep\n"
            if proof == ["t open 1"]:
                return "shown\n"
            return "refused: unexpected proof path\n"

        p = prove.Prover("", [], "", budget=100)
        p.ask = fake_ask_pos1
        done = p.solve([])
        self.assertEqual(done, ["t open 1"])
        self.assertIn(["t open 0"], asks_pos1)
        self.assertFalse(p.hard_refusal)
        self.assertLessEqual(len(asks_pos1), 4)

        # Positive 2 (nested depth-2 hit): d 0 opens d 2 which hits depth cap at bud=2; d 1 opens d 3 and succeeds.
        asks_pos2 = []

        def fake_ask_pos2(proof):
            asks_pos2.append(list(proof))
            if not proof:
                return "need spec\no 0\nd 0 f_deep 1 0 1 0\nd 1 f_good 1 0 0 0\n"
            if proof == ["t open 0"]:
                return "need spec\no 1\nd 2 f_inner 1 0 1 0\n"
            if proof == ["t open 0", "t open 2"]:
                return "refused: definitions opened one inside another, too many deep\n"
            if proof == ["t open 1"]:
                return "need spec\no 1\nd 3 f_ok 1 0 1 0\n"
            if proof == ["t open 1", "t open 3"]:
                return "shown\n"
            return "refused: unexpected proof path\n"

        p_nest = prove.Prover("", [], "", budget=100)
        p_nest.ask = fake_ask_pos2
        done_nest = p_nest.solve([])
        self.assertEqual(done_nest, ["t open 1", "t open 3"])
        self.assertIn(["t open 0", "t open 2"], asks_pos2)
        self.assertFalse(p_nest.hard_refusal)

        # Negative: every candidate exceeds depth cap -> returns None and preserves the depth refusal.
        def fake_ask_neg(proof):
            if not proof:
                return "need spec\no 0\nd 0 f_deep0 1 0 1 0\nd 1 f_deep1 1 0 0 0\n"
            return "refused: definitions opened one inside another, too many deep\n"

        p2 = prove.Prover("", [], "", budget=100)
        p2.ask = fake_ask_neg
        done2 = p2.solve([])
        self.assertIsNone(done2)
        self.assertIn("too many deep", p2.last)

        # Positive 3 (`t carry` path): depth hit inside a `t carry` trial must not escape or abort `need spec`.
        self.assertFalse(hasattr(prove, "_SpecDepthHit"))

        def fake_ask_carry(proof):
            if not proof:
                return "need spec\no 0\nh 1\ny 0\nd 0 f_good 1 0 0 0\n"
            if proof == ["t carry 0"]:
                return "need spec\no 1\nd 1 f_deep 1 0 1 0\n"
            if proof == ["t carry 0", "t open 1"]:
                return "refused: definitions opened one inside another, too many deep\n"
            if proof == ["t open 0"]:
                return "shown\n"
            return "refused: unexpected proof path\n"

        p3 = prove.Prover("", [], "", budget=100)
        p3.ask = fake_ask_carry
        done3 = p3.solve([])
        self.assertEqual(done3, ["t open 0"])
        self.assertFalse(p3.hard_refusal)


if __name__ == "__main__":
    unittest.main()
