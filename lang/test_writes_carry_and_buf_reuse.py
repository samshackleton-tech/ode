"""Causal tests for Track 1 compiler improvements:
1. Carrying intact `writes` clauses across subsequent read-only loops and `join`s
   (with clean register-shortage fallback and `join` liveness).
2. Dead local `buf` stack-slot reuse in `hl_alloc.py` (guarded by liveness interference and
   pre-loop vs in-loop `first.frame` interference).
3. Accepting `number` as an alias for `u64` in `let`/`var` bindings (matching `fn` parameters),
   plus a targeted diagnostic hint for `u32` and other common scalar type names.

Tested on both x86-64 and AArch64, and verified by both `odeverify` (Lean) and `ode-verify2` (Rust).
"""
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import ode_unified

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

INC_HEAD = """\
def inc_bytes(src) {
    [ (src[j] + 1) % 256 for j in 0..64 ]
}

def zeros_from(src, i, acc) {
    if i >= 64 then acc
    else zeros_from(src, i + 1, if src[i] == 0 then acc + 1 else acc)
}

def zeros(src) { zeros_from(src, 0, 0) }
"""


class Track1CompilerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_track1_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def _pack(self, tag, text, fn, arch):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w", encoding="utf-8") as f:
            f.write(text)
        return ode_audit.pack_verified(
            src, None,
            os.path.join(self.td, f"{tag}_{arch}.o"),
            os.path.join(self.td, f"{tag}_{arch}.proof"),
            fn_name=fn, target=arch, c_abi=True, verifier="both",
        )

    def _assert_shown(self, tag, text, fn, arches=ARCHES):
        for arch in arches:
            res = self._pack(tag, text, fn, arch)
            self.assertEqual(
                (res["verdict"], sorted(res["verifiers"]), [v["ok"] for v in res["verifiers"].values()]),
                ("shown", sorted(VERIFIERS), [True, True]),
                f"{tag} {arch}",
            )

    def test_01_write_then_readonly_loop_auto_carries(self):
        src = INC_HEAD + """\
fn inc_then_count(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns zeros(src)
    trace depends on src, n
{
    for i in 0..64
        writes out[.. i] = inc_bytes(src)
    {
        out[i] := (src[i] + 1) & 255
    }
    var z: u64 := 0
    for k in 0..64
        maintains z <= k
        maintains zeros(src) == zeros_from(src, k, z)
    {
        if src[k] == 0 { z := z + 1 }
    }
    return z
}
"""
        self._assert_shown("write_then_count", src, "inc_then_count")

    def test_02_write_then_join_auto_carries(self):
        src = INC_HEAD + """\
fn inc_then_join(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns 1
    trace depends on src, n
{
    for i in 0..64
        writes out[.. i] = inc_bytes(src)
    {
        out[i] := (src[i] + 1) & 255
    }
    var t: u64 := 0
    if src[0] == 0 { t := 1 } else { t := 1 }
    join maintains t == 1
    return t
}
"""
        self._assert_shown("write_then_join", src, "inc_then_join")

    def test_03_explicit_writes_keeps_buffer_live_across_readonly_loop(self):
        # With a helper call in BOTH loops, `out` is copied out of `rdi`/`x0` into a saved
        # register (`rbx`/`x6`), and Loop 2's accumulator `z` also needs a call-safe register.
        # Without keeping `wbuf` live at Loop 2's `writes` (both `while` and `for`), `z` steals
        # `out`'s register and the verifier refuses Loop 2's `writes` clause.
        src_while = INC_HEAD + """\
fn id_byte(b: u8) -> u64
    returns b below 256
    trace depends on b
{
    let t1 := b + 1
    let t2 := b + 2
    let t3 := b + 3
    let t4 := b + 4
    let t5 := b + 5
    let t6 := b + 6
    let t7 := b + 7
    let t8 := b + 8
    let s := t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8
    return (s - 36) / 8
}

fn inc_explicit_while(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns zeros(src)
    trace depends on src, n
    stack 128
{
    var i: u64 := 0
    while i < 64
        maintains i <= 64
        writes out[.. i] = inc_bytes(src)
        decreases 64 - i
    {
        out[i] := (id_byte(src[i]) + 1) & 255
        i := i + 1
    }
    var z: u64 := 0
    var k: u64 := 0
    while k < 64
        maintains k <= 64, z <= k
        maintains zeros(src) == zeros_from(src, k, z)
        writes out[.. i] = inc_bytes(src)
        decreases 64 - k
    {
        if id_byte(src[k]) == 0 { z := z + 1 }
        k := k + 1
    }
    return z
}
"""
        src_for = INC_HEAD + """\
fn id_byte(b: u8) -> u64
    returns b below 256
    trace depends on b
{
    let t1 := b + 1
    let t2 := b + 2
    let t3 := b + 3
    let t4 := b + 4
    let t5 := b + 5
    let t6 := b + 6
    let t7 := b + 7
    let t8 := b + 8
    let s := t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8
    return (s - 36) / 8
}

fn inc_explicit_for(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns zeros(src)
    trace depends on src, n
    stack 128
{
    for i in 0..64
        writes out[.. i] = inc_bytes(src)
    {
        out[i] := (id_byte(src[i]) + 1) & 255
    }
    var z: u64 := 0
    for k in 0..64
        maintains z <= k
        maintains zeros(src) == zeros_from(src, k, z)
    {
        if id_byte(src[k]) == 0 { z := z + 1 }
    }
    return z
}
"""
        self._assert_shown("explicit_while_live", src_while, "inc_explicit_while")
        self._assert_shown("explicit_for_live", src_for, "inc_explicit_for")

    def test_04_write_then_mutating_loop_does_not_carry(self):
        # Loop 2 mutates `out` without a `writes` clause -> must NOT carry Loop 1's `writes`.
        src_mut_out = INC_HEAD + """\
fn inc_then_overwrite(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns 1
    trace depends on src, n
{
    for i in 0..64
        writes out[.. i] = inc_bytes(src)
    {
        out[i] := (src[i] + 1) & 255
    }
    for k in 0..64 {
        out[k] := (src[k] + 1) & 255
    }
    return 1
}
"""
        # Loop 2 mutates the index variable `i` from Loop 1's `writes` -> must NOT carry.
        src_mut_var = INC_HEAD + """\
fn inc_then_mut_idx(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns 1
    trace depends on src, n
{
    var i: u64 := 0
    while i < 64
        maintains i <= 64
        writes out[.. i] = inc_bytes(src)
        decreases 64 - i
    {
        out[i] := (src[i] + 1) & 255
        i := i + 1
    }
    while i > 0
        maintains i <= 64
        decreases i
    {
        i := i - 1
    }
    return 1
}
"""
        # `mut_out`: Loop 2 writes to `out` without `writes` -> MUST still be refused.
        for arch in ARCHES:
            with self.assertRaises(ode_audit.PackProofError, msg=f"mut_out {arch}") as ctx:
                self._pack("mut_out", src_mut_out, "inc_then_overwrite", arch)
            reason = str(ctx.exception.reason)
            self.assertTrue(
                ("not known written" in reason)
                or ("a list is expected" in reason)
                or ("output range written before" in reason)
                or ("need entail" in reason),
                f"mut_out {arch}: wrong refusal reason: {reason}",
            )
        # `mut_idx`: Loop 2 only mutates `i` and never touches `out`. Because framed
        # output preservation binds `s.range` to the post-loop unknown `v_i == 64`
        # rather than the mutable register `i`, this program is mathematically valid
        # and now proves cleanly on both ISAs.
        self._assert_shown("mut_idx", src_mut_var, "inc_then_mut_idx")

    def test_05_tight_register_fallback_strips_carried_writes(self):
        # On x86-64 (12 allocatable GP regs: `src` + `k` + `b` + 9 accumulators = 12 regs),
        # Loop 2 needs ZERO synthetic `writes` and ZERO registers for `out`/`i`, so it
        # BOTH compiles AND proves cleanly on both ISAs.
        src = INC_HEAD + """\
fn inc_tight_regs(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns 0
    trace depends on src, n
{
    for i in 0..64
        writes out[.. i] = inc_bytes(src)
    {
        out[i] := (src[i] + 1) & 255
    }
    var a0: u64 := 0
    var a1: u64 := 0
    var a2: u64 := 0
    var a3: u64 := 0
    var a4: u64 := 0
    var a5: u64 := 0
    var a6: u64 := 0
    var a7: u64 := 0
    var a8: u64 := 0
    var k: u64 := 0
    while k < 64
        maintains k <= 64
        decreases 64 - k
    {
        let b := src[k]
        a0 := a0 +% b
        a1 := a1 +% b
        a2 := a2 +% b
        a3 := a3 +% b
        a4 := a4 +% b
        a5 := a5 +% b
        a6 := a6 +% b
        a7 := a7 +% b
        a8 := a8 +% b
        k := k + 1
    }
    return (a0 +% a1 +% a2 +% a3 +% a4 +% a5 +% a6 +% a7 +% a8) & 0
}
"""
        mod = ode_unified.parse_unified(src, src="<tight>", c_abi_fn="inc_tight_regs")
        view = ode_unified.target_source_view(mod, "x86_64", "<tight>")
        self.assertEqual(view[3][0][0], "inc_tight_regs")
        self._assert_shown("tight_regs", src, "inc_tight_regs")

    def test_06_sequential_inline_buf_reuses_stack_slots(self):
        # 16 sequential `buf tmp[16] align 16` via `inline fn` inside `for ... unroll`
        # must reuse a single 16-byte stack slot (well within `stack 64`, NOT 256+ bytes).
        src = """\
def times16(x) { 16 * x }

inline fn bump_via_buf(x: u64) -> u64 {
    buf tmp[16] align 16
    tmp.u64(0) := x
    return tmp.u64(0)
}

fn sum_with_reused_bufs(x: number) -> u64
    requires x < 1000
    returns times16(x)
    trace depends on x
    stack 64
{
    var acc: u64 := 0
    unroll k in 0..16 {
        let t := bump_via_buf(x)
        acc := acc + t
    }
    return acc
}
"""
        self._assert_shown("buf_reuse", src, "sum_with_reused_bufs")

    def test_07_live_overlapping_and_pre_loop_bufs_never_alias(self):
        # 1. `bb` declared BEFORE `ba`, then `ba` written, then `bb` written while `ba` is live:
        #    at `BufStmt(ba)` `bb` is not live yet; ONLY `StoreStmt(bb)` observes `ba` live!
        # 2. `pre` written via 64-bit store before a loop (dead inside the loop) must never share
        #    a slot with `inner` written inside the loop (`first.frame` loop guard).
        src = """\
def keep_both(x, y) { x + y + x }

fn live_bufs_distinct(x: number, y: number) -> u64
    requires x < 1000, y < 1000
    returns keep_both(x, y)
    trace depends on x, y
    stack 128
{
    buf bb[16] align 16
    buf ba[16] align 16
    ba.u64(0) := x
    bb.u64(0) := y
    let v1 := ba.u64(0)
    let v2 := bb.u64(0)
    var acc: u64 := v1 + v2
    buf pre[16] align 16
    pre.u64(0) := x
    let p0 := pre.u64(0)
    for i in 0..1
        maintains acc == x + y
        maintains p0 == x
    {
        buf inner[16] align 16
        inner.u64(0) := 77
    }
    return acc + p0
}
"""
        self._assert_shown("buf_no_alias", src, "live_bufs_distinct")

    def test_08_number_type_in_let_var_and_u32_hint(self):
        src = """\
def add2(x, y) { x + y + 1 }

fn use_number_locals(x: number, y: number) -> u64
    requires x < 1000, y < 1000
    returns add2(x, y)
    trace depends on x, y
{
    let a: number := x + 1
    var b: number := y
    b := b + a
    return b
}
"""
        self._assert_shown("number_locals", src, "use_number_locals")

        bad_u16 = """\
fn f(x: number) -> u64
    returns x
    trace depends on x
{
    let a: u16 := x
    return a
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx1:
            ode_unified.target_source_view(ode_unified.parse_unified(bad_u16, src="<u16>", c_abi_fn="f"), "x86_64", "<u16>")
        self.assertIn("unknown type `u16`", str(ctx1.exception))
        self.assertIn("`u64` / `number`, `u32`, or `u8`", str(ctx1.exception))

        bad_other = """\
fn f(x: number) -> u64
    returns x
    trace depends on x
{
    let a: bogus_ty := x
    return a
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx2:
            ode_unified.target_source_view(ode_unified.parse_unified(bad_other, src="<bogus>", c_abi_fn="f"), "x86_64", "<bogus>")
        self.assertIn("unknown type `bogus_ty`", str(ctx2.exception))
        self.assertIn("expected u64, number, u32, u8, u32x4, u32x16", str(ctx2.exception))

    def test_09_nested_readonly_inner_loop_inherits_outer_writes_dual_isa(self):
        """A read-only inner loop nested inside a `writes out[.. expr]` outer loop MUST inherit
        the outer loop's `writes` invariant on both ISAs, while an inner loop that corrupts a
        certified byte MUST still be refused."""
        src_ok = """\
def count_lt(a, lim, k) {
    if k == 0 then 0
    else count_lt(a, lim, k - 1) + (if a[k - 1] < lim then 1 else 0)
}

def fill_counts(a) { [count_lt(a, i, 4) for i in 0..8] }

fn count_into_out(out: 8 bytes, a: 4 bytes)
    requires disjoint(out, a, 1)
    ensures out = fill_counts(a)
    trace depends on a
{
    for i in 0..8
        writes out[.. i] = fill_counts(a)
    {
        var cnt: u64 := 0
        for k in 0..4
            maintains i < 8, cnt <= k, cnt == count_lt(a, i, k)
        {
            if a[k] < i {
                cnt := cnt + 1
            }
        }
        out[i] := cnt
    }
}
"""
        self._assert_shown("nested_readonly_writes", src_ok, "count_into_out")

        src_bad = src_ok.replace(
            "out[i] := cnt",
            "out[0] := 99\n        out[i] := cnt",
        )
        src_bad_inner = src_ok.replace(
            "cnt := cnt + 1",
            "out[0] := 99\n                cnt := cnt + 1",
        )
        for tag, bad_txt in (("nested_bad_after", src_bad), ("nested_bad_inside", src_bad_inner)):
            for arch in ARCHES:
                with self.assertRaises(ode_audit.PackProofError, msg=f"{tag} {arch}"):
                    self._pack(tag, bad_txt, "count_into_out", arch)

    def test_07_for_post_store_advances_carried_writes_across_trailing_loop(self):
        # Regression (Crucible 14 `zstd_huffman_literals` `make_column` & `rank_table`):
        # when an outer `for` loop writes `out[i]` BEFORE a trailing read-only inner loop,
        # carry `writes out[.. (i + step)] = ...` onto that inner loop (both x86_64 and arm64).
        src_ok = """
def sum_prefix(a, k) {
    if k == 0 then 0
    else sum_prefix(a, k - 1) + a[k - 1]
}

def fill_step1(a) { [a[i] for i in 0..4] }

fn write_then_scan(out: 4 bytes, a: 4 bytes) -> u64
    requires disjoint(out, a, 1)
    ensures out = fill_step1(a)
    trace depends on a
{
    var acc: u64 := 0
    for i in 0..4
        maintains acc <= i * 1020
        writes out[.. i] = fill_step1(a)
    {
        out[i] := a[i]
        var s: u64 := 0
        for k in 0..4
            maintains i < 4, s <= k * 255, s == sum_prefix(a, k)
        {
            s := s + a[k]
        }
        acc := acc + s
    }
    return acc
}
"""
        # Positive: verify `ensures out = fill_step1(a)` (void fn, since byte-writing fns are void)
        src_void = src_ok.replace("-> u64\n", "").replace("    return acc\n", "")
        self._assert_shown("post_store_step1", src_void, "write_then_scan")

        # Positive with `step 2` and 2 stores before trailing read-only loop:
        src_step2 = """
def fill_step2(a) { [a[i] for i in 0..4] }

fn write_pair_then_scan(out: 4 bytes, a: 4 bytes)
    requires disjoint(out, a, 1)
    ensures out = fill_step2(a)
    trace depends on a
{
    for i in 0..4 step 2
        writes out[.. i] = fill_step2(a)
    {
        out[i] := a[i]
        out[i + 1] := a[i + 1]
        var dummy: u64 := 0
        for k in 0..4
            maintains i < 4, dummy <= k * 255
        {
            dummy := dummy + a[k]
        }
    }
}
"""
        self._assert_shown("post_store_step2", src_step2, "write_pair_then_scan")

        # Negative: omitting `out[i + 1]` before trailing loop must still be refused!
        src_missing = src_step2.replace("        out[i + 1] := a[i + 1]\n", "")
        for arch in ARCHES:
            with self.assertRaises(ode_audit.PackProofError, msg=f"post_store_missing {arch}"):
                self._pack("post_store_missing", src_missing, "write_pair_then_scan", arch)

        # Post-loop mutation & conditional-store regressions (`bugs_gpt62sol`, `wirth_2a_delta`):
        # (a) when a variable (`x`) in `writes` RHS is mutated AFTER a trailing read-only loop,
        #     the lowerer must NOT synthesize a premature `writes out[.. (i + 1)] = fill_x(x)` on it;
        # (b) when the store to `out` is inside an `if`, it must NOT be treated as unconditional coverage.
        import ode_hl
        for tag, body_snippet in (
            (
                "post_loop_mut",
                "    var x: u64 := 0\n"
                "    for i in 0..1\n"
                "        maintains x == i\n"
                "        writes out[.. i] = fill_x(x)\n"
                "    {\n"
                "        out[i] := 1\n"
                "        var dummy: u64 := 0\n"
                "        for k in 0..4\n"
                "            maintains i < 1, x == i, dummy <= k * 255\n"
                "        {\n"
                "            dummy := dummy + a[k]\n"
                "        }\n"
                "        x := 1\n"
                "    }\n",
            ),
            (
                "cond_store",
                "    for i in 0..1\n"
                "        writes out[.. i] = fill_x(1)\n"
                "    {\n"
                "        if a[0] == 0 { out[i] := 1 }\n"
                "        var dummy: u64 := 0\n"
                "        for k in 0..4\n"
                "            maintains i < 1, dummy <= k * 255\n"
                "        {\n"
                "            dummy := dummy + a[k]\n"
                "        }\n"
                "    }\n",
            ),
        ):
            for arch in ARCHES:
                res = ode_hl.lower_hl_block(
                    tag, "out: 1 bytes, a: 4 bytes", body_snippet.splitlines(), 1, arch,
                    writable_bufs={"out"},
                )
                loops = res["loops"]
                self.assertEqual(len(loops), 2, f"{tag}/{arch}")
                self.assertEqual(loops[1]["writes"], [], f"{tag}/{arch} must not advance writes prematurely")


if __name__ == "__main__":
    unittest.main()
