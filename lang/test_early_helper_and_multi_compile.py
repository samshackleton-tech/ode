"""Causal tests for Commit 4 (Study 06 validated winners: T2 + T4b):
1. Entry-first + all-reachable-helpers concrete pre-filter (`lang/ode_audit.py`):
   - Catches concrete bugs in private `calling` helpers even when the entry function passes
     random probes (e.g. helper called only under a narrow guard).
   - Reports multiple concretely failing helpers in one turn via `also_failures`.
   - Preserves entry-first attribution when the entry function itself fails concretely.
   - Zero false positives on valid multi-function bundles (`shown` by both `odeverify` and
     `ode-verify2` on both x86-64 and AArch64).
2. Multi-error compile reporting (`lang/ode_unified.py`, `lang/hl_inline.py`):
   - Collects and reports contract validation errors across all `fn`s in one turn.
   - Collects and reports all multi-split `inline fn` errors in one turn (deduplicated per inline).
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
import ode_tool
import ode_unified

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")


class EarlyHelperAndMultiCompileTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_early_c4_")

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

    def test_01_helper_concrete_bug_caught_when_entry_passes_probes(self):
        # Entry only calls `bad_h` when `x == 123456`, so entry passes random probes,
        # while `bad_h` itself disagrees with its contract on every input.
        src = """\
def h_spec(x) { x + 1 }
def top_spec(x) { if x == 123456 then h_spec(x) else x }

fn bad_h(x: number) -> u64
    requires x < 1000000
    returns h_spec(x)
    trace depends on x
{
    return x + 2
}

fn entry_fn(x: number) -> u64
    requires x < 1000000
    returns top_spec(x)
    trace depends on x
    stack 32
{
    if x == 123456 {
        return bad_h(x)
    }
    return x
}
"""
        for arch in ARCHES:
            with self.assertRaises(ode_audit.PackProofError, msg=arch) as ctx:
                self._pack("rare_helper_bug", src, "entry_fn", arch)
            exc = ctx.exception
            self.assertEqual(exc.fn_sym, "bad_h", arch)
            self.assertIn("refused with a proof: concrete execution disagrees with contract", exc.reason, arch)
            self.assertIn("counterexample (bad_h", exc.extra_note, arch)

    def test_02_multiple_buggy_helpers_reported_together(self):
        src = """\
def h1_spec(x) { x + 1 }
def h2_spec(x) { x + 2 }
def top_spec(x) {
    if x == 123456 then h1_spec(x)
    else if x == 654321 then h2_spec(x)
    else x
}

fn bad_h1(x: number) -> u64
    requires x < 1000000
    returns h1_spec(x)
    trace depends on x
{
    return x + 9
}

fn bad_h2(x: number) -> u64
    requires x < 1000000
    returns h2_spec(x)
    trace depends on x
{
    return x + 8
}

fn entry_fn(x: number) -> u64
    requires x < 1000000
    returns top_spec(x)
    trace depends on x
    stack 32
{
    if x == 123456 { return bad_h1(x) }
    if x == 654321 { return bad_h2(x) }
    return x
}
"""
        for arch in ARCHES:
            with self.assertRaises(ode_audit.PackProofError, msg=arch) as ctx:
                self._pack("two_bad_helpers", src, "entry_fn", arch)
            exc = ctx.exception
            self.assertEqual(exc.fn_sym, "bad_h1", arch)
            self.assertIn("refused with a proof: concrete execution disagrees with contract", exc.reason, arch)
            also_syms = [a["fn_sym"] for a in exc.also_failures]
            self.assertIn("bad_h2", also_syms, arch)
            diag = ode_tool.format_also_proof_failures(
                exc.also_failures, target=exc.target, spec_text=exc.spec_text,
            )
            self.assertIn("- fn `bad_h2`", diag, arch)
            self.assertIn("refused with a proof: concrete execution disagrees with contract", diag, arch)

    def test_03_entry_concrete_bug_stays_primary_with_helper_in_also(self):
        src = """\
def h_spec(x) { x + 1 }
def top_spec(x) { h_spec(x) + 1 }

fn bad_h(x: number) -> u64
    requires x < 1000000
    returns h_spec(x)
    trace depends on x
{
    return x + 5
}

fn entry_fn(x: number) -> u64
    requires x < 1000000
    returns top_spec(x)
    trace depends on x
    stack 32
{
    return bad_h(x) + 1
}
"""
        for arch in ARCHES:
            with self.assertRaises(ode_audit.PackProofError, msg=arch) as ctx:
                self._pack("entry_and_helper_bad", src, "entry_fn", arch)
            exc = ctx.exception
            self.assertEqual(exc.fn_sym, "entry_fn", arch)
            self.assertIn("refused with a proof: concrete execution disagrees with contract", exc.reason, arch)
            self.assertIn("bad_h", [a["fn_sym"] for a in exc.also_failures], arch)

    def test_04_valid_multi_fn_bundle_shown_both_verifiers(self):
        src = """\
def h_spec(x) { x + 1 }
def top_spec(x) { h_spec(x) + 2 }

fn good_h(x: number) -> u64
    requires x < 1000000
    returns h_spec(x) below 1000001
    trace depends on x
{
    return x + 1
}

fn entry_fn(x: number) -> u64
    requires x < 1000000
    returns top_spec(x)
    trace depends on x
    stack 32
{
    return good_h(x) + 2
}
"""
        for arch in ARCHES:
            res = self._pack("valid_bundle", src, "entry_fn", arch)
            self.assertEqual(
                (res["verdict"], sorted(res["verifiers"]), [v["ok"] for v in res["verifiers"].values()]),
                ("shown", sorted(VERIFIERS), [True, True]),
                arch,
            )

    def test_05_multi_fn_contract_errors_reported_together(self):
        # Six distinct contract validation errors across six `fn`s in one file:
        # all six must be collected and reported together in a single UnifiedErr!
        src = """\
fn f_ret(x: number) -> f64
    returns x
{
    return x
}

fn f_u8_noret(x: number) -> u8
    requires x < 10
{
    return x
}

fn f_len(buf: n bytes) -> u64
    returns 0
{
    return 0
}

fn f_dec(x: number, y: number) -> u64
    decreases x - y
    returns 0
{
    return 0
}

fn f_ens_ret(x: number) -> u64
    ensures ret == x
{
    return x
}

fn f_ens_bool(x: number) -> u64
    ensures x < 10
    returns x
{
    return x
}

fn f_empty(x: number) -> u64
{
    return x
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(src, src="<contracts>", c_abi_fn="f_empty")
        msg = str(ctx.exception)
        for nm in ("f_ret", "f_u8_noret", "f_len", "f_dec", "f_ens_ret", "f_ens_bool", "f_empty"):
            self.assertIn(f"`fn {nm}`", msg)
        self.assertEqual(msg.count("also, in fn `"), 6)

    def test_06_multi_split_inline_fns_reported_together(self):
        # Two distinct multi-split inline helpers each called 3 times without `returns`:
        # both must be reported in one UnifiedErr, each exactly once.
        src = """\
inline fn inl_a(x: u64) -> u64 {
    return select(x == 1, 10, select(x == 2, 20, 30))
}

inline fn inl_b(x: u64) -> u64 {
    return select(x == 3, 40, select(x == 4, 50, 60))
}

fn top(x: number) -> u64
    requires x < 100
    returns 0
    trace depends on x
{
    let a := inl_a(x) + inl_a(x + 1) + inl_a(x + 2)
    let b := inl_b(x) + inl_b(x + 1) + inl_b(x + 2)
    return (a + b) & 0
}
"""
        for arch in ARCHES:
            with self.assertRaises(ode_unified.UnifiedErr, msg=arch) as ctx:
                ode_unified.target_source_view(ode_unified.parse_unified(src, src="<inls>", c_abi_fn="top"), arch, "<inls>")
            msg = str(ctx.exception)
            self.assertIn("inline fn `inl_a`", msg, arch)
            self.assertIn("inline fn `inl_b`", msg, arch)
            self.assertEqual(msg.count("inline fn `inl_a`"), 1, arch)
            self.assertEqual(msg.count("inline fn `inl_b`"), 1, arch)


if __name__ == "__main__":
    unittest.main()
