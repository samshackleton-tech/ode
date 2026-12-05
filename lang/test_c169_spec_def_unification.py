#!/usr/bin/env python3
"""Causal tests for Commit 169: structural alpha-equivalent spec `def`/`const` unification.

When a caller imports a hash-pinned module (`use alias = "<52-char-blake3>"`), any imported
`def` or `const` whose alpha-normalized AST (De Bruijn parameters, local binders, self-recursion,
and bottom-up callee equivalence) is structurally identical to a root or earlier imported
`def`/`const` unifies automatically with zero changes to Bob's verifiers (`odeverify`, `verify2`).

Non-identical `def`s sharing the same name stay strictly separated (closed local namespaces).
"""
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for p in ("lang", "core", "proof-core", "kcheck"):
    sys.path.insert(0, os.path.join(ROOT, p))

import ode_audit
import ode_canon
import ode_unified

STD_CHACHA20_HASH = "24yyo5fjzzn5ysgcjqi657ngrneqwmksb7strghbztbeharly4qa"
STD_POLY1305_HASH = "o63rx4375dfyn2t5iap6xph772nhb22woenpxwdj36r65nlxsxoa"
CHACHA_SPEC_HASH = "yj67ehtjkbkjlab72wt5jfllmensvh7oylp2pzva4i3isclrtxkq"


def _file_hash(path):
    with open(path, "rb") as f:
        return ode_canon.blake3_b32(f.read())


class SpecDefUnificationTests(unittest.TestCase):
    def test_01_alpha_equiv_renamed_recursive_and_const_topo_both_arches(self):
        """Different names & param names + self-recursion + dependent consts unify cleanly."""
        lib_src = """\
const LIB_K = 7
const LIB_K2 = 10

def step_fn(a) {
    (a + LIB_K2) + 1
}

def rec_acc(n) {
    if n == 0 then 0 else step_fn(n) + rec_acc(n - 1)
}

fn compute_rec(n: u64) -> u64
    requires n <= 10
    returns rec_acc(n) below 10000
    trace depends on n
{
    var i: u64 := 0
    var acc: u64 := 0
    while i < n
        maintains i <= n
        maintains acc == rec_acc(i)
        maintains acc <= 100 * i
        decreases n - i
    {
        i := i + 1
        acc := acc + (i + 11)
    }
    return acc
}
"""
        with tempfile.TemporaryDirectory() as td:
            lib_path = os.path.join(td, "mod_a.ode")
            with open(lib_path, "w") as f:
                f.write(lib_src)
            lib_hash = _file_hash(lib_path)

            # Root uses DIFFERENT names (ROOT_K, ROOT_K2, my_step, my_rec) & param names (z, m).
            root_src = f"""\
use moda = "{lib_hash}"

const ROOT_K = 7
const ROOT_K2 = 10

def my_step(z) {{
    (z + ROOT_K2) + 1
}}

def my_rec(m) {{
    if m == 0 then 0 else my_step(m) + my_rec(m - 1)
}}

fn caller(n: u64) -> u64
    requires n <= 10
    returns my_rec(n) below 10000
    trace depends on n
    stack 1024
{{
    return moda.compute_rec(n)
}}
"""
            root_path = os.path.join(td, "caller.ode")
            with open(root_path, "w") as f:
                f.write(root_src)

            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        root_path, None,
                        os.path.join(td, f"caller_{arch}.o"),
                        os.path.join(td, f"caller_{arch}.proof"),
                        fn_name="caller", target=arch, c_abi=True,
                        verifier="both", stores=[td],
                    )
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"], arch)
                    self.assertTrue(res["verifiers"]["verify2"]["ok"], arch)

    def test_02_non_identical_same_name_stays_isolated(self):
        """Closed local namespaces: same name with different body MUST NOT unify."""
        lib_src = """\
def bump(x) { x + 1 }

fn do_bump(x: u64) -> u64
    requires x < 1000
    returns bump(x) below 2000
    trace depends on x
{
    return x + 1
}
"""
        with tempfile.TemporaryDirectory() as td:
            lib_path = os.path.join(td, "lib_bump.ode")
            with open(lib_path, "w") as f:
                f.write(lib_src)
            lib_hash = _file_hash(lib_path)

            root_src = f"""\
use lb = "{lib_hash}"

def bump(x) {{ x + 2 }}

fn wrong_caller(x: u64) -> u64
    requires x < 1000
    returns bump(x) below 2000
    trace depends on x
{{
    return lb.do_bump(x)
}}
"""
            root_path = os.path.join(td, "wrong.ode")
            with open(root_path, "w") as f:
                f.write(root_src)

            with self.assertRaises(ode_audit.PackProofError):
                ode_audit.pack_verified(
                    root_path, None,
                    os.path.join(td, "wrong.o"),
                    os.path.join(td, "wrong.proof"),
                    fn_name="wrong_caller", target="x86_64", c_abi=True,
                    verifier="both", stores=[td],
                )

    def test_03_std_chacha20_unifies_with_chacha20_poly1305_spec_both_arches(self):
        """Importing `std/chacha20.ode` directly satisfies `chacha20_poly1305_spec.ode`'s `cc_ks_byte`
        with zero re-implementation and zero 20-round unfolding on both ISAs."""
        root_src = f"""\
use spec = "{CHACHA_SPEC_HASH}"
use cc   = "{STD_CHACHA20_HASH}"

fn ks_byte_via_std(kn: knn bytes, knn: number, ctr: u64, idx: u64) -> u64
    requires knn >= 44, knn <= 44, ctr < 4294967296, idx < 64
    returns spec.cc_ks_byte(kn, ctr, idx) below 256
    trace depends on knn, ctr, idx
{{
    return cc.cc_ks_byte_fn(kn, knn, ctr, idx)
}}
"""
        tasks_dir = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
        std_dir = os.path.join(ROOT, "std")
        with tempfile.TemporaryDirectory() as td:
            root_path = os.path.join(td, "use_std_cc.ode")
            with open(root_path, "w") as f:
                f.write(root_src)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        root_path, None,
                        os.path.join(td, f"cc_{arch}.o"),
                        os.path.join(td, f"cc_{arch}.proof"),
                        fn_name="ks_byte_via_std", target=arch, c_abi=True,
                        verifier="both", stores=[tasks_dir, std_dir],
                    )
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"], arch)
                    self.assertTrue(res["verifiers"]["verify2"]["ok"], arch)

    def test_04_std_poly1305_unifies_with_chacha20_poly1305_spec_both_arches(self):
        """Importing `std/poly1305.ode` directly satisfies `chacha20_poly1305_spec.ode`'s `poly_spec`
        (`add_mod_p_w`) across a transitive diamond import on both ISAs."""
        poly_spec_hash = "4zguuwegl2ssr35huvhg7xnnqv4tbuzwffjejhreuz4ipvvxefsa"
        root_src = f"""\
use pspec = "{poly_spec_hash}"
use poly  = "{STD_POLY1305_HASH}"

fn add_limb_via_std(
    a0: u64, a1: u64, a2: u64,
    b0: u64, b1: u64,
    which: u64
) -> u64
    requires a0 < 17592186044416, a1 < 17592186044416, a2 < 4398046511104,
             b0 < 17592186044416, b1 < 17592186044416,
             which < 2
    returns pspec.add_mod_p_w(a0, a1, a2, b0, b1, 0, which) below 17592186044416
    trace depends on which
    stack 512
{{
    return poly.add_mod_p_w_fn(a0, a1, a2, b0, b1, 0, which)
}}
"""
        tasks_dir = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
        std_dir = os.path.join(ROOT, "std")
        with tempfile.TemporaryDirectory() as td:
            root_path = os.path.join(td, "use_std_poly.ode")
            with open(root_path, "w") as f:
                f.write(root_src)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        root_path, None,
                        os.path.join(td, f"poly_{arch}.o"),
                        os.path.join(td, f"poly_{arch}.proof"),
                        fn_name="add_limb_via_std", target=arch, c_abi=True,
                        verifier="both", stores=[tasks_dir, std_dir],
                    )
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"], arch)
                    self.assertTrue(res["verifiers"]["verify2"]["ok"], arch)

    def test_05_audit38_binder_capture_shadowing_and_range_bounds(self):
        """Crucible Audit 38 causal regressions for `_unify_identical_spec_defs`:
        (a) Never capture imported references under a local binder sharing a root name (`def g(K) { m1__K }`).
        (b) Monotonic binder IDs prevent shadowing collisions (`set x = 10; set y = 20; x` vs `y`).
        (c) Range upper bounds (`0..m1__N`) are rewritten while member access (`.m1__N`) is untouched.
        """
        # (a) Binder capture guard: `def g(K) { m1__K }` MUST keep `m1__K` un-captured.
        blocks_a = ["const K = 7", "const m1__K = 7", "def g(K) {\n    m1__K\n}"]
        out_a = ode_unified._unify_identical_spec_defs(blocks_a, {"K", "g"}, [], [], [], {})
        joined_a = "\n".join(out_a)
        self.assertIn("m1__K", joined_a, f"binder capture rewrote m1__K -> K: {out_a}")

        # (b) Shadowing binder-ID distinctness: rebinding param `x` then binding `y` MUST NOT unify.
        blocks_b = [
            "def m1__f(x) {\n    let x = 10\n    let y = 20\n    x\n}",
            "def m2__f(x) {\n    let x = 10\n    let y = 20\n    y\n}",
        ]
        out_b = ode_unified._unify_identical_spec_defs(blocks_b, set(), [], [], [], {})
        self.assertEqual(len(out_b), 2, f"shadowed locals falsely unified: {out_b}")

        # (c) Compact range bound `0..m1__N` IS rewritten while `.m1__N` stays untouched.
        blocks_c = [
            "const N = 8",
            "const m1__N = 8",
            "def m1__rng(b) {\n    [b[i] for i in 0..m1__N]\n}",
        ]
        out_c = ode_unified._unify_identical_spec_defs(blocks_c, {"N"}, [], [], [], {})
        joined_c = "\n".join(out_c)
        self.assertIn("0..N]", joined_c, f"range upper bound 0..m1__N missed: {out_c}")
        self.assertNotIn("0..m1__N", joined_c)


if __name__ == "__main__":
    unittest.main()
