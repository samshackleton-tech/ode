#!/usr/bin/env python3
"""Causal tests for content-addressed per-function verified proof reuse (`proof_cache.py`)."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "lang"), os.path.join(ROOT, "kcheck")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_audit
import ode_canon
import proof_cache
import prove


MOD_A_SRC = """spec fn step_val(x: nat) -> nat { (x + 7) % 256 }
spec fn two_step(x: nat) -> nat { step_val(step_val(x)) }
spec fn sum_steps(x: nat, n: nat) -> nat
    decreases n
{
    if n == 0 { 0 } else { sum_steps(x, n - 1) + step_val((x + n - 1) % 256) }
}

fn step_fn(x: u8) -> u8
    ensures result == step_val(x)
{
    return (x + 7) & 255
}

fn two_step_fn(x: u8) -> u8
    ensures result == two_step(x)
{
    let t: u8 = step_fn(x)
    return step_fn(t)
}

fn sum_steps_fn(x: u8, n: vartime u64 in 0..=16) -> u64 in 0..10000
    ensures result == sum_steps(x, n)
{
    var acc: u64 := 0
    var i: u64 := 0
    while i < n
        invariant i <= n, acc == sum_steps(x, i), acc <= i * 255
        decreases n - i
    {
        let s: u8 = step_fn((x + i) & 255)
        acc := acc + s
        i := i + 1
    }
    return acc
}
"""


class TestProofCache(unittest.TestCase):
    def test_01_cross_module_content_addressed_reuse_under_renumbering(self):
        """Imported `use alias = "<52>"` functions (incl. loop invariants referencing spec fns)
        hit proof cache even when helper/def indices shift across modules."""
        with tempfile.TemporaryDirectory(prefix="t_pcache_") as td:
            cache_dir = os.path.join(td, "cache")
            mod_a_path = os.path.join(td, "mod_a.ode")
            with open(mod_a_path, "w", encoding="utf-8") as f:
                f.write(MOD_A_SRC)
            mod_a_b3 = ode_canon.blake3_b32(MOD_A_SRC.encode("utf-8"))

            mod_b_src = f'''\
use a = "{mod_a_b3}"

spec fn extra_shift(y: nat) -> nat {{ (y + 3) % 256 }}
spec fn combined(x: nat, n: nat) -> nat {{ extra_shift(a.two_step(x)) + a.sum_steps(x, n) }}

fn bump3(y: u8) -> u8
    ensures result == extra_shift(y)
{{
    return (y + 3) & 255
}}

extern "C" fn entry_b(x: u8, n: vartime u64 in 0..=16) -> u64 in 0..20000
    ensures result == combined(x, n)
{{
    let t: u8 = a.two_step_fn(x)
    let u: u8 = bump3(t)
    let s: u64 = a.sum_steps_fn(x, n)
    return u + s
}}
'''
            mod_c_src = f'''\
use a = "{mod_a_b3}"

spec fn pad1(z: nat) -> nat {{ (z + 1) % 256 }}
spec fn pad2(z: nat) -> nat {{ pad1(z) + 2 }}
spec fn combined_c(x: nat, n: nat) -> nat {{ pad2(a.two_step(x)) + a.sum_steps(x, n) }}

extern "C" fn entry_c(x: u8, n: vartime u64 in 0..=16) -> u64 in 0..20000
    ensures result == combined_c(x, n)
{{
    let t: u8 = a.two_step_fn(x)
    let u: u64 = ((t + 1) & 255) + 2
    let s: u64 = a.sum_steps_fn(x, n)
    return u + s
}}
'''
            mod_b_path = os.path.join(td, "mod_b.ode")
            mod_c_path = os.path.join(td, "mod_c.ode")
            with open(mod_b_path, "w", encoding="utf-8") as f:
                f.write(mod_b_src)
            with open(mod_c_path, "w", encoding="utf-8") as f:
                f.write(mod_c_src)

            old_env = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = cache_dir
            try:
                for arch in ("x86_64", "arm64"):
                    with self.subTest(arch=arch):
                        res_a = ode_audit.pack_verified(
                            mod_a_path,
                            os.path.join(td, f"a_{arch}.o"),
                            fn_name="sum_steps_fn", target=arch, c_abi=True,
                            verifier="both", stores=[td],
                        )
                        self.assertEqual(res_a["verdict"], "shown")

                        hits_before_b = prove.CACHE_STATS["hits"]
                        res_b = ode_audit.pack_verified(
                            mod_b_path,
                            os.path.join(td, f"b_{arch}.o"),
                            fn_name="entry_b", target=arch, c_abi=True,
                            verifier="both", stores=[td],
                        )
                        self.assertEqual(res_b["verdict"], "shown")
                        self.assertGreaterEqual(prove.CACHE_STATS["hits"] - hits_before_b, 1)

                        hits_before_c = prove.CACHE_STATS["hits"]
                        res_c = ode_audit.pack_verified(
                            mod_c_path,
                            os.path.join(td, f"c_{arch}.o"),
                            fn_name="entry_c", target=arch, c_abi=True,
                            verifier="both", stores=[td],
                        )
                        self.assertEqual(res_c["verdict"], "shown")
                        hits_c = prove.CACHE_STATS["hits"] - hits_before_c
                        self.assertGreaterEqual(hits_c, 3, f"{arch}: got {hits_c} hits")
            finally:
                if old_env is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_env

    def test_02_poisoned_cache_entry_rejected_and_reproved_cleanly(self):
        with tempfile.TemporaryDirectory(prefix="t_pcache_bad_") as td:
            cache_dir = os.path.join(td, "cache")
            mod_a_path = os.path.join(td, "mod_a.ode")
            with open(mod_a_path, "w", encoding="utf-8") as f:
                f.write(MOD_A_SRC)
            old_env = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = cache_dir
            try:
                res1 = ode_audit.pack_verified(
                    mod_a_path,
                    os.path.join(td, "a1.o"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(res1["verdict"], "shown")
                cached_files = [
                    os.path.join(cache_dir, fn)
                    for fn in os.listdir(cache_dir) if fn.endswith(".proof")
                ]
                self.assertGreaterEqual(len(cached_files), 2)
                for cf in cached_files:
                    with open(cf, "w", encoding="utf-8") as f:
                        f.write("t dead\n")
                hits_before = prove.CACHE_STATS["hits"]
                res2 = ode_audit.pack_verified(
                    mod_a_path,
                    os.path.join(td, "a2.o"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(res2["verdict"], "shown")
                self.assertEqual(prove.CACHE_STATS["hits"], hits_before)
            finally:
                if old_env is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_env

    def test_03_code_change_invalidates_cache_key(self):
        with tempfile.TemporaryDirectory(prefix="t_pcache_inv_") as td:
            cache_dir = os.path.join(td, "cache")
            p1 = os.path.join(td, "m1.ode")
            p2 = os.path.join(td, "m2.ode")
            with open(p1, "w", encoding="utf-8") as f:
                f.write(MOD_A_SRC)
            with open(p2, "w", encoding="utf-8") as f:
                f.write(MOD_A_SRC.replace("7", "9"))
            old_env = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = cache_dir
            try:
                r1 = ode_audit.pack_verified(
                    p1, os.path.join(td, "m1.o"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(r1["verdict"], "shown")
                hits_before = prove.CACHE_STATS["hits"]
                r2 = ode_audit.pack_verified(
                    p2, os.path.join(td, "m2.o"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(r2["verdict"], "shown")
                self.assertEqual(prove.CACHE_STATS["hits"], hits_before)
            finally:
                if old_env is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_env

    def test_04_audit35_symlink_utf8_size_and_atomic_store(self):
        with tempfile.TemporaryDirectory(prefix="t_pcache_a35_") as td:
            cdir = os.path.join(td, "cache")
            fake_bin = os.path.join(td, "fake_odeprove.sh")
            with open(fake_bin, "w", encoding="utf-8") as f:
                f.write("#!/bin/sh\necho shown\n")
            os.chmod(fake_bin, 0o700)

            proof_cache.store(cdir, "k_ok", {}, ["t done"])
            self.assertEqual(os.stat(cdir).st_mode & 0o777, 0o700)
            self.assertEqual(os.stat(os.path.join(cdir, "k_ok.proof")).st_mode & 0o777, 0o600)
            self.assertEqual(os.listdir(cdir), ["k_ok.proof"])
            self.assertEqual(
                proof_cache.lookup_verified(cdir, "k_ok", {}, fake_bin, "/no/tab", "/no/stmt", "f"),
                ["t done"],
            )

            target = os.path.join(td, "outside.txt")
            with open(target, "w", encoding="utf-8") as f:
                f.write("t done\n")
            os.symlink(target, os.path.join(cdir, "k_sym.proof"))
            self.assertIsNone(proof_cache.lookup_verified(cdir, "k_sym", {}, fake_bin, "/no/tab", "/no/stmt", "f"))

            with open(os.path.join(cdir, "k_badutf8.proof"), "wb") as f:
                f.write(b"\xff\xfe\xfd\n")
            self.assertIsNone(proof_cache.lookup_verified(cdir, "k_badutf8", {}, fake_bin, "/no/tab", "/no/stmt", "f"))

            with open(os.path.join(cdir, "k_big.proof"), "wb") as f:
                f.write(b"a" * (proof_cache._MAX_CACHE_ENTRY_BYTES + 16))
            self.assertIsNone(proof_cache.lookup_verified(cdir, "k_big", {}, fake_bin, "/no/tab", "/no/stmt", "f"))

    def test_05_verifier_binary_fingerprint_invalidates_key(self):
        with tempfile.TemporaryDirectory(prefix="t_pcache_vfp_") as td:
            v1 = os.path.join(td, "odeverify_v1")
            v2 = os.path.join(td, "odeverify_v2")
            with open(v1, "wb") as f:
                f.write(b"verifier-build-1")
            with open(v2, "wb") as f:
                f.write(b"verifier-build-2")
            stmt = proof_cache.key_inputs(["fn f", "machine x86_64", "i 0 1 ret", "returns (num 0)"])
            orig_bin = proof_cache._VERIFY_BIN
            try:
                proof_cache._VERIFIER_FP_CACHE.clear()
                proof_cache._VERIFY_BIN = v1
                k1, _, _ = proof_cache.build_fn_key(stmt, "f", "", "x86.tab")
                proof_cache._VERIFIER_FP_CACHE.clear()
                proof_cache._VERIFY_BIN = v2
                k2, _, _ = proof_cache.build_fn_key(stmt, "f", "", "x86.tab")
                self.assertNotEqual(k1, k2)
            finally:
                proof_cache._VERIFY_BIN = orig_bin
                proof_cache._VERIFIER_FP_CACHE.clear()


    def test_key_binds_parameters_not_permissions_registers_or_opcodes(self):
        def key(*lines):
            index = proof_cache.key_inputs(['fn f', 'i 0 1 .ret', *lines])
            return proof_cache.build_fn_key(index, 'f', '', 'x86.tab')[0]

        # In `arg out out 8`, only the first `out` names the argument.
        self.assertEqual(key('arg buf out 8'), key('arg out out 8'))
        self.assertNotEqual(key('arg out out 8'), key('arg fixed fixed 8'))
        self.assertNotEqual(key('arg out out 8'), key('arg inout inout 8'))
        self.assertEqual(key('arg bytes bytes count', 'arg count number'),
                         key('arg buf bytes number', 'arg number number'))
        self.assertEqual(key('arg rax number', 'retreg rax', 'returns (name rax)'),
                         key('arg name number', 'retreg rax', 'returns (name name)'))
        self.assertNotEqual(key('arg rax number', 'retreg rax'), key('arg rcx number', 'retreg rcx'))
        self.assertEqual(key('arg sha number', 'needsif sha sha 1'),
                         key('arg bit number', 'needsif sha bit 1'))
        self.assertNotEqual(key('arg sha number', 'needsif sha sha 1'),
                            key('arg crc number', 'needsif crc crc 1'))

    def test_a_place_reaches_definitions_by_use_not_by_spelling(self):
        rows = ['fn f', 'i 0 1 .ret', 'arg n number', 'stack 0']
        site = 'check +0x0 {\n    fact n <= limit(n)\n}\n'

        def key(*extra, bound=2):
            index = proof_cache.key_inputs([*rows, f'def limit x = (num {bound})', *extra])
            return proof_cache.build_fn_key(index, 'f', site, 'x86.tab')[0]

        self.assertEqual(key(), key('def fact x = (name x)', 'def n x = (name x)'))
        self.assertNotEqual(key(), key(bound=3))

    def test_bare_annotation_constant_follows_its_definition(self):
        def key(name, value, parameter='n'):
            rows = ['fn f', 'i 0 1 .ret', f'arg {parameter} number', f'def {name} = (num {value})']
            site = 'check +0x0 {\n    fact ' + parameter + ' <= ' + name + '\n}\n'
            return proof_cache.build_fn_key(proof_cache.key_inputs(rows), 'f', site, 'x86.tab')[0]

        self.assertEqual(key('Limit', 8), key('C0', 8))
        self.assertNotEqual(key('Limit', 8), key('Limit', 9))
        self.assertEqual(key('n', 8), key('n', 9))  # the parameter shadows the constant

        def local(value):
            rows = ['fn f', 'i 0 1 .ret', f'def limit = (num {value})']
            site = 'check +0x0 {\n    name limit = rax\n    fact limit <= 8\n}\n'
            return proof_cache.build_fn_key(proof_cache.key_inputs(rows), 'f', site, 'x86.tab')[0]

        self.assertEqual(local(7), local(8))

    def test_only_branch_operands_can_introduce_a_callee(self):
        def key(machine, op, fn, param, access, extra=()):
            rows = [f'fn {fn}', f'arg {param} {access} 8', 'fn g', *machine,
                    f'i 0 4 {op} {fn}', 'stack 32', *extra]
            return proof_cache.build_fn_key(proof_cache.key_inputs(rows), 'g', '', 'test.tab')[0]

        for arch, ops in [([], ['.call', '.jmp']), (['machine arm64'], ['.bl', '.b'])]:
            for op in ops:
                with self.subTest(op=op):
                    plain = key(arch, op, 'callee', 'buf', 'out')
                    self.assertEqual(plain, key(arch, op, 'i', 'out', 'out'))
                    self.assertEqual(plain, key(arch, op, 'callee', 'buf', 'out',
                                                ['fn i', 'stack 16', 'fn arm64', 'stack 64']))
                    self.assertNotEqual(plain, key(arch, op, 'callee', 'buf', 'fixed'))

    def test_binders_do_not_capture_names_or_relabel_fields(self):
        def shape(args,body):
            return proof_cache._definition_shape('def point ' + args + ' = ' + body)
        a = shape('lower x', '(each (call x (name x)) x (name lower) (name x))')
        b = shape('first last', '(each (call x (name i)) i (name first) (name last))')
        self.assertEqual(a, b)
        self.assertNotEqual(a, shape('first last', '(each (call x (name last)) i (name first) (name last))'))
        self.assertNotEqual(a, shape('first last', '(each (call i (name i)) i (name first) (name last))'))
        let = shape('x', '(let y (name x) (record (x (name y))))')
        self.assertEqual(let, shape('tmp', '(let n (name tmp) (record (x (name n))))'))
        self.assertNotEqual(let, shape('tmp', '(let n (name tmp) (record (tmp (name n))))'))


if __name__ == "__main__":
    unittest.main()
