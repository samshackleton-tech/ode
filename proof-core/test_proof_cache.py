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


MOD_A_SRC = """\
def step_val(x) { (x + 7) % 256 }
def two_step(x) { step_val(step_val(x)) }
def sum_steps(x, n) {
    if n == 0 then 0 else sum_steps(x, n - 1) + step_val((x + n - 1) % 256)
}

fn step_fn(x: u64) -> u64
    requires x < 256
    returns step_val(x) below 256
    trace depends on nothing
{
    return (x + 7) & 255
}

fn two_step_fn(x: u64) -> u64
    requires x < 256
    returns two_step(x) below 256
    trace depends on nothing
{
    let t: u64 := step_fn(x)
    return step_fn(t)
}

fn sum_steps_fn(x: u64, n: u64) -> u64
    requires x < 256
    requires n <= 16
    returns sum_steps(x, n) below 10000
    trace depends on n
{
    var acc: u64 := 0
    var i: u64 := 0
    while i < n
        maintains i <= n
        maintains acc == sum_steps(x, i)
        maintains acc <= i * 255
        decreases n - i
    {
        let s: u64 := step_fn((x + i) & 255)
        acc := acc + s
        i := i + 1
    }
    return acc
}
"""


class TestProofCache(unittest.TestCase):
    def test_01_cross_module_content_addressed_reuse_under_renumbering(self):
        """Imported `use alias = "<52>"` functions (incl. loop invariants referencing defs)
        hit proof cache even when helper/def indices shift across modules."""
        with tempfile.TemporaryDirectory(prefix="t_pcache_") as td:
            cache_dir = os.path.join(td, "cache")
            mod_a_path = os.path.join(td, "mod_a.ode")
            with open(mod_a_path, "w", encoding="utf-8") as f:
                f.write(MOD_A_SRC)
            mod_a_b3 = ode_canon.blake3_b32(MOD_A_SRC.encode("utf-8"))

            mod_b_src = f'''\
use a = "{mod_a_b3}"

def extra_shift(y) {{ (y + 3) % 256 }}
def combined(x, n) {{ extra_shift(a.two_step(x)) + a.sum_steps(x, n) }}

fn bump3(y: u64) -> u64
    requires y < 256
    returns extra_shift(y) below 256
    trace depends on nothing
{{
    return (y + 3) & 255
}}

fn entry_b(x: u64, n: u64) -> u64
    requires x < 256
    requires n <= 16
    returns combined(x, n) below 20000
    trace depends on n
{{
    let t: u64 := a.two_step_fn(x)
    let u: u64 := bump3(t)
    let s: u64 := a.sum_steps_fn(x, n)
    return u + s
}}
'''
            mod_c_src = f'''\
use a = "{mod_a_b3}"

def pad1(z) {{ (z + 1) % 256 }}
def pad2(z) {{ pad1(z) + 2 }}
def combined_c(x, n) {{ pad2(a.two_step(x)) + a.sum_steps(x, n) }}

fn entry_c(x: u64, n: u64) -> u64
    requires x < 256
    requires n <= 16
    returns combined_c(x, n) below 20000
    trace depends on n
{{
    let t: u64 := a.two_step_fn(x)
    let u: u64 := ((t + 1) & 255) + 2
    let s: u64 := a.sum_steps_fn(x, n)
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
                        # 1. Pack Module A (`sum_steps_fn` exported; `step_fn` private helper).
                        res_a = ode_audit.pack_verified(
                            mod_a_path, None,
                            os.path.join(td, f"a_{arch}.o"),
                            os.path.join(td, f"a_{arch}.proof"),
                            fn_name="sum_steps_fn", target=arch, c_abi=True,
                            verifier="both", stores=[td],
                        )
                        self.assertEqual(res_a["verdict"], "shown")

                        # 2. Pack Module B: `a.step_fn` hits cache immediately (1+ hit); populates
                        # private-helper entries for `a.two_step_fn` and `a.sum_steps_fn`.
                        hits_before_b = prove.CACHE_STATS["hits"]
                        res_b = ode_audit.pack_verified(
                            mod_b_path, None,
                            os.path.join(td, f"b_{arch}.o"),
                            os.path.join(td, f"b_{arch}.proof"),
                            fn_name="entry_b", target=arch, c_abi=True,
                            verifier="both", stores=[td],
                        )
                        self.assertEqual(res_b["verdict"], "shown")
                        self.assertGreaterEqual(prove.CACHE_STATS["hits"] - hits_before_b, 1)

                        # 3. Pack Module C (different defs/helpers -> shifted indices): ALL 3 imported
                        # helpers (`step_fn`, `two_step_fn`, `sum_steps_fn` incl. loop invariant) MUST hit!
                        hits_before_c = prove.CACHE_STATS["hits"]
                        res_c = ode_audit.pack_verified(
                            mod_c_path, None,
                            os.path.join(td, f"c_{arch}.o"),
                            os.path.join(td, f"c_{arch}.proof"),
                            fn_name="entry_c", target=arch, c_abi=True,
                            verifier="both", stores=[td],
                        )
                        self.assertEqual(res_c["verdict"], "shown")
                        hits_c = prove.CACHE_STATS["hits"] - hits_before_c
                        self.assertGreaterEqual(
                            hits_c, 3,
                            f"{arch}: expected >=3 cache hits for imported helpers under renumbering, got {hits_c}",
                        )
            finally:
                if old_env is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_env

    def test_03_code_change_invalidates_cache_key(self):
        """Changing a constant in a helper invalidates its cache key (0 stale hits)."""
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
                    p1, None, os.path.join(td, "m1.o"), os.path.join(td, "m1.proof"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(r1["verdict"], "shown")
                hits_before = prove.CACHE_STATS["hits"]
                r2 = ode_audit.pack_verified(
                    p2, None, os.path.join(td, "m2.o"), os.path.join(td, "m2.proof"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(r2["verdict"], "shown")
                self.assertEqual(prove.CACHE_STATS["hits"], hits_before)
            finally:
                if old_env is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_env

    def test_02_poisoned_cache_entry_rejected_and_reproved_cleanly(self):
        """A tampered proof file in the cache must be refused by `odeprove --locate --only` and reproved."""
        with tempfile.TemporaryDirectory(prefix="t_pcache_bad_") as td:
            cache_dir = os.path.join(td, "cache")
            mod_a_path = os.path.join(td, "mod_a.ode")
            with open(mod_a_path, "w", encoding="utf-8") as f:
                f.write(MOD_A_SRC)
            old_env = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = cache_dir
            try:
                res1 = ode_audit.pack_verified(
                    mod_a_path, None,
                    os.path.join(td, "a1.o"), os.path.join(td, "a1.proof"),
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
                    mod_a_path, None,
                    os.path.join(td, "a2.o"), os.path.join(td, "a2.proof"),
                    fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
                )
                self.assertEqual(res2["verdict"], "shown")
                self.assertEqual(prove.CACHE_STATS["hits"], hits_before, "poisoned cache entry must not count as hit")
            finally:
                if old_env is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old_env

    def test_04_audit35_symlink_utf8_size_and_atomic_store(self):
        """Audit 35: symlinked, invalid-UTF-8, or oversized cache entries must miss cleanly
        without raising or invoking `odeprove`; `store` uses private 0700/0600 modes and leaves no temp debris."""
        with tempfile.TemporaryDirectory(prefix="t_pcache_a35_") as td:
            cdir = os.path.join(td, "cache")
            fake_bin = os.path.join(td, "fake_odeprove.sh")
            with open(fake_bin, "w", encoding="utf-8") as f:
                f.write("#!/bin/sh\necho shown\n")
            os.chmod(fake_bin, 0o700)

            proof_cache.store(cdir, "k_ok", {}, ["t done"])
            st_dir = os.stat(cdir).st_mode & 0o777
            st_file = os.stat(os.path.join(cdir, "k_ok.proof")).st_mode & 0o777
            self.assertEqual(st_dir, 0o700)
            self.assertEqual(st_file, 0o600)
            self.assertEqual(os.listdir(cdir), ["k_ok.proof"])
            self.assertEqual(
                proof_cache.lookup_verified(cdir, "k_ok", {}, fake_bin, "/no/tab", "/no/stmt", "f"),
                ["t done"],
            )

            # 1. Symlink entry must be rejected by O_NOFOLLOW before spawning odeprove.
            target = os.path.join(td, "outside.txt")
            with open(target, "w", encoding="utf-8") as f:
                f.write("t done\n")
            os.symlink(target, os.path.join(cdir, "k_sym.proof"))
            self.assertIsNone(
                proof_cache.lookup_verified(cdir, "k_sym", {}, fake_bin, "/no/tab", "/no/stmt", "f")
            )

            # 2. Invalid UTF-8 bytes must return None (clean miss), never UnicodeDecodeError.
            with open(os.path.join(cdir, "k_badutf8.proof"), "wb") as f:
                f.write(b"\xff\xfe\xfd\n")
            self.assertIsNone(
                proof_cache.lookup_verified(cdir, "k_badutf8", {}, fake_bin, "/no/tab", "/no/stmt", "f")
            )

            # 3. Oversized entry (> _MAX_CACHE_ENTRY_BYTES) must miss cleanly without reading.
            with open(os.path.join(cdir, "k_big.proof"), "wb") as f:
                f.write(b"a" * (proof_cache._MAX_CACHE_ENTRY_BYTES + 16))
            self.assertIsNone(
                proof_cache.lookup_verified(cdir, "k_big", {}, fake_bin, "/no/tab", "/no/stmt", "f")
            )


if __name__ == "__main__":
    unittest.main()
