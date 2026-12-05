#!/usr/bin/env python3
"""Causal tests for hash-pinned composable contracted libraries (`use alias = "<52-char-contract-id>"`)."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_audit
import ode_canon
import ode_lib
import ode_unified
import prove


LIB_A_SRC = """\
def step(x) { (x + 7) % 256 }
def two_step(x) { step(step(x)) }

fn step_fn(x: u64) -> u64
    requires x < 256
    returns step(x) below 256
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
"""

LIB_A_ALT_SRC = """\
def step(x) { (x + 7) % 256 }
def two_step(x) { step(step(x)) }

fn step_fn(x: u64) -> u64
    requires x < 256
    returns step(x) below 256
    trace depends on nothing
{
    let a: u64 := x + 3
    let b: u64 := a + 4
    return b & 255
}

fn two_step_fn(x: u64) -> u64
    requires x < 256
    returns two_step(x) below 256
    trace depends on nothing
{
    let t: u64 := step_fn(x)
    return step_fn(t)
}
"""


class TestContractedLibs(unittest.TestCase):
    def test_01_multi_fn_and_nested_contracted_libs_zero_source_dual_isa(self):
        """Import multi-fn compiled `.o`+`.proof` purely by 52-char contract ID with source deleted;
        test transitive nesting + two libraries sharing internal `h0` + zero prover re-runs on libs."""
        old_cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROOF_CACHE"] = "0"
        try:
            with tempfile.TemporaryDirectory(prefix="t_clib_") as td:
                store_a = os.path.join(td, "store_a")
                store_b = os.path.join(td, "store_b")
                os.makedirs(store_a)
                os.makedirs(store_b)

                cids_outer = {}
                for arch in ("x86_64", "arm64"):
                    with self.subTest(arch=arch):
                        # 1. Pack Lib A (2 fns -> has internal `h0` + `ode_<CA52>`), then DELETE source.
                        src_a = os.path.join(td, f"lib_a_{arch}.ode")
                        with open(src_a, "w", encoding="utf-8") as f:
                            f.write(LIB_A_SRC)
                        obj_a = os.path.join(store_a, f"lib_a.{arch}.o")
                        prf_a = os.path.join(store_a, f"lib_a.{arch}.proof")
                        res_a = ode_audit.pack_verified(
                            src_a, None, obj_a, prf_a,
                            fn_name="two_step_fn", target=arch, c_abi=True, verifier="both",
                        )
                        self.assertEqual(res_a["verdict"], "shown")
                        cid_a = res_a["contract_b32"]
                        os.unlink(src_a)

                        # 2. Pack Lib B importing Lib A purely by contract ID `cid_a`, then DELETE source.
                        src_b = os.path.join(td, f"lib_b_{arch}.ode")
                        with open(src_b, "w", encoding="utf-8") as f:
                            f.write(f'''\
use la = "{cid_a}"

fn wrap_b(x: u64) -> u64
    requires x < 256
    returns (la.spec(x) + 1) % 256 below 256
    trace depends on nothing
{{
    let t: u64 := la(x)
    return (t + 1) & 255
}}
''')
                        obj_b = os.path.join(store_b, f"lib_b.{arch}.o")
                        prf_b = os.path.join(store_b, f"lib_b.{arch}.proof")
                        res_b = ode_audit.pack_verified(
                            src_b, None, obj_b, prf_b,
                            fn_name="wrap_b", target=arch, c_abi=True,
                            stores=[store_a], verifier="both",
                        )
                        self.assertEqual(res_b["verdict"], "shown")
                        cid_b = res_b["contract_b32"]
                        os.unlink(src_b)

                        # 3. Caller imports BOTH `cid_a` and `cid_b` (both internally have `h0`!),
                        #    verifying zero re-proving of library symbols and full dual audit!
                        src_app = os.path.join(td, f"app_{arch}.ode")
                        with open(src_app, "w", encoding="utf-8") as f:
                            f.write(f'''\
use la = "{cid_a}"
use lb = "{cid_b}"

fn app(x: u64) -> u64
    requires x < 256
    returns la.spec(x) + lb.spec(x) below 600
    trace depends on nothing
{{
    let u: u64 := la(x)
    let v: u64 := lb(x)
    return u + v
}}
''')
                        seen_proved = []
                        orig_prove_one = prove._prove_one_function

                        def spy_prove_one(sym, *a, **kw):
                            seen_proved.append(sym)
                            return orig_prove_one(sym, *a, **kw)

                        prove._prove_one_function = spy_prove_one
                        try:
                            res_app = ode_audit.pack_verified(
                                src_app, None,
                                os.path.join(td, f"app.{arch}.o"),
                                os.path.join(td, f"app.{arch}.proof"),
                                fn_name="app", target=arch, c_abi=True,
                                stores=[store_a, store_b], verifier="both",
                            )
                        finally:
                            prove._prove_one_function = orig_prove_one

                        self.assertEqual(res_app["verdict"], "shown")
                        # Only `app` itself (1 function) was proved; all 5 imported lib fns were spliced!
                        self.assertEqual(len(seen_proved), 1, f"expected 1 proved fn, got {seen_proved}")
                        cids_outer[arch] = res_app["contract_b32"]

                # Identical stack on both ISAs -> let's verify both targets produced valid 52-char IDs.
                self.assertEqual(len(cids_outer["x86_64"]), 52)
                self.assertEqual(len(cids_outer["arm64"]), 52)
        finally:
            if old_cache is None:
                os.environ.pop("ODE_PROOF_CACHE", None)
            else:
                os.environ["ODE_PROOF_CACHE"] = old_cache

    def test_02_swap_implementation_same_contract_and_tamper_refused(self):
        """Swapping a library `.o`+`.proof` for a different implementation with the same contract ID
        verifies with zero caller edits; tampering 1 byte in `.o` is refused fail-closed."""
        with tempfile.TemporaryDirectory(prefix="t_clib_swap_") as td:
            st1 = os.path.join(td, "st1")
            st2 = os.path.join(td, "st2")
            os.makedirs(st1)
            os.makedirs(st2)

            p1 = os.path.join(td, "a1.ode")
            p2 = os.path.join(td, "a2.ode")
            with open(p1, "w", encoding="utf-8") as f:
                f.write(LIB_A_SRC)
            with open(p2, "w", encoding="utf-8") as f:
                f.write(LIB_A_ALT_SRC)

            r1 = ode_audit.pack_verified(
                p1, None, os.path.join(st1, "a.o"), os.path.join(st1, "a.proof"),
                fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
            )
            r2 = ode_audit.pack_verified(
                p2, None, os.path.join(st2, "a.o"), os.path.join(st2, "a.proof"),
                fn_name="two_step_fn", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(r1["contract_b32"], r2["contract_b32"])
            cid = r1["contract_b32"]

            app_dir = os.path.join(td, "app_dir")
            out_dir = os.path.join(td, "out_dir")
            os.makedirs(app_dir)
            os.makedirs(out_dir)
            caller = os.path.join(app_dir, "caller.ode")
            with open(caller, "w", encoding="utf-8") as f:
                f.write(f'''\
use lib = "{cid}"

fn use_it(x: u64) -> u64
    requires x < 256
    returns lib.spec(x) below 256
    trace depends on nothing
{{
    return lib(x)
}}
''')
            o1 = os.path.join(out_dir, "c1.o")
            o2 = os.path.join(out_dir, "c2.o")
            c1 = ode_audit.pack_verified(
                caller, None, o1, os.path.join(out_dir, "c1.proof"),
                fn_name="use_it", target="x86_64", c_abi=True, stores=[st1], verifier="both",
            )
            c2 = ode_audit.pack_verified(
                caller, None, o2, os.path.join(out_dir, "c2.proof"),
                fn_name="use_it", target="x86_64", c_abi=True, stores=[st2], verifier="both",
            )
            self.assertEqual(c1["verdict"], "shown")
            self.assertEqual(c2["verdict"], "shown")
            self.assertEqual(c1["contract_b32"], c2["contract_b32"])
            with open(o1, "rb") as f1, open(o2, "rb") as f2:
                self.assertNotEqual(f1.read(), f2.read(), "swapped impl must produce distinct machine bytes")

            # Tamper 1 byte inside `.text` of `st2/a.o` -> MUST be refused fail-closed!
            ode_lib._AUDIT_OK_CACHE.clear()
            lib_o = os.path.join(st2, "a.o")
            with open(lib_o, "rb") as f:
                raw = bytearray(f.read())
            elf = ode_audit.parse_elf64(bytes(raw))
            t_off = elf["by_name"][".text"][0]["offset"]
            raw[t_off] ^= 0xFF
            with open(lib_o, "wb") as f:
                f.write(raw)
            with self.assertRaises(ode_unified.UnifiedErr):
                ode_audit.pack_verified(
                    caller, None, os.path.join(td, "bad.o"), os.path.join(td, "bad.proof"),
                    fn_name="use_it", target="x86_64", c_abi=True, stores=[st2], verifier="both",
                )

    def test_03_std_default_store_hash_pinned(self):
        """`std/` is included in the default hash-pinned store without passing `--store std`."""
        with open(os.path.join(ROOT, "std", "bytes.ode"), "rb") as f:
            b_digest = ode_canon.blake3_b32(f.read())
        with tempfile.TemporaryDirectory(prefix="t_clib_std_") as td:
            src = os.path.join(td, "use_std.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(f'''\
use b = "{b_digest}"

fn rd16(a: n bytes, n: number) -> u64
    requires n >= 2, n <= 64
    returns a[0] + a[1] * 256 below 65536
    trace depends on nothing
{{
    return b.load_u16_le(a, 0)
}}
''')
            res = ode_audit.pack_verified(
                src, None, os.path.join(td, "s.o"), os.path.join(td, "s.proof"),
                fn_name="rd16", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")

    def test_04_real_crypto_std_chacha20_compiled_lib_zero_reprove(self):
        """Real 12-function RFC 8439 `std/chacha20.ode` (`cc_ks_byte_fn`) packed once as a
        contracted library, then imported purely by its 52-char contract ID with ZERO prover
        re-runs on ChaCha20's 12 functions on both x86-64 and AArch64."""
        cc_src = os.path.join(ROOT, "std", "chacha20.ode")
        with tempfile.TemporaryDirectory(prefix="t_clib_cc_") as td:
            lib_dir = os.path.join(td, "libs")
            app_dir = os.path.join(td, "app")
            os.makedirs(lib_dir)
            os.makedirs(app_dir)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    lib_o = os.path.join(lib_dir, f"cc.{arch}.o")
                    lib_p = os.path.join(lib_dir, f"cc.{arch}.proof")
                    r_lib = ode_audit.pack_verified(
                        cc_src, None, lib_o, lib_p,
                        fn_name="cc_ks_byte_fn", target=arch, c_abi=True, verifier="both",
                    )
                    self.assertEqual(r_lib["verdict"], "shown")
                    cid_cc = r_lib["contract_b32"]

                    caller = os.path.join(app_dir, f"use_cc_{arch}.ode")
                    with open(caller, "w", encoding="utf-8") as f:
                        f.write(f'''\
use cc = "{cid_cc}"

fn ks_xor_byte(kn: knn bytes, knn: number, ctr: u64, pos: u64, plain: u8) -> u64
    requires knn >= 44, knn <= 44, ctr < 4294967295, pos <= 63
    returns cc.spec(kn, ctr + 1, pos) ^ plain below 256
    trace depends on knn, ctr, pos
{{
    let c1: u64 := ctr + 1
    let ks: u64 := cc(kn, knn, c1, pos)
    return ks ^ plain
}}
''')
                    old_cache = os.environ.get("ODE_PROOF_CACHE")
                    os.environ["ODE_PROOF_CACHE"] = "0"
                    seen_proved = []
                    orig_prove_one = prove._prove_one_function

                    def spy_prove_one(sym, *a, **kw):
                        seen_proved.append(sym)
                        return orig_prove_one(sym, *a, **kw)

                    prove._prove_one_function = spy_prove_one
                    try:
                        r_app = ode_audit.pack_verified(
                            caller, None,
                            os.path.join(app_dir, f"app.{arch}.o"),
                            os.path.join(app_dir, f"app.{arch}.proof"),
                            fn_name="ks_xor_byte", target=arch, c_abi=True,
                            stores=[lib_dir], verifier="both",
                        )
                    finally:
                        prove._prove_one_function = orig_prove_one
                        if old_cache is None:
                            os.environ.pop("ODE_PROOF_CACHE", None)
                        else:
                            os.environ["ODE_PROOF_CACHE"] = old_cache

                    self.assertEqual(r_app["verdict"], "shown")
                    self.assertEqual(
                        len(seen_proved), 1,
                        f"{arch}: expected only outer caller proved (0 of 12 ChaCha20 fns), got {seen_proved}",
                    )

    def test_05_real_crypto_std_chacha20_block_ensures_compiled_lib(self):
        """Pure write-only `out: 64 bytes` caller invoking 13-fn `std/chacha20.ode`
        (`chacha20_block`, `ensures out = ...`) purely by its 52-char contract ID via
        `callB` -> `callRunWrite`, dual-verified by both Lean `odeverify` and Rust
        `ode-verify2` on both x86-64 and AArch64 with zero prover re-runs on ChaCha20."""
        cc_src = os.path.join(ROOT, "std", "chacha20.ode")
        with tempfile.TemporaryDirectory(prefix="t_clib_ccb_") as td:
            lib_dir = os.path.join(td, "libs")
            app_dir = os.path.join(td, "app")
            os.makedirs(lib_dir)
            os.makedirs(app_dir)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    lib_o = os.path.join(lib_dir, f"ccb.{arch}.o")
                    lib_p = os.path.join(lib_dir, f"ccb.{arch}.proof")
                    r_lib = ode_audit.pack_verified(
                        cc_src, None, lib_o, lib_p,
                        fn_name="chacha20_block", target=arch, c_abi=True, verifier="both",
                    )
                    self.assertEqual(r_lib["verdict"], "shown")
                    cid_cc = r_lib["contract_b32"]

                    caller = os.path.join(app_dir, f"use_ccb_{arch}.ode")
                    with open(caller, "w", encoding="utf-8") as f:
                        f.write(f'''\
use cc = "{cid_cc}"

fn two_ctr_block(out: 64 bytes, kn: knn bytes, knn: number, ctr: u64)
    requires disjoint(out, kn, 1), knn >= 44, knn <= 44, ctr < 4294967295
    ensures out = cc.spec(kn, ctr + 1)
    trace depends on knn, ctr
{{
    let c1: u64 := ctr + 1
    return cc(out, kn, knn, c1)
}}
''')
                    old_cache = os.environ.get("ODE_PROOF_CACHE")
                    os.environ["ODE_PROOF_CACHE"] = "0"
                    seen_proved = []
                    orig_prove_one = prove._prove_one_function

                    def spy_prove_one(sym, *a, **kw):
                        seen_proved.append(sym)
                        return orig_prove_one(sym, *a, **kw)

                    prove._prove_one_function = spy_prove_one
                    try:
                        r_app = ode_audit.pack_verified(
                            caller, None,
                            os.path.join(app_dir, f"app.{arch}.o"),
                            os.path.join(app_dir, f"app.{arch}.proof"),
                            fn_name="two_ctr_block", target=arch, c_abi=True,
                            stores=[lib_dir], verifier="both",
                        )
                    finally:
                        prove._prove_one_function = orig_prove_one
                        if old_cache is None:
                            os.environ.pop("ODE_PROOF_CACHE", None)
                        else:
                            os.environ["ODE_PROOF_CACHE"] = old_cache

                    self.assertEqual(r_app["verdict"], "shown")
                    self.assertEqual(
                        len(seen_proved), 1,
                        f"{arch}: expected only outer caller proved (0 of 13 ChaCha20 fns), got {seen_proved}",
                    )

    def test_06_audit36_toctou_spec_alias_and_store_precedence(self):
        """Crucible Step 1 (Audit 36) causal regressions:
        (a) Compound/permuted `returns f0(y, x) + 1` synthesizes a faithful `alias.spec(x, y)`
            wrapper rather than exporting bare `f0`.
        (b) Directory precedence beats filename preference in `find_compiled_lib`.
        (c) `load_compiled_lib` audits private snapshot copies of captured bytes, never the live
            store path (eliminating TOCTOU between read and `audit_binary`)."""
        import ode_lib

        lib_src = """\
def sub_scaled(a, b) { a * 3 + b }

fn perm_plus_one(x: u64, y: u64) -> u64
    requires x < 100, y < 100
    returns sub_scaled(y, x) + 1 below 1000
    trace depends on x, y
{
    return (y * 3 + x) + 1
}
"""
        with tempfile.TemporaryDirectory(prefix="t_clib_a36_") as td:
            s1 = os.path.join(td, "store_first")
            s2 = os.path.join(td, "store_second")
            os.makedirs(s1)
            os.makedirs(s2)
            lsrc = os.path.join(td, "lib.ode")
            with open(lsrc, "w", encoding="utf-8") as f:
                f.write(lib_src)
            # Pack library under an arbitrary name in s1, and canonical name in s2
            o1 = os.path.join(s1, "custom_name.o")
            p1 = os.path.join(s1, "custom_name.proof")
            r_lib = ode_audit.pack_verified(
                lsrc, None, o1, p1,
                fn_name="perm_plus_one", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(r_lib["verdict"], "shown")
            cid = r_lib["contract_b32"]
            # Copy identical files under canonical digest name into later store s2
            o2 = os.path.join(s2, f"{cid}.x86_64.o")
            p2 = os.path.join(s2, f"{cid}.x86_64.proof")
            with open(o1, "rb") as fi, open(o2, "wb") as fo:
                fo.write(fi.read())
            with open(p1, "r", encoding="utf-8") as fi, open(p2, "w", encoding="utf-8") as fo:
                fo.write(fi.read())

            # (b) Earlier store directory MUST win over canonical filename in later store
            found = ode_lib.find_compiled_lib(cid, [s1, s2], "x86_64")
            self.assertIsNotNone(found)
            self.assertEqual(found[0], o1)

            # (c) `audit_binary` MUST be invoked on private snapshot paths, not live store paths
            ode_lib._AUDIT_OK_CACHE.clear()
            seen_audit_paths = []
            orig_audit = ode_audit.audit_binary

            def spy_audit(op, pp, *a, **kw):
                seen_audit_paths.append((op, pp))
                return orig_audit(op, pp, *a, **kw)

            ode_audit.audit_binary = spy_audit
            try:
                lib = ode_lib.load_compiled_lib(cid, [s1], "x86_64", "b1__", verifier="both")
            finally:
                ode_audit.audit_binary = orig_audit
            self.assertIsNotNone(lib)
            self.assertEqual(len(seen_audit_paths), 1)
            self.assertNotEqual(os.path.abspath(seen_audit_paths[0][0]), os.path.abspath(o1))
            self.assertNotEqual(os.path.abspath(seen_audit_paths[0][1]), os.path.abspath(p1))

            # (a) Caller using `alias.spec(x, y)` MUST verify against `(y * 3 + x) + 1`, NOT `x * 3 + y`!
            caller = os.path.join(td, "caller.ode")
            with open(caller, "w", encoding="utf-8") as f:
                f.write(f"""\
use p = "{cid}"

fn check_perm(x: u64, y: u64) -> u64
    requires x < 100, y < 100
    returns p.spec(x, y) + 2 below 1005
    trace depends on x, y
{{
    let v: u64 := p(x, y)
    return v + 2
}}
""")
            r_app = ode_audit.pack_verified(
                caller, None,
                os.path.join(td, "app.o"), os.path.join(td, "app.proof"),
                fn_name="check_perm", target="x86_64", c_abi=True,
                stores=[s1], verifier="both",
            )
            self.assertEqual(r_app["verdict"], "shown")

            # (e) Audit 38 regressions: compact range bounds `0..N` vs member `.N`, and
            # rejecting omitted non-length parameters (`fn g(x: u64, n: u64) returns f0(n)`).
            self.assertEqual(
                ode_lib._rewrite_words("0..N + rec.N", {"N": "b1__N"}),
                "0..b1__N + rec.N",
            )
            self.assertIsNone(
                ode_lib._detect_spec_alias("x: u64, n: u64", "returns f0(n)", {"f0"})
            )
            self.assertEqual(
                ode_lib._detect_spec_alias("kn: knn bytes, knn: number, ctr: u64", "returns f0(kn, ctr)", {"f0"}),
                "f0",
            )
            self.assertIsNone(
                ode_lib._detect_spec_alias("out: out 64 bytes, x: u64, y: u64", "ensures out = f0(y, x)", {"f0"})
            )


if __name__ == "__main__":
    unittest.main()
