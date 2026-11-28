"""Causal tests for per-target `for <arch>[:variant] requires ...` contracts.

Verifies that a single unified `.ode` file can specialize cache-line and VM-page
preconditions per target (for example, 64-byte cache lines on x86-64 / Neoverse
and 128-byte cache lines on Apple Silicon arm64), emitting distinct canonical
`.ocl` contract IDs, dual-verifying under both Lean `odeverify` and `verify2.py`,
and refusing mismatched alignments across calls on both verifiers independently.
"""

import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for p in (os.path.join(ROOT, "lang"), os.path.join(ROOT, "proof-core"), ROOT):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_canon
import ode_unified


DUAL_GRANULE_ODE = """\
def sum_at(a, b, off) {
    (a[off] + b[0]) % 256
}

fn read_sub(a: n bytes, n: number, b: m bytes, m: number) -> u64
    requires n >= 64, m >= 64, n <= 4096, m <= 4096
    returns (a[0] + b[0]) % 256
    trace depends on a, n, b, m
{
    for x86_64
        requires aligned(a, 64), aligned(b, 64), // 64 B x86-64 cache lines
                 disjoint(a, b, 64)
    {
        return (a[0] + b[0]) & 255
    }
    for arm64
        requires aligned(a, 128), aligned(b, 128), // 128 B Apple Silicon lines
                 disjoint(a, b, 128)
    {
        return (a[0] + b[0]) & 255
    }
    for arm64:neoverse
        requires aligned(a, 64), aligned(b, 64),
                 disjoint(a, b, 64)
    {
        return (a[0] + b[0]) & 255
    }
}

fn split_read(a: n bytes, n: number, b: m bytes, m: number, split_b: number) -> u64
    requires m >= 64, n <= 4096, m <= 4096
    returns sum_at(a, b, split_b)
    trace depends on a, n, b, m, split_b
    stack 256
{
    for x86_64
        requires aligned(a, 64), aligned(b, 64), aligned(split_b, 64)
        requires disjoint(a, b, 64), 64 <= split_b, split_b + 64 <= n
    {
        return read_sub(a + split_b, n - split_b, b, m)
    }
    for arm64
        requires aligned(a, 128), aligned(b, 128), aligned(split_b, 128)
        requires disjoint(a, b, 128), 128 <= split_b, split_b + 128 <= n
    {
        return read_sub(a + split_b, n - split_b, b, m)
    }
    for arm64:neoverse
        requires aligned(a, 64), aligned(b, 64), aligned(split_b, 64)
        requires disjoint(a, b, 64), 64 <= split_b, split_b + 64 <= n
    {
        return read_sub(a + split_b, n - split_b, b, m)
    }
}
"""


WEAK_ARM64_CALLER_ODE = """\
def sum_at(a, b, off) {
    (a[off] + b[0]) % 256
}

fn read_sub(a: n bytes, n: number, b: m bytes, m: number) -> u64
    requires n >= 64, m >= 64, n <= 4096, m <= 4096
    returns (a[0] + b[0]) % 256
    trace depends on a, n, b, m
{
    for x86_64
        requires aligned(a, 64), aligned(b, 64), disjoint(a, b, 64)
    {
        return (a[0] + b[0]) & 255
    }
    for arm64
        requires aligned(a, 128), aligned(b, 128), disjoint(a, b, 128)
    {
        return (a[0] + b[0]) & 255
    }
}

fn weak_split(a: n bytes, n: number, b: m bytes, m: number, split_b: number) -> u64
    requires m >= 64, n <= 4096, m <= 4096
    requires aligned(a, 64), aligned(b, 64), aligned(split_b, 64)
    requires disjoint(a, b, 64), 64 <= split_b, split_b + 64 <= n
    returns sum_at(a, b, split_b)
    trace depends on a, n, b, m, split_b
    stack 256
{
    return read_sub(a + split_b, n - split_b, b, m)
}
"""


DIRECT_FOR_ODE = """\
fn id_aligned(a: n bytes, n: number) -> u64
    requires n <= 4096
    returns a[0]
    trace depends on a, n
    for x86_64 stack 64 requires aligned(a, 64), n >= 64 {
        return a[0]
    }
    for arm64 stack 64 requires aligned(a, 128), n >= 128 {
        return a[0]
    }
"""


class TestPerTargetRequires(unittest.TestCase):
    def test_01_distinct_contract_ids_and_dual_verify(self):
        parsed = ode_unified.parse_unified(DUAL_GRANULE_ODE, src="dual.ode")
        spec_x86, _ = ode_unified.extract_spec(parsed, target_key="x86_64", fn_name="split_read")
        spec_arm, _ = ode_unified.extract_spec(parsed, target_key="arm64", fn_name="split_read")
        spec_neo, _ = ode_unified.extract_spec(parsed, target_key="arm64:neoverse", fn_name="split_read")

        self.assertIn("requires aligned(a, 64)", spec_x86)
        self.assertIn("requires disjoint(a, b, 64)", spec_x86)
        self.assertNotIn("128", spec_x86)

        self.assertIn("requires aligned(a, 128)", spec_arm)
        self.assertIn("requires disjoint(a, b, 128)", spec_arm)
        self.assertIn("requires 128 <= split_b", spec_arm)

        self.assertIn("requires aligned(a, 64)", spec_neo)
        self.assertIn("requires disjoint(a, b, 64)", spec_neo)

        id_x86 = ode_canon.canonicalize(spec_x86, "split_read")["contract_id"]
        id_arm = ode_canon.canonicalize(spec_arm, "split_read")["contract_id"]
        id_neo = ode_canon.canonicalize(spec_neo, "split_read")["contract_id"]
        self.assertNotEqual(id_x86, id_arm)
        self.assertNotEqual(id_arm, id_neo)
        self.assertEqual(id_x86, id_neo)

        # Also check `canonicalize_ode` directly for each target.
        self.assertEqual(
            ode_canon.canonicalize_ode(DUAL_GRANULE_ODE, fn_name="split_read", target="x86_64")["contract_id"],
            id_x86,
        )
        self.assertEqual(
            ode_canon.canonicalize_ode(DUAL_GRANULE_ODE, fn_name="split_read", target="arm64")["contract_id"],
            id_arm,
        )

        with tempfile.TemporaryDirectory() as td:
            src_path = os.path.join(td, "dual.ode")
            with open(src_path, "w") as f:
                f.write(DUAL_GRANULE_ODE)
            for tgt in ("x86_64", "arm64", "arm64:neoverse"):
                tag = tgt.replace(":", "_")
                out_o = os.path.join(td, f"dual_{tag}.o")
                out_p = os.path.join(td, f"dual_{tag}.proof")
                res = ode_audit.pack_verified(
                    src_path, fn_name="split_read", target=tgt,
                    out_obj=out_o, out_proof=out_p, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{tgt}: {res}")
                for v in ("odeverify", "verify2"):
                    aud = ode_audit.audit_binary(out_o, out_p, verifier=v)
                    self.assertEqual(aud["verdict"], "shown", f"{tgt}/{v}: {aud}")

    def test_02_arm64_refuses_64_when_128_required_and_forged_replay_refused(self):
        with tempfile.TemporaryDirectory() as td:
            weak_path = os.path.join(td, "weak.ode")
            with open(weak_path, "w") as f:
                f.write(WEAK_ARM64_CALLER_ODE)
            # x86_64 succeeds because 64 B matches x86_64 callee contract.
            x86_o = os.path.join(td, "weak_x86.o")
            x86_p = os.path.join(td, "weak_x86.proof")
            res_x86 = ode_audit.pack_verified(
                weak_path, fn_name="weak_split", target="x86_64",
                out_obj=x86_o, out_proof=x86_p, verifier="both",
            )
            self.assertEqual(res_x86["verdict"], "shown", res_x86)

            # arm64 MUST be refused because caller only guarantees 64 B, while
            # `read_sub` requires 128 B on arm64.
            arm_o = os.path.join(td, "weak_arm.o")
            arm_p = os.path.join(td, "weak_arm.proof")
            with self.assertRaises(ode_audit.PackProofError) as ctx:
                ode_audit.pack_verified(
                    weak_path, fn_name="weak_split", target="arm64",
                    out_obj=arm_o, out_proof=arm_p, verifier="both",
                )
            self.assertIn("128-byte aligned", str(ctx.exception))

            # Forged-proof replay: pack valid 128B arm64 binary+proof, then
            # tamper the callee's `aligned(a, 128)` requirement in `.proof`
            # -> `aligned(a, 256)` (which the 128B caller cannot satisfy!) and
            # verify BOTH Lean `odeverify` and `verify2.py` independently reject it.
            strong_path = os.path.join(td, "strong.ode")
            with open(strong_path, "w") as f:
                f.write(DUAL_GRANULE_ODE)
            ok_o = os.path.join(td, "ok_arm.o")
            ok_p = os.path.join(td, "ok_arm.proof")
            res_ok = ode_audit.pack_verified(
                strong_path, fn_name="split_read", target="arm64",
                out_obj=ok_o, out_proof=ok_p, verifier="both",
            )
            self.assertEqual(res_ok["verdict"], "shown", res_ok)

            with open(ok_p, "r") as f:
                proof_txt = f.read()
            self.assertIn("aligned(a, 128)", proof_txt)
            forged_p = os.path.join(td, "forged_arm.proof")
            with open(forged_p, "w") as f:
                f.write(proof_txt.replace("aligned(a, 128)", "aligned(a, 256)", 1))
            for v in ("odeverify", "verify2"):
                aud = ode_audit.audit_binary(ok_o, forged_p, verifier=v)
                self.assertNotEqual(aud["verdict"], "shown", f"forged proof accepted by {v}: {aud}")

    def test_03_direct_for_and_use_module_rewrite(self):
        with tempfile.TemporaryDirectory() as td:
            p_direct = os.path.join(td, "direct.ode")
            with open(p_direct, "w") as f:
                f.write(DIRECT_FOR_ODE)
            parsed = ode_unified.parse_unified(DIRECT_FOR_ODE, src="direct.ode")
            sx, _ = ode_unified.extract_spec(parsed, target_key="x86_64", fn_name="id_aligned")
            sa, _ = ode_unified.extract_spec(parsed, target_key="arm64", fn_name="id_aligned")
            self.assertIn("requires aligned(a, 64)\n", sx)
            self.assertIn("requires n >= 64\n", sx)
            self.assertIn("stack 64\n", sx)
            self.assertIn("requires aligned(a, 128)\n", sa)
            self.assertIn("requires n >= 128\n", sa)
            self.assertIn("stack 64\n", sa)
            for tgt in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    p_direct, fn_name="id_aligned", target=tgt,
                    out_obj=os.path.join(td, f"d_{tgt}.o"),
                    out_proof=os.path.join(td, f"d_{tgt}.proof"),
                    verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{tgt}: {res}")

            # Verify `use` module spec-name rewriting applies inside per-target `requires`
            # and full dual-verified packing works with imported `def` + per-target `requires`.
            mod_path = os.path.join(td, "m.ode")
            with open(mod_path, "w") as f:
                f.write("const MIN_X86 = 64\nconst MIN_ARM = 128\ndef pick(a) { a[0] }\n")
            mod_hash = ode_unified.module_hash_file(mod_path)
            user_rewrite_src = (
                f'use m = "{mod_hash}"\n'
                "fn check_rewrite(a: n bytes, n: number) -> u64\n"
                "    requires n <= 4096\n"
                "    returns m.pick(a)\n"
                "    trace depends on a, n\n"
                "{\n"
                "    for x86_64 requires aligned(a, 64), n >= m.MIN_X86 { return a[0] }\n"
                "    for arm64 requires aligned(a, 128), n >= m.MIN_ARM { return a[0] }\n"
                "}\n"
            )
            p_rew = ode_unified.parse_unified(user_rewrite_src, src=os.path.join(td, "rew.ode"), stores=(td,))
            sx_rew, _ = ode_unified.extract_spec(p_rew, target_key="x86_64", fn_name="check_rewrite")
            sa_rew, _ = ode_unified.extract_spec(p_rew, target_key="arm64", fn_name="check_rewrite")
            self.assertIn("requires n >= m1__MIN_X86", sx_rew)
            self.assertIn("requires n >= m1__MIN_ARM", sa_rew)

            user_src = (
                f'use m = "{mod_hash}"\n'
                "fn check_min(a: n bytes, n: number) -> u64\n"
                "    requires n <= 4096\n"
                "    returns m.pick(a)\n"
                "    trace depends on a, n\n"
                "{\n"
                "    for x86_64 requires aligned(a, 64), n >= 64 { return a[0] }\n"
                "    for arm64 requires aligned(a, 128), n >= 128 { return a[0] }\n"
                "}\n"
            )
            user_path = os.path.join(td, "u.ode")
            with open(user_path, "w") as f:
                f.write(user_src)
            for tgt in ("x86_64", "arm64"):
                res = ode_audit.pack_verified(
                    user_path, fn_name="check_min", target=tgt,
                    out_obj=os.path.join(td, f"u_{tgt}.o"),
                    out_proof=os.path.join(td, f"u_{tgt}.proof"),
                    stores=(td,), verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"use/{tgt}: {res}")

    def test_04_invalid_alignment_in_for_requires_rejected(self):
        bad = """\
fn bad(a: n bytes, n: number) -> u64
    requires n >= 64, n <= 4096
    returns a[0]
    trace depends on a, n
{
    for x86_64 requires aligned(a, 64) { return a[0] }
    for arm64 requires aligned(a, 3) { return a[0] }
}
"""
        parsed = ode_unified.parse_unified(bad, src="bad.ode")
        # x86_64 spec is valid; arm64 spec fails alignment power-of-two validation.
        ode_unified.extract_spec(parsed, target_key="x86_64", fn_name="bad")
        with self.assertRaises(Exception):
            ode_unified.extract_spec(parsed, target_key="arm64", fn_name="bad")


if __name__ == "__main__":
    unittest.main()
