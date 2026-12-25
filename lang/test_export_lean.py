"""Causal tests for `ode export-lean <obj.o | contract.acc>` (#7):
verifies BLAKE3(.accord) binding on ELF64 `.o` objects (refusing tampered objects),
emits deterministic Mathlib-free Lean 4 definitions across real compiled objects and
all repository `.acc` contracts, and compiles exported modules with
`lake env lean -DwarningAsError=true` checking standard axioms only."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import delivered

import ode_audit  # noqa: E402
import ode_export_lean  # noqa: E402

SAMPLE_ODE = """spec fn step(acc: u64, n: nat) -> u64
    decreases n
{
    if n == 0 { acc }
    else { step((acc +% 7) ^ ((acc >> 3) | u64(acc << 29)), n - 1) }
}

extern "C" fn demo(x: vartime u64 in 0..100) -> vartime u64 in 0..4294967296
    ensures result == step(x, 0)
    stack(0)
{
    return x
}
"""


def _lean_check(lean_path: Path) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + ":" + env.get("PATH", "")
    return subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(lean_path)],
        cwd=str(ROOT / "proof-core"),
        capture_output=True, text=True, env=env,
    )


class TestExportLean(unittest.TestCase):
    def test_01_export_real_packed_object_refuses_tampered_and_compiles_lean(self):
        with tempfile.TemporaryDirectory(prefix="ode_explean_") as td:
            tdp = Path(td)
            src = tdp / "demo.ode"
            obj = tdp / "demo.o"
            src.write_text(SAMPLE_ODE)
            res = ode_audit.pack_verified(
                str(src), str(obj), fn_name="demo", target="arm64", verifier="both",
            )
            self.assertEqual(res["verdict"], "shown", res)
            cid = res["contract_b32"]

            out_lean = tdp / "DemoContract.lean"
            cli = subprocess.run(
                [sys.executable, "-B", str(HERE / "ode_tool.py"),
                 "export-lean", str(obj), "--out", str(out_lean),
                 "--namespace", "DemoContract", "--json"],
                capture_output=True, text=True, check=True,
            )
            meta = json.loads(cli.stdout)
            self.assertEqual(meta["contract_id"], cid)
            self.assertEqual(meta["symbol"], f"accord_{cid}")
            self.assertEqual(meta["source_kind"], "elf64")

            # Deterministic output across repeated calls
            txt1 = out_lean.read_text()
            acc, cid2, kind = ode_export_lean.extract_accord_from_path(str(obj))
            self.assertEqual((cid2, kind), (cid, "elf64"))
            txt2 = ode_export_lean.export_lean_text(acc, cid2, namespace="DemoContract")
            self.assertEqual(txt1, txt2)
            self.assertIn(f'def contractB32 : String := "{cid}"', txt1)
            self.assertIn("def f0", txt1)

            # Live Lean 4 compilation with -DwarningAsError=true + concrete evaluation + axiom check
            check_lean = tdp / "CheckDemo.lean"
            check_lean.write_text(
                txt1
                + "\nexample : DemoContract.f0 42 0 = 42 := by simp [DemoContract.f0]\n"
                + "#print axioms DemoContract.f0\n"
            )
            lr = _lean_check(check_lean)
            self.assertEqual(lr.returncode, 0, lr.stdout + lr.stderr)
            self.assertNotIn("sorryAx", lr.stdout + lr.stderr)

            # Negative control: flip 1 byte in `.accord` inside `.o` -> BLAKE3 symbol mismatch refused!
            raw = bytearray(obj.read_bytes())
            elf = delivered.parse_elf64(bytes(raw))
            a_off = elf["by_name"][".accord"][0]["offset"]
            raw[a_off] ^= 0x01
            bad_obj = tdp / "bad.o"
            bad_obj.write_bytes(raw)
            with self.assertRaisesRegex(ValueError, "does not match exported symbol"):
                ode_export_lean.extract_accord_from_path(str(bad_obj))

    def test_02_all_repo_acc_contracts_export_and_sample_compiles_cleanly(self):
        accs = sorted((ROOT / "examples").rglob("*.acc"))
        self.assertGreaterEqual(len(accs), 40)
        with tempfile.TemporaryDirectory(prefix="ode_explean_acc_") as td:
            tdp = Path(td)
            samples = [
                ROOT / "examples/gate/carol_gate_check.acc",
                ROOT / "examples/b3stdin/fast/carol_b3stdin_fast_x86_64.acc",
                ROOT / "examples/verifier/arith256/carol_arith256_verify.acc",
            ]
            for p in accs:
                acc, cid, kind = ode_export_lean.extract_accord_from_path(str(p))
                self.assertEqual(kind, "acc")
                txt = ode_export_lean.export_lean_text(acc, cid)
                self.assertIn(f'def contractB32 : String := "{cid}"', txt)
            for idx, sp in enumerate(samples):
                acc, cid, _ = ode_export_lean.extract_accord_from_path(str(sp))
                lp = tdp / f"S{idx}.lean"
                lp.write_text(ode_export_lean.export_lean_text(acc, cid, namespace=f"S{idx}"))
                lr = _lean_check(lp)
                self.assertEqual(lr.returncode, 0, f"{sp}: {lr.stdout}{lr.stderr}")


if __name__ == "__main__":
    unittest.main()
