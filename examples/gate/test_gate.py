"""End-to-end tests for Carol's proof-carrying ELF64 ET_REL delivery gate.

    ODE_PROOF_CACHE=0 python3 -B examples/gate/test_gate.py

Build `SoundTop`, `odeverify`, and `ode-verify2` first. Covers:
1. Lean kernel dependency-report positive and negative controls
   (`receive.check_dependencies`).
2. Cold dual-verified (`--verifier both`) packing of `examples/gate/elf_gate.ode`
   and `examples/gate/b32_verdict.ode` for both `x86_64` and `arm64`, confirming
   identical cross-ISA contract IDs and byte-for-byte identity with
   `examples/gate/orders/*.ocl`.
3. Independent Lean 4 receipt (`Gate.lean`, anchored to `Ode.verify_all_sound`)
   plus all 54 negative controls per architecture (108 total across both ISAs:
   all 39 canonical equations of `elf_gate`, all 7 canonical equations of
   `b32_verdict`, entry stack budgets, `disjoint`, `hidden` trace-independence
   clauses, and embedded proofs).
4. Live native Linux x86-64 differential shadow execution (`shadow.run_shadow`)
   linking `elf_gate.o` + `examples/b3stdin/alice_blake3_stream.ode` (5-member
   streaming Merkle-tree BLAKE3-256 library) + `b32_verdict.o` and verifying
   9 real freshly packed ELF64 objects (including self-gating on both x86-64
   and arm64 objects) plus 41 adversarial ELF64 / BLAKE3 / base-32 mutation
   controls.
"""
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'lang'), str(HERE)]
import ode_audit
import ode_canon
import receive
import shadow


def _pack_obj(src_path, arch, out_path):
    """Cold-pack one Ode source file with `--verifier both` and return its audit result."""
    res = ode_audit.pack_verified(
        str(src_path), str(out_path), target=arch, verifier='both'
    )
    if res['verdict'] != 'shown':
        raise AssertionError(f'pack {src_path} ({arch}) failed: {res}')
    for v in ('odeverify', 'verify2'):
        if not res['verifiers'][v]['ok']:
            raise AssertionError(f'{v} failed on {src_path} ({arch}): {res}')
    return res


class GateTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._orig_cache = os.environ.get('ODE_PROOF_CACHE')
        os.environ['ODE_PROOF_CACHE'] = '0'
        receive.build()
        cls._tmp = tempfile.TemporaryDirectory()
        tmp = Path(cls._tmp.name)
        cls.elf_x86 = tmp / 'elf_gate_x86.o'
        cls.elf_arm = tmp / 'elf_gate_arm.o'
        cls.b32_x86 = tmp / 'b32_verdict_x86.o'
        cls.b32_arm = tmp / 'b32_verdict_arm.o'
        cls.pack_res = {
            ('elf', 'x86_64'): _pack_obj(HERE / 'elf_gate.ode', 'x86_64', cls.elf_x86),
            ('elf', 'arm64'): _pack_obj(HERE / 'elf_gate.ode', 'arm64', cls.elf_arm),
            ('b32', 'x86_64'): _pack_obj(HERE / 'b32_verdict.ode', 'x86_64', cls.b32_x86),
            ('b32', 'arm64'): _pack_obj(HERE / 'b32_verdict.ode', 'arm64', cls.b32_arm),
        }

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()
        if cls._orig_cache is None:
            os.environ.pop('ODE_PROOF_CACHE', None)
        else:
            os.environ['ODE_PROOF_CACHE'] = cls._orig_cache

    def test_dependency_check_controls(self):
        theorems = [
            x.split()[-1]
            for x in (HERE / 'Gate.lean').read_text().splitlines()
            if x.startswith('#print axioms ')
        ]
        good = [f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in theorems]
        receive.check_dependencies(good)
        # Missing one theorem must be refused
        with self.assertRaises(ValueError):
            receive.check_dependencies(good[:-1])
        # Extra non-standard axiom must be refused
        bad = good.copy()
        bad[0] = f"'{theorems[0]}' depends on axioms: [propext, Lean.ofReduceBool]"
        with self.assertRaises(ValueError):
            receive.check_dependencies(bad)

    def test_cross_isa_order_identity(self):
        elf_want = (HERE / 'orders' / f'{receive.ELF_GATE_CID}.ocl').read_bytes()
        b32_want = (HERE / 'orders' / f'{receive.B32_VERDICT_CID}.ocl').read_bytes()
        for arch, path in (('x86_64', self.elf_x86), ('arm64', self.elf_arm)):
            res = self.pack_res[('elf', arch)]
            self.assertEqual(res['contract_b32'], receive.ELF_GATE_CID)
            elf = ode_audit.parse_elf64(path.read_bytes())
            self.assertEqual(elf['by_name']['.ode.ocl'][0]['body'], elf_want)
        for arch, path in (('x86_64', self.b32_x86), ('arm64', self.b32_arm)):
            res = self.pack_res[('b32', arch)]
            self.assertEqual(res['contract_b32'], receive.B32_VERDICT_CID)
            elf = ode_audit.parse_elf64(path.read_bytes())
            self.assertEqual(elf['by_name']['.ode.ocl'][0]['body'], b32_want)

    def test_lean_receipt_and_controls_both_isas(self):
        for arch, elf_o, b32_o in (
            ('x86_64', self.elf_x86, self.b32_x86),
            ('arm64', self.elf_arm, self.b32_arm),
        ):
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as tmp:
                    _, n_ctrl = receive.receive(arch, elf_o, b32_o, Path(tmp), test=True)
                    self.assertEqual(n_ctrl, 54)

    def test_live_shadow_native_x86_64(self):
        if platform.system() != 'Linux' or platform.machine() not in ('x86_64', 'AMD64'):
            self.skipTest('Linux x86-64 native ELF64 shared-library execution only')
        with tempfile.TemporaryDirectory() as tmp:
            b3_ar = Path(tmp) / 'b3_stream_x86.a'
            cmd = [
                str(ROOT / 'ode'),
                'pack', str(ROOT / 'examples' / 'b3stdin' / 'alice_blake3_stream.ode'),
                '--target', 'x86-64',
                '--contract', str(ROOT / 'examples' / 'b3stdin' / 'orders' / 'stream' / 'x86_64'),
                '--verifier', 'both',
                '--out', str(b3_ar),
            ]
            subprocess.run(cmd, cwd=ROOT, check=True)
            n_real, n_ctrl = shadow.run_shadow(
                self.elf_x86, self.b32_x86, b3_ar,
                [self.elf_x86, self.b32_x86, self.elf_arm, self.b32_arm],
            )
            self.assertEqual(n_real, 9)
            self.assertEqual(n_ctrl, 41)


if __name__ == '__main__':
    unittest.main(verbosity=2)
