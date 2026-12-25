"""The programs `gate-check` and `exec-gate-check`, from parts that are made apart.

    python3 examples/gate/test_programs.py

Build both verifiers and `Receipt` first. Bob makes his part of each program (`bob_copy_want.ode`, `bob_short.ode`, and a `_start`) from Carol's contracts
alone, before there is a function that keeps one of her orders. Alice's functions are made from the orders. Carol puts them together with no compiler and
no prover, on both processors, and Lean says what the contracts of the programs mean. On x86-64 Linux the programs then run: `gate-check` on objects,
`exec-gate-check` on programs, themselves among them, and each on files with one fault made to mislead it.
"""
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "lang"), str(HERE.parent), str(HERE)]

import bob_exec_gate_runner
import bob_gate_runner
import faulty
import ode_audit
import ode_link
import receipt
from delivered import File
from faulty import another

ALICE = {"elf_gate": bob_gate_runner.ELF_GATE_CID, "exec_gate": bob_exec_gate_runner.EXEC_GATE_CID,
         "b3_hdr": bob_gate_runner.B3_HDR_CID, "b32_verdict": bob_gate_runner.B32_VERDICT_CID}
BOB = {"bob_copy_want": "ylxvmnwy3eamx74mp53chzoa3jc6w7aamigzoqnvfpr7bt4ml2hq", "bob_short": "vo5zhb2t7fauvvcpipzn73d7botkon6qsd2eqtkgylwzdexx5siq"}
# each program: Bob's part, Alice's function for it, the contract, how many functions it has, what its contract means, and the longest input
PROGRAMS = {"gate-check": (bob_gate_runner, "elf_gate", "n5u7j4mvdp75ept4tavu23qrgzmqpeoknvdugmev3h2sv3v534ra", 65, "GateExec", 1048576),
            "exec-gate-check": (bob_exec_gate_runner, "exec_gate", "5wbwkz2eeski4cto2ondsg2trvgiovqe2qrumfgdw2uq6zdxsmra", 71, "ExecGateExec", 1769472)}
MACHINES = {"x86_64": "x86-64", "arm64": "arm64"}
RUNS = platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64")


def pack(source, arch, cid, out):
    res = ode_audit.pack_verified(str(HERE / f"{source}.ode"), str(out), target=arch, c_abi=True, verifier="both")
    assert (res["verdict"], res["contract_b32"]) == ("shown", cid), (source, arch, res)
    return out.read_bytes()


class Programs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="gate_programs_")))
        with ProcessPoolExecutor(6) as pool:
            made = {(name, arch): pool.submit(pack, name, arch, cid, cls.tmp / f"{name}_{arch}.o") for name, cid in (ALICE | BOB).items() for arch in MACHINES}
            cls.objects = {key: job.result() for key, job in made.items()}
        cls.parts, cls.programs = {}, {}
        for name, (runner, function, cid, functions, _, _) in PROGRAMS.items():
            for arch, target in MACHINES.items():
                part = runner.build_runner(target, *(cls.objects[own, arch] for own in BOB)).bytes()
                res = ode_audit.audit(part, cid, requires=runner.NEEDS.values(), verifier="both")
                assert (res["verdict"], set(res["requires"])) == (None, {ALICE[f] for f in (function, "b3_hdr", "b32_verdict")}), res
                cls.parts[name, arch] = part
                cls.programs[name, arch] = out = cls.tmp / f"{name}-{arch}"
                res = ode_link.join([part, *(cls.objects[f, arch] for f in (function, "b3_hdr", "b32_verdict"))], out)
                assert (res["verdict"], res["contract_b32"], res["code"]["functions"]) == ("shown", cid, functions), res

    def test_what_does_not_go_together(self):
        for name, (_, function, cid, _, _, _) in PROGRAMS.items():
            with self.assertRaisesRegex(ValueError, "different machines"):
                ode_link.join([self.parts[name, "arm64"], *(self.objects[f, "x86_64"] for f in (function, "b3_hdr", "b32_verdict"))], self.tmp / "bad")
            with self.assertRaisesRegex(ValueError, "no file keeps the contract " + ALICE["b3_hdr"]):
                ode_link.join([self.parts[name, "x86_64"], *(self.objects[f, "x86_64"] for f in (function, "b32_verdict"))], self.tmp / "bad")
            for arch in MACHINES:                                           # one byte of its code is another
                file = File.of(self.programs[name, arch].read_bytes())
                first = file.functions[0]
                other = replace(file, functions=(replace(first, code=bytes([first.code[0] ^ 1]) + first.code[1:]), *file.functions[1:]))
                self.assertEqual({v["ok"] for v in ode_audit.ask(other.bytes(), cid, verifier="both").values()}, {False}, (name, arch))

    def test_what_the_contracts_mean(self):
        for name, (_, _, cid, _, source, _) in PROGRAMS.items():
            files = [self.programs[name, arch] for arch in MACHINES]
            receipt.receive(HERE / f"{source}.lean", cid, *files)
            self.assertEqual(receipt.controls(HERE / f"{source}.lean", files[0].read_bytes()), {"GateExec": 79, "ExecGateExec": 82}[source] + 3)

    def says(self, name, data, asked):
        r = subprocess.run([self.programs[name, "x86_64"]], input=asked.encode() + data, capture_output=True)
        self.assertEqual((r.returncode, r.stderr), (0, b""))
        return r.stdout

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_what_both_do_with_any_input(self):
        for name, (_, _, _, _, _, most) in PROGRAMS.items():
            for size in (0, 1, 51, most):
                self.assertEqual(self.says(name, b"a" * size, ""), b"0\n", (name, size))
            r = subprocess.run([self.programs[name, "x86_64"]], input=b"a" * (most + 1), capture_output=True)
            self.assertEqual((r.returncode, r.stdout), (1, b""), name)

    def in_pieces(self, name, data):
        """What the program says when its input comes 13 bytes at a time."""
        proc = subprocess.Popen([self.programs[name, "x86_64"]], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

        def feed():
            with proc.stdin as f:
                for k in range(0, len(data), 13):
                    f.write(data[k:k + 13])
                    f.flush()
        thread = threading.Thread(target=feed)
        thread.start()
        with proc.stdout as f:
            said = f.read()
        thread.join()
        self.assertEqual(proc.wait(), 0)
        return said

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_gate_check_on_objects(self):
        for (source, arch), data in self.objects.items():
            cid = (ALICE | BOB)[source]
            self.assertEqual(self.says("gate-check", data, cid), b"1\n", (source, arch))
            self.assertEqual(self.says("gate-check", data, another(cid)), b"0\n", (source, arch))
            self.assertEqual(self.says("exec-gate-check", data, cid), b"0\n", (source, arch))
        data, cid = self.objects["elf_gate", "x86_64"], ALICE["elf_gate"]
        self.assertEqual(self.in_pieces("gate-check", cid.encode() + data), b"1\n")
        for what, other, asked in faulty.objects(data, cid):
            with self.subTest(what): self.assertEqual(self.says("gate-check", other, asked), b"0\n")

    @unittest.skipUnless(RUNS, "runs on x86-64 Linux")
    def test_exec_gate_check_on_programs(self):
        for (name, arch), path in self.programs.items():
            data, cid = path.read_bytes(), PROGRAMS[name][2]
            self.assertEqual(self.says("exec-gate-check", data, cid), b"1\n", (name, arch))
            self.assertEqual(self.says("exec-gate-check", data, another(cid)), b"0\n", (name, arch))
        name, cid = "exec-gate-check", PROGRAMS["exec-gate-check"][2]
        self.assertEqual(self.in_pieces(name, cid.encode() + self.programs[name, "x86_64"].read_bytes()), b"1\n")
        for arch in MACHINES:
            for what, other, asked in faulty.programs(self.programs[name, arch].read_bytes(), cid):
                with self.subTest(what, arch=arch): self.assertEqual(self.says(name, other, asked), b"0\n")


if __name__ == "__main__":
    unittest.main()
