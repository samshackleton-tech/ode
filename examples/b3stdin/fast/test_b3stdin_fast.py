"""The fast `b3stdin`: a program that writes the BLAKE3 hash of its input, with AVX-512 on x86-64 and NEON on AArch64.

    python3 examples/b3stdin/fast/test_b3stdin_fast.py

Build both verifiers and `Receipt` first. Bob makes his part of the program from Carol's contracts alone (`bob_fast_runner.py`, `../bob_hex.ode`), before
there is a function that keeps one of her six orders. Alice's functions are made from the orders. Carol puts them together with no compiler and no
prover, and Lean says what the contract of the program means (`FastB3Exec.lean`). On Linux both programs then run, the one for AArch64 with
`qemu-aarch64` where the processor is another: on the 35 published test vectors, at the limits of their blocks, on input in small pieces, and with an
output that is closed.
"""
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "examples"), str(HERE)]

import bob_fast_runner
import ode_audit
import ode_canon
import ode_link
import receipt

VECTORS = ROOT / "reference" / "blake3-servil" / "test_vectors" / "test_vectors.json"
# for each processor: Alice's source, the contract of the program, her functions, the receipt and how many definitions the contract has
PROGRAMS = {"x86-64": ("alice_b3_fast_x86.ode", "llmhqsxmahqqas5lkvvmvmwshfqeblqhwtakmzo27n24wtarrwzq", bob_fast_runner.ROLES_X86, "FastB3Exec.x86_64", 56 + 2),
            "arm64": ("alice_b3_fast_arm.ode", "pi4lhgtajuwrp5inn447psmmrsjrea7vpzfu5ytt6jns6zj5jb7q", bob_fast_runner.ROLES_ARM, "FastB3Exec.arm64", 49 + 3)}


def pack(source, function, target, cid, out):
    res = ode_audit.pack_verified(str(source), str(out), fn_name=function, target=target.replace("-", "_"), verifier="both")
    assert res["verdict"] == "shown" and cid in (None, res["contract_b32"]), (function, target, res)
    return out.read_bytes()


def _exec_cmd(target, bin_path):
    if platform.system() != "Linux":
        return None
    mach = platform.machine()
    if target == "x86-64" and mach in ("x86_64", "AMD64"):
        return [str(bin_path)]
    if target == "arm64":
        if mach in ("aarch64", "arm64"):
            return [str(bin_path)]
        qa = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
        return [qa, str(bin_path)] if qa else None
    return None


class TestB3StdinFast(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="b3stdin_fast_")))
        cls.bins = {target: tmp / f"b3stdin-fast-{target}" for target in PROGRAMS}
        with ProcessPoolExecutor() as pool:
            hexes = {target: pool.submit(pack, HERE.parent / "bob_hex.ode", "hex64_nl", target, None, tmp / f"hex-{target}.o") for target in PROGRAMS}
            alice = {target: [pool.submit(pack, HERE / source, role, target, cid, tmp / f"{role}-{target}.o") for role, cid in roles.items()]
                     for target, (source, _, roles, _, _) in PROGRAMS.items()}
            for target, (_, cid, roles, _, _) in PROGRAMS.items():
                runner = bob_fast_runner.build_runner(target, hexes[target].result()).bytes()
                res = ode_audit.audit(runner, cid, requires=bob_fast_runner.needs_of(target).values(), verifier="both")
                assert (res["verdict"], set(res.get("requires"))) == ("conditional", set(roles.values())), res
                res = ode_link.join([runner, *(job.result() for job in alice[target])], cls.bins[target])
                assert (res["verdict"], res["contract_b32"]) == ("shown", cid), res

    def test_what_the_contracts_mean(self):
        for target, (_, cid, _, means, controls) in PROGRAMS.items():
            with self.subTest(target):
                report, = receipt.receive(HERE / "FastB3Exec.lean", cid, self.bins[target])
                self.assertEqual(report["means"], [means])
                self.assertEqual(receipt.controls(HERE / "FastB3Exec.lean", self.bins[target].read_bytes()), controls)

    def test_runs(self):
        if platform.system() != "Linux":
            self.skipTest("live ELF64 Linux execution requires Linux")
        with open(VECTORS, encoding="utf-8") as f:
            vectors = json.load(f)["cases"]
        self.assertEqual(len(vectors), 35)
        boundary_sizes = [
            0, 1, 63, 64, 65, 1023, 1024, 1025, 4096,
            32768, 65535, 65536, 131071, 131072, 131073,
            262144, 262145, 393216, 524288,
        ]
        for target in ("x86-64", "arm64"):
            cmd = _exec_cmd(target, self.bins[target])
            if cmd is None:
                continue
            with self.subTest(target=target):
                # 1. All 35 official BLAKE3 test vectors.
                for case in vectors:
                    n = case["input_len"]
                    msg = bytes(i % 251 for i in range(n))
                    want = (case["hash"][:64] + "\n").encode("ascii")
                    p = subprocess.run(cmd, input=msg, capture_output=True, check=False)
                    self.assertEqual(p.returncode, 0, f"{target} vec len={n}")
                    self.assertEqual(p.stdout, want, f"{target} vec len={n}")
                    self.assertEqual(p.stderr, b"")

                # 2. All 19 128 KiB streaming / binary-carry boundary sizes.
                for sz in boundary_sizes:
                    msg = bytes((i * 131 + 17) & 0xFF for i in range(sz))
                    want = (ode_canon.blake3_256(msg).hex() + "\n").encode("ascii")
                    p = subprocess.run(cmd, input=msg, capture_output=True, check=False)
                    self.assertEqual(p.returncode, 0, f"{target} boundary len={sz}")
                    self.assertEqual(p.stdout, want, f"{target} boundary len={sz}")
                    self.assertEqual(p.stderr, b"")

                # 3. Prime-chunked partial-read pipe streaming (300,000 B across 73 B & 4,099 B writes).
                stream_msg = bytes((i * 37 + 11) & 0xFF for i in range(300000))
                stream_want = (ode_canon.blake3_256(stream_msg).hex() + "\n").encode("ascii")
                for chunk_sz in (73, 4099):
                    r_fd, w_fd = os.pipe()
                    proc = subprocess.Popen(cmd, stdin=r_fd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    os.close(r_fd)
                    def _writer(data=stream_msg, step=chunk_sz, fd=w_fd):
                        try:
                            for off in range(0, len(data), step):
                                os.write(fd, data[off:off + step])
                        finally:
                            os.close(fd)
                    th = threading.Thread(target=_writer)
                    th.start()
                    out, err = proc.communicate()
                    th.join()
                    self.assertEqual(proc.returncode, 0, f"{target} pipe step={chunk_sz}")
                    self.assertEqual(out, stream_want, f"{target} pipe step={chunk_sz}")
                    self.assertEqual(err, b"")

                # 4. Closed stdout -> OS write error -> exit code 1.
                def _close_stdout():
                    os.close(1)
                p_err = subprocess.run(
                    cmd, input=b"", stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                    preexec_fn=_close_stdout, check=False,
                )
                self.assertEqual(p_err.returncode, 1, f"{target} closed stdout")


if __name__ == "__main__":
    unittest.main()
