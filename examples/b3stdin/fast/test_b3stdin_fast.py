#!/usr/bin/env python3
"""End-to-end dual-ISA verification, composition, execution, and Lean 4 receipt tests for `b3stdin-fast`.

Tests both standalone zero-libc Linux ELF64 executables:
  - x86-64 AVX-512 16/32-way streaming (`b3stdin-fast-x86_64`, `needs(avx512)`)
  - AArch64 NEON streaming, two groups of four lanes (`b3stdin-fast-arm64`, `needs=none`)

Stages verified cold (`ODE_PROOF_CACHE=0`, `--verifier both`):
  1. Independent Bob-first conditional build & audit (`requires=6`, zero Alice files).
  2. Independent Alice parallel build & dual-verifier audit of all 6 library objects per ISA.
  3. Carol zero-compiler / zero-prover link (`ode_link.link`) + dual-verifier 100% `.text` audit.
  4. Independent Lean 4 mathematical-BLAKE3 soundness receipt (`fast_receive.py --controls`),
     verifying all 10 `#print axioms` are strictly `[Classical.choice, Quot.sound, propext]`
     and refusing all 62 (x86-64) + 55 (arm64) = 117/117 negative mutation controls.
  5. Live execution on Linux (native x86-64 + `qemu-aarch64` arm64):
     - 35/35 official BLAKE3 test vectors (0..102,400 B),
     - 19/19 128 KiB streaming / binary-carry boundary sizes (0..524,288 B),
     - chunked partial-`read()` pipe streaming (73 B & 4,099 B writes across 300,000 B),
     - closed-stdout I/O error exit code 1.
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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_fast_runner
import fast_receive
import ode_audit
import ode_canon
import ode_exec
import ode_link

BOB_HEX_ODE = ROOT / "examples" / "b3stdin" / "bob_hex.ode"
VECTORS = ROOT / "reference" / "blake3-servil" / "test_vectors" / "test_vectors.json"

ARCH_SPECS = {
    "x86-64": {
        "pack_target": "x86_64",
        "alice_ode": HERE / "alice_b3_fast_x86.ode",
        "orders_dir": HERE / "orders" / "x86_64",
        "carol_ocl": HERE / "carol_b3stdin_fast_x86_64.acc",
        "carol_cid": "h3b4pmvndmyl5w2zd7cbfgytk36soxz6zhjuixa2azj7fv5pqheq",
        "roles": bob_fast_runner.ROLES_X86,
        "controls_expected": 62,
    },
    "arm64": {
        "pack_target": "arm64",
        "alice_ode": HERE / "alice_b3_fast_arm.ode",
        "orders_dir": HERE / "orders" / "arm64",
        "carol_ocl": HERE / "carol_b3stdin_fast_arm64.acc",
        "carol_cid": "6xaw5gu3pruexddkuc4trgcgcq24hvpz7pdvkxnpn47l27v4mgcq",
        "roles": bob_fast_runner.ROLES_ARM,
        "controls_expected": 55,
    },
}


def _pack_worker(args):
    ode_path, out_path, fn_name, pack_target, expect_cid = args
    ode_audit.pack_verified(
        str(ode_path), str(out_path), fn_name=fn_name, target=pack_target, verifier="both",
    )
    res = ode_audit.audit_binary(str(out_path), expect_contract=expect_cid, verifier="both")
    if res["verdict"] != "shown":
        raise RuntimeError(f"audit failed for {fn_name} ({pack_target}): {res}")
    return fn_name, str(out_path), res["contract_b32"]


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
        cls.td_obj = tempfile.TemporaryDirectory(prefix="test_b3stdin_fast_")
        cls.td = Path(cls.td_obj.name)
        cls.runners = {}
        cls.bins = {}

        # Stage 1 (Bob FIRST — zero Alice files touched): build bob_hex.o and runner.a on both ISAs.
        for target, spec in ARCH_SPECS.items():
            tdir = cls.td / target
            tdir.mkdir(parents=True, exist_ok=True)
            hex_obj = tdir / "bob_hex.o"
            ode_audit.pack_verified(
                str(BOB_HEX_ODE), str(hex_obj), fn_name="hex64_nl",
                target=spec["pack_target"], verifier="both",
            )
            archive, needs = bob_fast_runner.build_runner(
                target, spec["roles"], str(spec["orders_dir"]),
                str(spec["carol_ocl"]), hex_obj.read_bytes(),
            )
            order_bytes = spec["carol_ocl"].read_bytes()
            rep = ode_link.audit(archive, needs, order_bytes, verifier="both")
            assert not rep["errors"], f"Bob conditional audit failed ({target}): {rep['errors']}"
            assert rep["verdict"] is None, f"Bob runner must remain conditional: {rep}"
            assert len(rep["requires"]) == 6, f"expected 6 requires, got {rep['requires']}"
            runner_a = tdir / "runner.a"
            ode_link.publish(str(runner_a), archive)
            cls.runners[target] = (runner_a, needs, order_bytes)

        # Stage 2 (Alice independently): pack and dual-verify all 12 library objects (6 per ISA)
        # in separate OS processes (`ProcessPoolExecutor`, avoiding shared compiler module state).
        jobs = []
        for target, spec in ARCH_SPECS.items():
            tdir = cls.td / target
            for role, cid in spec["roles"].items():
                jobs.append((spec["alice_ode"], tdir / f"{role}.o", role, spec["pack_target"], cid))
        workers = min(len(jobs), max(1, (os.cpu_count() or 2)))
        with ProcessPoolExecutor(max_workers=workers) as pool:
            packed = list(pool.map(_pack_worker, jobs))
        assert len(packed) == 12

        # Stage 3 (Carol — zero compiler, zero prover): link runner.a + lib.a and dual-verify 100% .text.
        for target, spec in ARCH_SPECS.items():
            tdir = cls.td / target
            runner_a, needs, order_bytes = cls.runners[target]
            lib_objs = [(tdir / f"{role}.o").read_bytes() for role in spec["roles"]]
            lib_a = tdir / "lib.a"
            ode_link.publish(str(lib_a), ode_link.archive(lib_objs))
            out_bin = tdir / f"b3stdin-fast-{spec['pack_target']}"
            ode_link.link(
                lib_a.read_bytes(), runner_a.read_bytes(), needs,
                order_bytes, str(out_bin), verifier="both",
            )
            cls.bins[target] = out_bin

    @classmethod
    def tearDownClass(cls):
        cls.td_obj.cleanup()

    def test_01_dual_verifier_100pct_text_and_wx_elf_both_isas(self):
        for target, spec in ARCH_SPECS.items():
            out_bin = self.bins[target]
            with self.subTest(target=target):
                res = ode_exec.audit_executable(
                    str(out_bin), expect_ocl_path=str(spec["carol_ocl"]), verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", res.get("errors"))
                self.assertEqual(res["contract_b32"], spec["carol_cid"])
                self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                cov = res["coverage"]
                self.assertEqual(cov["code_bytes"], cov["text_bytes"])
                self.assertEqual(cov["extra_exec_sections"], 0)
                self.assertEqual(cov["hooks"], 0)
                self.assertEqual(cov["undef_symbols"], 0)
                elf = ode_exec.parse_elf64_exec(out_bin.read_bytes())
                p_types = [p["type"] for p in elf["phdrs"]]
                self.assertIn(ode_exec.PT_GNU_STACK, p_types)
                for p in elf["phdrs"]:
                    if p["type"] == ode_exec.PT_GNU_STACK:
                        self.assertEqual(p["flags"], ode_exec.PF_R | ode_exec.PF_W)
                    elif p["type"] == ode_exec.PT_LOAD:
                        self.assertEqual(p["flags"] & ode_exec.PF_W, 0)

    def test_02_lean4_mathematical_blake3_receipt_and_117_controls(self):
        total_refused = 0
        for idx, (target, spec) in enumerate(ARCH_SPECS.items()):
            out_bin = self.bins[target]
            with self.subTest(target=target):
                res = fast_receive.run_receipt(str(out_bin), controls=True, rebuild=(idx == 0))
                self.assertEqual(res["verdict"], "shown")
                self.assertEqual(res["contract_b32"], spec["carol_cid"])
                self.assertEqual(res["axioms"], ["Classical.choice", "Quot.sound", "propext"])
                self.assertEqual(res["controls_refused"], spec["controls_expected"])
                self.assertEqual(res["controls_total"], spec["controls_expected"])
                total_refused += res["controls_refused"]
        self.assertEqual(total_refused, 117)

    def test_03_live_execution_vectors_128kib_boundaries_pipe_and_io_error(self):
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
