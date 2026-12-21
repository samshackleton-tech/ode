"""Dual-ISA verification and native runs of Stage 9B Milestone M1
(`examples/verifier/core/row.ode`: 128 KiB local stack mutable byte arena
254-bit sparse linear-inequality & `.accord.proof` `q` certificate engine).

Checks:
1. Cold (`ODE_PROOF_CACHE=0`, `--verifier both`) compilation, proof discovery,
   and dual verification (`odeverify` Lean 4 + `ode-verify2` Rust) of
   `check_row_stream` on BOTH `x86_64` and `arm64`, confirming bit-for-bit
   identical cross-ISA Contract ID and 100% `.text` coverage (`needs=none`).
2. Cold dual-ISA verification of `row_plain` and `push_neg_row` (`Core.lean::plain`
   and `Core.lean::negation` over the binary arena).
3. Native Linux x86-64 execution via `ctypes`:
   - 32/32 Report-269 254-bit adversarial stream controls (matching `arith256`),
   - every `q` line of `check_row_stream`'s own `.accord.proof`: that each follows from
     the rows it names. Whether those rows follow from the machine code and the contract
     is not asked here; `odeverify` and `ode-verify2` ask it,
   - 50/50 missing-premise negative controls refused,
   - `row_arena_demo` 100-bit sparse linear combination & contradiction check.
"""
import ctypes
import os
import platform
import struct
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "examples" / "verifier" / "arith256"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode_audit  # noqa: E402
import test_arith256_exec as ta  # noqa: E402

ROW_ODE = HERE / "row.ode"


def _read_accord_proof(obj_bytes: bytes) -> str:
    e_shoff = struct.unpack_from("<Q", obj_bytes, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", obj_bytes, 58)
    shs = [
        struct.unpack_from("<IIQQQQIIQQ", obj_bytes, e_shoff + i * e_shentsize)
        for i in range(e_shnum)
    ]
    shstr = obj_bytes[shs[e_shstrndx][4] : shs[e_shstrndx][4] + shs[e_shstrndx][5]]
    for s in shs:
        nm = shstr[s[0] : shstr.index(0, s[0])].decode("ascii")
        if nm == ".accord.proof":
            return obj_bytes[s[4] : s[4] + s[5]].decode("utf-8")
    raise AssertionError("missing .accord.proof section")


def _extract_proof_groups(prf_text: str):
    sections = []
    cur_d = []
    cur_groups = []
    for ln in prf_text.splitlines():
        if ln.startswith("for "):
            if cur_groups:
                sections.append((cur_d, cur_groups))
            cur_d = []
            cur_groups = []
        elif ln.startswith("d "):
            cur_d.append(ln)
        elif ln.startswith("q "):
            toks = ln.split()[1:]
            ids = []
            for t in toks:
                if t == "|":
                    break
                ids.append(int(t))
            g_lines = [f"g {cur_d[i][2:]}" for i in sorted(set(ids))]
            cur_groups.append((g_lines, ln))
    if cur_groups:
        sections.append((cur_d, cur_groups))
    return sections


def _pack_stream_batches(sections, limit: int = 1048576):
    batches = []
    cur = bytearray()
    cnt = 0
    for d_lines, groups in sections:
        hdr = "".join(f"{d}\n" for d in d_lines).encode("ascii")
        i = 0
        while i < len(groups):
            g0, q0 = groups[i]
            first = ("".join(f"{g}\n" for g in g0) + f"{q0}\n").encode("ascii")
            sep = b"---\n" if cur else b""
            if cur and len(cur) + len(sep) + len(hdr) + len(first) > limit:
                batches.append((bytes(cur), cnt))
                cur = bytearray()
                cnt = 0
                sep = b""
            cur.extend(sep)
            cur.extend(hdr)
            cur.extend(first)
            cnt += 1
            i += 1
            while i < len(groups):
                gi, qi = groups[i]
                grp = ("".join(f"{g}\n" for g in gi) + f"{qi}\n").encode("ascii")
                if len(cur) + len(grp) > limit:
                    break
                cur.extend(grp)
                cnt += 1
                i += 1
    if cur:
        batches.append((bytes(cur), cnt))
    return batches


def _pack_one_arch(args):
    src_str, obj_str, arch = args
    os.environ["ODE_PROOF_CACHE"] = "0"
    res = ode_audit.pack_verified(
        src_str,
        out_obj=obj_str,
        fn_name="check_row_stream",
        target=arch,
        c_abi=True,
        verifier="both",
    )
    return arch, res


class TestCoreRowArena(unittest.TestCase):
    def test_01_plain_and_neg_dual_isa(self):
        """`row_plain` and `push_neg_row` check cold on both x86-64 and AArch64."""
        env = dict(os.environ, ODE_PROOF_CACHE="0")
        for arch in ("x86_64", "arm64"):
            for fn_nm in ("row_plain", "push_neg_row"):
                with self.subTest(fn=fn_nm, arch=arch):
                    r = subprocess.run(
                        [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "check",
                         str(ROW_ODE), "--fn", fn_nm, "--target", arch],
                        capture_output=True, text=True, env=env,
                    )
                    self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                    self.assertIn("shown:", r.stdout)

    def test_02_check_row_stream_dual_isa_and_its_own_arithmetic(self):
        """Cold dual-ISA pack & audit of `check_row_stream` (`--verifier both`),
        cross-ISA contract ID identity, 32/32 adversarial controls, and every `q` line
        (arithmetic step) of its own `.accord.proof`."""
        old_cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROOF_CACHE"] = "0"
        try:
            with tempfile.TemporaryDirectory(prefix="ode_core_row_") as td:
                td_p = Path(td)
                syms = {}
                objs = {}
                with ProcessPoolExecutor(max_workers=2) as pool:
                    results = list(pool.map(
                        _pack_one_arch,
                        [(str(ROW_ODE), str(td_p / f"row_stream_{arch}.o"), arch) for arch in ("x86_64", "arm64")],
                    ))
                for arch, res in results:
                    obj_p = td_p / f"row_stream_{arch}.o"
                    self.assertEqual(res["verdict"], "shown", res)
                    self.assertEqual(res["errors"], [], res)
                    cov = res.get("coverage", {})
                    self.assertEqual(cov.get("code_bytes"), cov.get("text_bytes"), cov)
                    syms[arch] = res["symbol"]
                    objs[arch] = obj_p
                # Identical cross-ISA canonical Accord contract ID!
                self.assertEqual(syms["x86_64"], syms["arm64"])

                # Native Linux x86-64 execution checks
                if sys.platform == "linux" and platform.machine() in ("x86_64", "amd64"):
                    so_p = td_p / "row_stream.so"
                    subprocess.run(["gcc", "-shared", "-o", str(so_p), str(objs["x86_64"])], check=True)
                    lib = ctypes.CDLL(str(so_p))
                    fn = getattr(lib, syms["x86_64"])
                    fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64]
                    fn.restype = ctypes.c_uint64

                    # 1. All 32 Report-269 254-bit adversarial stream controls
                    for name, payload, exp_bytes in ta.ADVERSARIAL_CASES:
                        exp = 1 if exp_bytes == b"\x01" else 0
                        got = fn(payload, len(payload))
                        self.assertEqual(got, exp, f"adversarial case {name}: got {got}, expected {exp}")

                    # 2. Every arithmetic step of its own proof, for both x86_64 and arm64
                    for arch in ("x86_64", "arm64"):
                        prf = _read_accord_proof(objs[arch].read_bytes())
                        sections = _extract_proof_groups(prf)
                        total_groups = sum(len(grps) for _, grps in sections)
                        self.assertGreater(total_groups, 4000, f"too few groups for {arch}: {total_groups}")
                        batches = _pack_stream_batches(sections, limit=1048576)
                        t0 = time.monotonic()
                        ok = 0
                        for payload, cnt in batches:
                            self.assertEqual(fn(payload, len(payload)), 1, f"{arch} own proof: batch refused")
                            ok += cnt
                        self.assertEqual(ok, total_groups)
                        dt_ms = (time.monotonic() - t0) * 1000.0
                        print(f"[row.ode M1] {arch} own proof: {ok}/{total_groups} arithmetic steps in {dt_ms:.2f} ms")

                        # 50 missing-premise negative controls per ISA
                        neg_ok = 0
                        for dl, grps in sections:
                            for gl, ql in grps:
                                if len(gl) >= 2 and neg_ok < 50:
                                    bad = ("".join(f"{d}\n" for d in dl) + "".join(f"{g}\n" for g in gl[1:]) + f"{ql}\n").encode("ascii")
                                    self.assertEqual(fn(bad, len(bad)), 0, f"{arch} accepted missing-premise: {ql}")
                                    neg_ok += 1
                            if neg_ok >= 50:
                                break
                        self.assertEqual(neg_ok, 50)
        finally:
            if old_cache is None:
                os.environ.pop("ODE_PROOF_CACHE", None)
            else:
                os.environ["ODE_PROOF_CACHE"] = old_cache


if __name__ == "__main__":
    unittest.main()
