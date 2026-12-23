"""Dual-ISA verification and native execution tests for `carol_fn_verify.ode`:
end-to-end pure-Ode (`needs=[]`, O(1) stack) verifier composing `acc_lex` +
`acc_parse` + `seval_core` + `acc_eval_bridge` + `arm64_tab_parse` +
`arm64_tab_decode` + `arm64_cfg_verify` + `x86_tab_parse` + `x86_tab_decode` +
`x86_cfg_verify` + `sym_exec` + `row` + `cfg_verify`.

Parses Carol's raw `.acc` contract text, evaluates her `ensures stdout == E`
postcondition (`acc_eval_bridge`), parses raw `core/x86.tab` or `arm64/arm64.tab`,
decodes Alice's real x86-64 or AArch64 machine code, verifies every reachable CFG
path with live 254-bit Farkas dead-branch proofs, loop widening, strict measure
decrease, and constant-time noninterference, and verifies that EVERY `ret` returns
the EXACT concrete trace-clean value required by Carol's `.acc` contract."""
import ctypes
import os
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "arm64", "core", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402
import test_row  # noqa: E402

EXPECTED_CID = "swlp447bafs3sbeqaukuwyw2cvmpztcejdm7xff37n7vfi7gqrxq"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "carol_fn_verify.ode"), str(out_obj),
            fn_name="carol_fn_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _env_entry(name: str, kind: int, lo: int, hi: int = 0) -> bytes:
    nb = name.encode("ascii")
    return bytes([len(nb)]) + nb.ljust(15, b"\x00") + struct.pack("<4I", kind, lo & 0xFFFFFFFF, hi & 0xFFFFFFFF, 0)


def _pbuf(clean_mask: int, loop_pc: int, dec_reg: int, pops: bytes, farkas: bytes = b"") -> bytes:
    return struct.pack("<4I", clean_mask, loop_pc, dec_reg, len(pops)) + pops + farkas


def _bundle(arch: int, env: bytes, code: bytes, pbuf: bytes) -> bytes:
    return struct.pack("<4I", arch, len(env), len(code), len(pbuf)) + env + code + pbuf


class TestCarolFnVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_carolfn_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"carolfn_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(arch, p)

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_cold_dual_isa_pack_and_audit(self):
        cids = {}
        for arch in ("x86_64", "arm64"):
            res = self.res[arch]
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
            self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
            self.assertEqual(res["obligations"]["needs"], [], res)
            cov = res["coverage"]
            self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
            self.assertEqual(cov["undef_symbols"], 0, cov)
            self.assertEqual(cov["hooks"], 0, cov)
            cids[arch] = res["contract_b32"]
        self.assertEqual(cids["x86_64"], cids["arm64"])

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_carol_acc_to_real_x86_and_arm64_machine_code(self):
        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        a64_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}

        def asm_a64(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        with tempfile.TemporaryDirectory(prefix="ode_carolfnnat_") as td:
            so = Path(td) / "carolfn.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            elf = ode_audit.parse_elf64(self.objs["x86_64"].read_bytes())
            prf_txt = elf["by_name"][".accord.proof"][0]["body"].decode("utf-8")
            good_farkas, n_grp = test_row._pack_stream_batches(test_row._extract_proof_groups(prf_txt)[:1])[0]
            self.assertGreater(n_grp, 0)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = ctypes.c_uint64

            def run(carol_acc: str, tab_b: bytes, bun: bytes) -> int:
                ab = carol_acc.encode("utf-8")
                buf_a = (ctypes.c_ubyte * max(1, len(ab))).from_buffer_copy(ab or b"\x00")
                buf_t = (ctypes.c_ubyte * max(1, len(tab_b))).from_buffer_copy(tab_b)
                buf_b = (ctypes.c_ubyte * max(1, len(bun))).from_buffer_copy(bun)
                return int(fn(buf_a, len(ab), buf_t, len(tab_b), buf_b, len(bun)))

            # 1. Real x86-64 machine code against Carol's `.acc`: `(10 + 32) + (50 - 8) == 84`
            carol_84 = "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + (50 - 8)\n}\n"
            carol_126 = "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + 84\n}\n"
            # Fall-through returns 84; taken `jne` (`rax != rax`) is genuinely unreachable (refuted by `q 0\nq 0\n`)
            x86_code = (
                bytes([0x48, 0x39, 0xC0])                               # cmp rax, rax
                + bytes([0x75, 0x08])                                   # jne +8 -> 13 (dead!)
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 84)     # mov rax, 84
                + bytes([0xC3])                                         # ret
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 99)     # mov rax, 99
                + bytes([0xC3])                                         # ret
            )
            # Dead taken branch (`t=0`, `f=1`) refuted from live SSA path facts -> 0 (shown!)
            self.assertEqual(run(carol_84, x86_tab, _bundle(62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), 0)
            # Without Farkas proof -> 10!
            self.assertEqual(run(carol_84, x86_tab, _bundle(62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([0, 1]), b""))), 10)
            # Adversarial: reachable `cmp rax, rcx; je` paired with foreign Farkas proof -> 10!
            x86_reach = bytes([0x48, 0x39, 0xC8, 0x74, 0x08]) + x86_code[5:]
            self.assertEqual(run(carol_84, x86_tab, _bundle(62, b"", x86_reach, _pbuf(0b11, 999, 0, bytes([0, 1]), good_farkas))), 10)
            # Both branches live -> taken branch returns 99 != 84 -> 11 (postcondition mismatch)!
            self.assertEqual(run(carol_84, x86_tab, _bundle(62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([1, 1])))), 11)
            # Carol demands 126 instead of 84 on the exact same machine code -> 11!
            self.assertEqual(run(carol_126, x86_tab, _bundle(62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), 11)
            # Trace leak (`rax` not clean at `cmp`/`jne`) -> 4!
            self.assertEqual(run(carol_84, x86_tab, _bundle(62, b"", x86_code, _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), 4)

            # 2. Real AArch64 machine code against Carol's `.acc` with `with [2: 77, 5: 84][5]`
            carol_with = "executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 5: 84])[5]\n}\n"
            env_buf = _env_entry("buf", 2, 0)
            a64_ok = asm_a64([
                ("mov_ri", {"D": "x0", "I": 40}),
                ("mov_ri", {"D": "x1", "I": 44}),
                ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}),
                ("ret", {}),
            ])
            a64_bad = asm_a64([
                ("mov_ri", {"D": "x0", "I": 40}),
                ("mov_ri", {"D": "x1", "I": 43}),
                ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}),
                ("ret", {}),
            ])
            self.assertEqual(run(carol_with, a64_tab, _bundle(183, env_buf, a64_ok, _pbuf(0, 999, 0, b""))), 0)
            self.assertEqual(run(carol_with, a64_tab, _bundle(183, env_buf, a64_bad, _pbuf(0, 999, 0, b""))), 11)

            # 3. Malformed Carol `.acc` -> 12!
            self.assertEqual(run("executable { broken", a64_tab, _bundle(183, env_buf, a64_ok, _pbuf(0, 999, 0, b""))), 12)


if __name__ == "__main__":
    unittest.main()
