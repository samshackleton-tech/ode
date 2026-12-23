"""Dual-ISA verification and native execution tests for `acc_eval_bridge.ode`:
composes `acc_lex` + `acc_parse` + `seval_core` (`needs=[]`, O(1) stack) to parse
raw canonical `.acc` files into the 512 KiB AST arena and iteratively evaluate
`ensures stdout == E` into `seval_core`'s 8 KiB hash-consed DAG (64-bit constant
folding, algebraic normalization, `if/else`, and read-over-write `get(put)` on
`with [k: v, ...]`)."""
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
p = str(ROOT / "lang")
if p not in sys.path:
    sys.path.insert(0, p)

import ode_audit  # noqa: E402

EXPECTED_CID = "pkc3qvqpx24hm4bxprrzp75rjo3qtacz5ea5x2uqoxhn7lrjmehq"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "acc_eval_bridge.ode"), str(out_obj),
            fn_name="eval_exec_acc", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _env_entry(name: str, kind: int, lo: int, hi: int = 0) -> bytes:
    nb = name.encode("ascii")
    assert 1 <= len(nb) <= 15
    return bytes([len(nb)]) + nb.ljust(15, b"\x00") + struct.pack("<4I", kind, lo & 0xFFFFFFFF, hi & 0xFFFFFFFF, 0)


class TestAccEvalBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_abridge_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"abridge_{arch}.o"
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
    def test_02_native_acc_ast_to_seval_dag(self):
        with tempfile.TemporaryDirectory(prefix="ode_abridgenat_") as td:
            so = Path(td) / "abridge.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = None

            def run(acc_text: str, env_bytes: bytes = b"") -> tuple:
                dst = (ctypes.c_ubyte * 32)()
                sb = acc_text.encode("utf-8")
                sbuf = (ctypes.c_ubyte * max(1, len(sb))).from_buffer_copy(sb or b"\x00")
                ebuf = (ctypes.c_ubyte * max(1, len(env_bytes))).from_buffer_copy(env_bytes or b"\x00")
                fn(dst, sbuf, len(sb), ebuf, len(env_bytes))
                return struct.unpack("<8I", bytes(dst))

            # 1. Constant folding (`+`/`-`) and `mul` identities (`* 1`, `* 0`, symbolic `*`)
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + (50 - 8)\n}\n"
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 84))
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) * 1\n}\n"
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 42))
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) * 0\n}\n"
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 0))
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) * 2\n}\n"
            )
            self.assertEqual((ok, err, ltag), (1, 0, 10))

            # 2. Symbolic algebraic identities across `^`, `&`, `|` (catches op-code swaps!)
            env_x = _env_entry("x", 1, 7)
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (x + 0) ^ x\n}\n",
                env_x,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 0))
            self.assertGreaterEqual(nrew, 2)
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (x & x) | 0\n}\n",
                env_x,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 1, 7))
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == x & 0\n}\n",
                env_x,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 0))

            # 3. Branch folding: if 3 < 5 { x +% 7 } else { 99 } with x = 35 -> 42
            env_35 = _env_entry("x", 0, 35)
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == if 3 < 5 { x +% 7 } else { 99 }\n}\n",
                env_35,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 42))

            # 4. Read-over-write `get(put(...))` directly on parsed `.acc` `with [k: v, ...]`
            env_buf = _env_entry("buf", 2, 0)
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 5: 99])[2]\n}\n",
                env_buf,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 77))

            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 5: 99])[5]\n}\n",
                env_buf,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 99))

            # Left-to-right overwrite order: later `[2: 99]` shadows earlier `[2: 77]` -> 99!
            ok, err, nvals, ncmds, nrew, lid, ltag, la = run(
                "executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 2: 99])[2]\n}\n",
                env_buf,
            )
            self.assertEqual((ok, err, ltag, la), (1, 0, 0, 99))

            # 5. Fail-closed controls: unknown identifier -> err=3; bad `.acc` syntax -> err=1
            ok, err, *_ = run("executable {\n  stack(4096)\n  ensures stdout == nope + 1\n}\n")
            self.assertEqual((ok, err), (0, 3))
            ok, err, *_ = run("executable { broken")
            self.assertEqual((ok, err), (0, 1))


if __name__ == "__main__":
    unittest.main()
