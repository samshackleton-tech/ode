"""One block of BLAKE3 compressed in place on AArch64: the kernel, what its contract means, and runs.

    python3 examples/b3stdin/fast/test_compress.py

Build both verifiers and `Receipt` first. The function takes the arguments with which BLAKE3-Servil calls its own kernel for this. On an AArch64 machine it is
called in that way here, two further arguments included, and its results are compared with those of a compression written in Python.
"""
import ctypes
from pathlib import Path
import random
import struct
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "examples")]
import native
import ode_audit
import ode_canon
import receipt

CONTRACT_ID = "v4qq3jjvb7ox5ichekruyzh5fgjzvibkbx56pv6ygdtxtpbbpf7q"


class TestCompress(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.object = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="compress_"))) / "compress.o"
        res = ode_audit.pack_verified(str(HERE / "b3_compress_in_place.ode"), str(cls.object), fn_name="compress_in_place", target="arm64", verifier="both")
        assert (res["verdict"], res["contract_b32"]) == ("shown", CONTRACT_ID), res

    def test_what_the_contract_means(self):
        report, = receipt.receive(HERE / "CompressExec.lean", CONTRACT_ID, self.object)
        self.assertEqual(report["means"], ["CompressExec.compress"])
        self.assertEqual(receipt.controls(HERE / "CompressExec.lean", self.object.read_bytes()), 6 + 3)       # other definitions; another stack, limit or processor

    def test_runs(self):
        if native.MACHINE != "arm64": self.skipTest("this machine has another processor")
        compress = native.function(self.object, CONTRACT_ID)
        compress.argtypes, compress.restype = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_void_p], None
        rng = random.Random(3)
        for _ in range(2000):
            h, block, t, n, flags = [rng.getrandbits(32) for _ in range(8)], rng.randbytes(64), rng.getrandbits(rng.choice((1, 8, 33, 64))), rng.randrange(65), rng.randrange(256)
            cv, message = (ctypes.c_uint32 * 8)(*h), ctypes.create_string_buffer(block, 64)
            compress(message, 1, cv, t, flags | n << 24, cv, message)
            self.assertEqual(list(cv), ode_canon._compress(h, struct.unpack("<16I", block), t, n, flags)[:8])


if __name__ == "__main__":
    unittest.main()
