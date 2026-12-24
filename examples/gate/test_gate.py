"""The three functions that say of an object file whether it is fit to be linked and has the contract that somebody chose.

    python3 examples/gate/test_gate.py

Build both verifiers and `Receipt` first. `elf_gate` finds the contract and looks at the file, `b3_slice_256` hashes the contract, `gate_verdict` compares the
hash with an ID. Both verifiers accept them on both processors, and Lean says what their contracts mean (`Gate.lean`). On x86-64 Linux they are
called through C: the hash on 15 lengths up to 1 MiB, and all three together on six real objects and on files with one fault each.
"""
import ctypes
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "lang"), str(HERE.parent), str(HERE)]
import faulty
import ode_audit
import ode_canon
import receipt
from delivered import contract_of

ORDERS = {"elf_gate": "qmbgpheqe6sshwibfxj4farrot4jqomljy5mcx576cexdedlngkq", "b3_slice": "iq3on2f6m57sndi7xpxcqxodgthy2embtmy73zbvsn4mesjbsina",
          "b32_verdict": "2cn2ahxt2umugty2jffz6p7bcpa6e3gl2urssf5zy6fqz7qylmca"}
DEFINITIONS = {"elf_gate": 39, "b3_slice": 40, "b32_verdict": 7}


class Gate:
    """The three functions, called through C as a program of Carol's would call them."""

    def __init__(self, objects, folder):
        library = Path(folder) / "gate.so"
        subprocess.run(["ld", "-shared", "-z", "noexecstack", "-o", library, *objects], check=True)
        library = ctypes.CDLL(str(library))
        self.elf, self.hash, self.compare = (getattr(library, ode_canon.accord_symbol(cid)) for cid in ORDERS.values())
        for f in (self.elf, self.hash, self.compare): f.restype = None
        self.elf.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64, ctypes.c_char_p]
        self.hash.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
        self.compare.argtypes = [ctypes.c_char_p] * 4

    def hashed(self, data, at, size):
        out = ctypes.create_string_buffer(32)
        self.hash(out, data, len(data), at, size)
        return out.raw

    def says(self, data, asked, spoil=lambda digest: digest):
        """What the last of the three writes, and the place of the contract."""
        head, out, asked = ctypes.create_string_buffer(24), ctypes.create_string_buffer(2), asked.encode()
        self.elf(head, data, len(data), asked)
        at, size = struct.unpack_from("<QQ", head.raw, 8)
        self.compare(out, head.raw, spoil(self.hashed(data, at, size)), asked)
        return out.raw, data[at:at + size]


class GateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="gate_")))
        cls.objects = {}
        for name, cid in ORDERS.items():
            for arch in ("x86_64", "arm64"):
                cls.objects[name, arch] = out = cls.tmp / f"{name}_{arch}.o"
                res = ode_audit.pack_verified(str(HERE / f"{name}.ode"), str(out), target=arch, verifier="both")
                assert (res["verdict"], res["contract_b32"]) == ("shown", cid), res

    def test_what_the_contracts_mean(self):
        for name, cid in ORDERS.items():
            files = [self.objects[name, arch] for arch in ("x86_64", "arm64")]
            for f, report in zip(files, receipt.receive(HERE / "Gate.lean", cid, *files)):
                self.assertEqual(report["means"], [f"Gate.{name}"])
                self.assertEqual(contract_of(f.read_bytes()), (HERE / "orders" / f"{cid}.acc").read_bytes())
            self.assertEqual(receipt.controls(HERE / "Gate.lean", files[0].read_bytes()), DEFINITIONS[name] + (3 if name == "b32_verdict" else 4))

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"), "runs on x86-64 Linux")
    def test_calls(self):
        gate = Gate([self.objects[name, "x86_64"] for name in ORDERS], self.tmp)
        for size in (0, 1, 3, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 3073, 14908, 65536, 1048576):
            data = b"abc" if size == 3 else bytes((k * 131 + 17) & 255 for k in range(size))
            self.assertEqual(gate.hashed(b"\xAA" * 37 + data + b"\x55" * 19, 37, size), ode_canon.blake3_256(data), size)
        for data, at, size in ((b"abcdef", 7, 0), (b"abcdef", 3, 4), (bytes(1048600), 0, 1048577)):         # not in the buffer, or over 1 MiB
            self.assertEqual(gate.hashed(data, at, size), bytes(32), (at, size))
        for (name, arch), path in self.objects.items():
            data, cid = path.read_bytes(), ORDERS[name]
            self.assertEqual(gate.says(data, cid), (b"1\n", contract_of(data)), (name, arch))
            self.assertEqual(gate.says(data, cid, lambda digest: bytes([digest[0] ^ 1]) + digest[1:])[0], b"0\n", (name, arch))
        for arch in ("x86_64", "arm64"):
            for what, data, asked in faulty.objects(self.objects["elf_gate", arch].read_bytes(), ORDERS["elf_gate"]):
                with self.subTest(what, arch=arch): self.assertEqual(gate.says(data, asked)[0], b"0\n")


if __name__ == "__main__":
    unittest.main()
