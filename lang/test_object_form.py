#!/usr/bin/env python3
"""A linker acts on more of an object than its code, so `audit` takes only the file `pack` writes for its parts.

Before December 23, 2026 it did not, and both verifiers called three changed objects `shown`. Their contract says 42.
Linked and run on x86-64,
  - one that also held LTO code for the same name returned 99: plain `cc` (GCC 15.2.0) had compiled and used that code;
  - one with a section of compact relocations (SHT_CREL) returned 87: LLD 21.1.8 had changed a constant;
  - one with a mergeable `.text` returned 0: LLD had joined equal pieces of the code.
"""
import struct
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ode_audit as audit

SOURCE = """fn twice(x: vartime u64 in 0..100) -> vartime u64
    ensures result == x + x
{
    return x + x
}

extern "C" fn f(x: vartime u64 in 0..50) -> vartime u64
    ensures result == x + x + 3
    stack(64)
{
    let t: vartime u64 = twice(x)
    return t + 3
}
"""


class ObjectForm(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls.tmp.name)
        source = cls.dir/"f.ode"
        source.write_text(SOURCE)
        # With a verifier that accepts everything, whatever is refused is refused by the reader of the object.
        cls.yes = cls.dir/"yes"
        cls.yes.write_text("#!/bin/sh\necho shown\n")
        cls.yes.chmod(0o755)
        cls.packed = {}
        for arch in ("x86_64", "arm64"):
            obj = cls.dir/f"{arch}.o"
            audit.pack_verified(str(source), str(obj), fn_name="f", target=arch, verifier="both")
            cls.packed[arch] = obj.read_bytes()

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def audit(self, data):
        obj = self.dir/"trial.o"
        obj.write_bytes(data)
        return audit.audit_binary(str(obj), verify_bin=str(self.yes))

    def refused(self, data, *words):
        r = self.audit(data)
        self.assertEqual(r["verdict"], "refused")
        self.assertNotIn("verifiers", r)
        for w in words:
            self.assertIn(w, r["errors"][0])

    def changed(self, data, change):
        elf = audit.parse_elf64(data)
        change(elf)
        return audit._rebuild_elf64(elf["machine"], elf["shstrndx"], elf["sections"])

    def test_no_byte_outside_the_parts_is_free(self):
        """Every byte but those of the code, the contract and the proof, which are not the reader's to judge."""
        for arch, data in self.packed.items():
            self.assertEqual(self.audit(data)["verdict"], "shown")
            parts = [audit.parse_elf64(data)["by_name"][n][0] for n in (".text", ".accord", ".accord.proof")]
            inside = {i for s in parts for i in range(s["offset"], s["offset"] + s["size"])}
            length = struct.unpack_from("<Q", data, 40)[0] + 64 * parts[2]["idx"] + 32      # the proof's length is the proof's
            inside |= set(range(length, length + 8))
            for i in set(range(len(data))) - inside:
                for bit in (1, 128):
                    with self.subTest(arch=arch, byte=i, bit=bit):
                        self.refused(data[:i] + bytes([data[i] ^ bit]) + data[i+1:])
            self.refused(data + b"\0", "differ from byte")

    def test_flags_and_types_a_linker_acts_on(self):
        for arch, data in self.packed.items():
            for name, field, value in ((".text", "flags", 0x16), (".text", "flags", 0x7), (".text", "flags", 0x206),
                                       (".text", "type", 8), (".rela.text", "type", 9), (".note.GNU-stack", "flags", 4)):
                with self.subTest(arch=arch, section=name, field=field, value=value):
                    def change(elf):
                        s, = elf["by_name"][name]
                        s[field] = value
                        if value == 0x16:
                            s["entsize"] = 2
                    self.refused(self.changed(data, change), f"`{name}`")

    def test_sections_a_linker_acts_on(self):
        for arch, data in self.packed.items():
            for name, kind, flags in ((".crel.text", 0x40000014, 0x40), (".gnu.lto_.decls", 1, 0), (".llvm.lto", 0x6FFF4C0C, 0),
                                      (".deplibs", 0x6FFF4C04, 0x30), (".init_array", 14, 3), (".text.hot", 1, 6), (".data", 1, 3)):
                with self.subTest(arch=arch, section=name):
                    self.refused(audit.append_elf_section(data, name, bytes(8), kind, flags), f"is `{name}`, type {kind:#x}, flags {flags:#x}, where `pack` writes absent")

    def test_symbols_a_linker_acts_on(self):
        for arch, data in self.packed.items():
            at = audit.parse_elf64(data)["by_name"][".symtab"][0]["offset"] + 2 * 24 + 4      # the exported function's kind
            self.assertEqual(data[at:at+2], bytes([0x12, 0]))
            for what, two in (("weak", (0x22, 0)), ("chosen when loaded (IFUNC)", (0x1A, 0)), ("hidden", (0x12, 2))):
                with self.subTest(arch=arch, symbol=what):
                    self.refused(data[:at] + bytes(two) + data[at+2:])


if __name__ == "__main__":
    unittest.main()
