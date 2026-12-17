"""Two bad deliveries of an otherwise valid archive and a placement control."""
from pathlib import Path
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

import receipt
sys.path.insert(0, str(receipt.CRATE/'kernels'))
import prepare
import ode_audit
import ode_link
from elf_fixture import changed


class Controls(unittest.TestCase):
    def test_bad_archive(self):
        raw = RLIB.read_bytes()
        data, _ = receipt.inspect(raw, ARCH)
        units = ode_link.members(data)
        index, = [i for i,o in enumerate(units) if prepare.BLOCK[ARCH].encode() in o]
        good = units[index]
        elf = ode_audit.parse_elf64(good)
        section, = elf['by_name']['.text']
        # Flip the low bit of the initial constant 0x6a09e667 in a valid
        # instruction. The contract, symbol, ABI and proof stay the same.
        code = section['body']
        if ARCH == 'arm64':
            site, = [i for i in range(0,len(code),4)
                     if int.from_bytes(code[i:i+4],'little') & 0xffffffe0 == 0xd2800000 | (0xe667 << 5)]
            bit = 32
        else:
            site = code.index(bytes.fromhex('67 e6 09 6a 85 ae 67 bb'))
            bit = 1
        altered = bytearray(good)
        altered[section['offset'] + site] ^= bit
        needs = ode_link.orders(receipt.CRATE/'kernels'/'orders'/ARCH)
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            path = d/'incoming.a'
            with patch.dict(os.environ, BLAKE3_ACCORD_ARCHIVE=str(path)):
                path.write_bytes(data)
                self.assertIn(prepare.BLOCK[ARCH], prepare.receive(d, ARCH))
                for bad in (bytes(altered), changed(good,body=b'')):
                    units[index] = bad
                    payload = ode_link.archive(units)
                    path.write_bytes(payload)
                    r = ode_link.audit(payload,needs)
                    self.assertEqual(r['verdict'],'refused')
                    if bad == altered:
                        self.assertEqual({k:t['returncode'] for k,t in r['verifiers'].items()},
                                         {'odeverify':1,'verify2':1})
                    with self.assertRaisesRegex(ValueError, 'kernel receipt'):
                        prepare.receive(d,ARCH)
                    self.assertEqual((d/'kernels.a').read_bytes(), data)
        if sys.platform == 'darwin':
            # Change the Mach-O executable copy only, not the original ELF.
            start = raw.index(code)
            self.assertEqual(raw.count(code),2)
            self.assertLess(start,raw.index(data))
            other = bytearray(raw)
            other[start+site] ^= bit
            self.assertIn(data,other)
            with self.assertRaisesRegex(ValueError, 'Mach-O bytes'):
                receipt.inspect(bytes(other),ARCH)


if __name__ == '__main__':
    ARCH = 'arm64' if os.uname().machine in ('arm64','aarch64') else 'x86_64'
    RLIB = receipt.CRATE/'target/release/libblake3_accord.rlib'
    unittest.main()
