"""Each kernel must carry its own evidence. Check the receipt without running it."""
from pathlib import Path
import os
import re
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


def altered_code(obj, name):
    """Change a constant or a lane selector inside a valid instruction."""
    section, = ode_audit.parse_elf64(obj)['by_name']['.text']
    code = section['body']
    bit = 1
    if ARCH == 'arm64':
        site, = [i for i in range(0, len(code), 4)
                 if int.from_bytes(code[i:i+4], 'little') & 0xffffffe0 == 0xd2800000 | (0xe667 << 5)]
        bit = 32
    elif name in ('transpose', 'stripes'):
        # vshufi32x4, immediate 0x44 -> 0x45.
        site = re.search(b'\x62...\x43.\x44', code, re.S).end() - 1
    else:
        site = code.index(bytes.fromhex('67 e6 09 6a'))
    altered = bytearray(obj)
    altered[section['offset'] + site] ^= bit
    return bytes(altered), code, site, bit


class Controls(unittest.TestCase):
    def test_bad_archive(self):
        raw = RLIB.read_bytes()
        data, result = receipt.inspect(raw, ARCH)
        units = ode_link.members(data)
        bindings = prepare.bindings_for(ARCH)
        self.assertEqual({m['contract_b32'] for m in result['members']}, set(bindings))
        needs = ode_link.orders(receipt.CRATE/'kernels'/'orders'/ARCH)
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            path = d/'incoming.a'
            with patch.dict(os.environ, BLAKE3_ACCORD_ARCHIVE=str(path)):
                # Neither file names nor order convey the role of a function.
                path.write_bytes(ode_link.archive(reversed(units)))
                before = prepare.receive(d, ARCH)
                path.write_bytes(data)
                self.assertEqual(prepare.receive(d, ARCH), before)
                for index, member in enumerate(result['members']):
                    name, _ = bindings[member['contract_b32']]
                    good = units[index]
                    altered, code, site, bit = altered_code(good, name)
                    for why, replacement in [('code', [altered]), ('proof', [changed(good, body=b'')]),
                                             ('duplicate', [good, good]), ('missing', [])]:
                        with self.subTest(kernel=name, changed=why):
                            if why == 'missing' and len(units) == 1:
                                payload = ode_link.MAGIC
                            else:
                                payload = ode_link.archive(units[:index] + replacement + units[index+1:])
                            path.write_bytes(payload)
                            r = ode_link.audit(payload, needs)
                            self.assertEqual(r['verdict'], 'refused')
                            if why == 'code':
                                self.assertEqual({k:t['returncode'] for k,t in r['verifiers'].items()},
                                                 {'odeverify':1, 'verify2':1})
                            with self.assertRaisesRegex(ValueError, 'kernel receipt'):
                                prepare.receive(d, ARCH)
                            self.assertEqual((d/'kernels.a').read_bytes(), data)
                    # Alter the actual placed code, keeping the original proof.
                    if sys.platform == 'darwin':
                        start = raw.index(code)
                        self.assertEqual(raw.count(code), 2)
                        self.assertLess(start, raw.index(data))
                        other = bytearray(raw)
                        other[start+site] ^= bit
                        self.assertIn(data, other)
                        with self.assertRaisesRegex(ValueError, 'Mach-O bytes'):
                            receipt.inspect(bytes(other), ARCH)
                    else:
                        self.assertEqual(raw.count(good), 1)
                        with self.assertRaisesRegex(ValueError, 'kernel evidence'):
                            receipt.inspect(raw.replace(good, altered), ARCH)


if __name__ == '__main__':
    ARCH = 'arm64' if os.uname().machine in ('arm64', 'aarch64') else 'x86_64'
    RLIB = receipt.CRATE/'target/release/libblake3_accord.rlib'
    unittest.main()
