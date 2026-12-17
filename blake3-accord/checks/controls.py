"""Each kernel must carry its own evidence. Check the receipt without running it."""
from argparse import ArgumentParser
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import pairs
import receipt
sys.path.insert(0, str(receipt.CRATE/'kernels'))
import prepare
import ode_audit
import ode_link
from elf_fixture import changed


def altered_code(obj, name):
    """Change a constant or a lane selector inside a valid instruction."""
    elf = ode_audit.parse_elf64(obj)
    section, = elf['by_name']['.text']
    entry, = [s for s in elf['symbols'] if s['bind'] == ode_audit.STB_GLOBAL]
    code = section['body']
    bit = 1
    if ARCH == 'arm64':
        sites = [i for i in range(0, len(code), 4)
                 if int.from_bytes(code[i:i+4], 'little') & 0xffffffe0 == 0xd2800000 | (0xe667 << 5)]
        if name in ('digest', 'domain', 'derive'):
            # Initialization constants occur in both a helper and the entry.
            site = sites[0]
            if not site < entry['value'] <= sites[-1]:
                raise AssertionError('expected the digest to initialize both paths')
        else:
            site, = sites
        bit = 32
    elif name in ('nodes32x2', 'nodes64x2'):
        # In the caller keep bytes 16..31 instead of 0..15 for one result.
        site = re.search(b'\x62...\x43.\x88', code[entry['value']:], re.S).end() + entry['value'] - 1
    elif name in ('nodes16x2', 'packed32x2', 'packed64x2'):
        # Give lanes 16..31 the high counter words of lanes 0..15.
        # The new load is still a valid instruction within the array.
        load = bytes.fromhex('62 61 7e 48 6f 69 03')
        if code.count(load) != 1:
            raise AssertionError('expected the second high counter load')
        site = code.index(load) + len(load) - 1
    elif name in ('transpose', 'stripes'):
        # vshufi32x4, immediate 0x44 -> 0x45.
        site = re.search(b'\x62...\x43.\x44', code, re.S).end() - 1
    else:
        site = code.index(bytes.fromhex('67 e6 09 6a'))
    if name.removesuffix('16') in ('digest', 'domain', 'derive') and site >= entry['value']:
        raise AssertionError('the digest control must change a local function')
    altered = bytearray(obj)
    altered[section['offset'] + site] ^= bit
    return bytes(altered), site, bit


class Controls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Every control starts from the same delivery, even if Cargo
        # publishes another build at this path while the tests run.
        cls.snapshot = RLIB.read_bytes()
        cls.archive, cls.receipt = receipt.inspect(cls.snapshot, ARCH)

    def test_comparison_inputs_follow_contents_not_dates(self):
        meta = pairs.inputs()
        paths = ['src/lib.rs', 'kernels/block.ode', 'checks/pairs.py',
                 f'kernels/orders/{ARCH}/{prepare.BLOCK[ARCH]}.ocl']
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for name in [*meta['sources'], 'Cargo.lock']:
                (root/name).parent.mkdir(parents=True, exist_ok=True)
                (root/name).write_bytes((receipt.CRATE/name).read_bytes())
            with patch.object(pairs, 'CRATE', root):
                pairs.check_inputs(meta)
                for name in paths:
                    with self.subTest(name=name):
                        path = root/name
                        original = path.read_bytes()
                        path.write_bytes(b'\n'+original)
                        os.utime(path, (1, 1))
                        with self.assertRaisesRegex(ValueError, 'different comparison sources'):
                            pairs.check_inputs(meta)
                        path.write_bytes(original)
                pairs.check_inputs(meta)

    def test_linked_sections_include_the_local_functions(self):
        if ARCH != 'x86_64' or sys.platform != 'linux':
            self.skipTest('Linux x86-64 comparison link')
        data, result = self.archive, self.receipt
        entry = 'ode_' + prepare.DIGEST[ARCH]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            objects = []
            for i, raw in enumerate(ode_link.members(data)):
                path = root / f'{i}.o'
                # A link with separate images is valid too. Preserve the
                # original delivery inside this layout fixture.
                if i == 0:
                    raw = ode_audit.append_elf_section(raw, '.ode.objects', data)
                path.write_bytes(raw)
                objects.append(path)
            image = root/'link'
            # Only inspect this layout fixture. It has no startup code.
            subprocess.run(['ld', '-e', entry, '-o', image, *objects], check=True)
            binary = image.read_bytes()
            addresses = receipt.linked_x86(binary, result)
            self.assertEqual(len(addresses), len(objects))
            embedded, _, replayed = receipt.linked_delivery(binary)
            self.assertEqual(embedded, data)
            self.assertEqual(replayed, addresses)
            wrong = bytearray(binary)
            wrong[binary.index(data)+len(data)-1] ^= 1
            with self.assertRaisesRegex(ValueError, 'linked evidence differs'):
                receipt.linked_x86(bytes(wrong), result)
            digest, = [m for m in result['members'] if m['contract_b32'] == prepare.DIGEST[ARCH]]
            self.assertGreater(digest['image']['offset'], 0)
            # Keep the entry intact. A comparison of just its bytes would
            # not notice a different initialization constant in a helper.
            original = ode_link.members(data)[result['members'].index(digest)]
            code, offset = ode_link.local_text(original, entry)
            _, site, bit = altered_code(original, 'digest')
            self.assertLess(site, offset)
            self.assertEqual(binary.count(code), 1)
            different = bytearray(binary)
            different[binary.index(code) + site] ^= bit
            with self.assertRaisesRegex(ValueError, 'linked text differs'):
                receipt.linked_x86(bytes(different), result)

    def test_select_by_contract_in_either_member_order(self):
        cid = prepare.DERIVE[ARCH]
        wanted = receipt.selected(self.archive, self.receipt, cid)
        reverse = ode_link.archive(reversed(ode_link.members(self.archive)))
        other = receipt.delivery(reverse, ARCH)
        self.assertEqual(receipt.selected(reverse, other, cid), wanted)
        self.assertNotEqual(receipt.selected(reverse, other, prepare.DOMAIN[ARCH]), wanted)
        with self.assertRaisesRegex(ValueError, 'no member'):
            receipt.selected(reverse, other, cid[:-1])

    def test_sharing_requires_an_exact_prefix(self):
        bindings = prepare.bindings_for(ARCH)
        images = {}
        for row, unit in zip(self.receipt['members'], ode_link.members(self.archive), strict=True):
            cid = row['contract_b32']
            images[bindings[cid][0]] = ode_link.local_text(unit, 'ode_'+cid)
        for inner, outer in [('domain', 'derive'), ('domain16', 'derive16'),
                             ('packed32x2', 'nodes32x2'), ('packed64x2', 'nodes64x2')]:
            if inner not in images:
                continue
            prefix, start = images[inner]
            self.assertTrue(images[outer][0].startswith(prefix))
            self.assertEqual(prepare.layouts(images)[outer], [outer, inner])
            other = images.copy()
            other[inner] = (prefix[:-1]+bytes([prefix[-1] ^ 1]), start)
            self.assertEqual(prepare.layouts(other)[outer], [outer])
            self.assertEqual(prepare.layouts(other)[inner], [inner])

    def test_bad_archive(self):
        raw = self.snapshot
        data, result = self.archive, self.receipt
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
                    altered, site, bit = altered_code(good, name)
                    cases = [('code', [altered]), ('proof', [changed(good, body=b'')]),
                             ('duplicate', [good, good]), ('missing', [])]
                    if name in ('derive', 'derive16'):
                        # Both changes use valid instructions. In one the
                        # second key straddles the IV and the context key;
                        # in the other the material gets the context flag.
                        elf = ode_audit.parse_elf64(good)
                        text, = elf['by_name']['.text']
                        export, = [s for s in elf['symbols'] if s['bind'] == ode_audit.STB_GLOBAL]
                        first = text['offset'] + export['value']
                        body = good[first:first+export['size']]
                        edits = [('key', 'e1030191', 'e1c30091'), ('flag', '040880d2', '040480d2')] if ARCH == 'arm64' else [
                            ('key', '488d742420', '488d742410'), ('flag', '49c7c040000000', '49c7c020000000')]
                        for label, old, new in edits:
                            old, new = bytes.fromhex(old), bytes.fromhex(new)
                            self.assertEqual(body.count(old), 1)
                            start = first + body.index(old)
                            cases.append((label, [good[:start]+new+good[start+len(old):]]))
                    if name == 'chunks32':
                        # Keep END but omit ROOT. Each row now ends with a
                        # chaining value rather than a whole-message hash.
                        text, = ode_audit.parse_elf64(good)['by_name']['.text']
                        last = bytes.fromhex('49 83 c1 0a')
                        self.assertEqual(text['body'].count(last), 1)
                        pos = text['offset'] + text['body'].index(last) + 3
                        cases.append(('root', [good[:pos] + b'\x02' + good[pos+1:]]))
                    if name in ('digest16', 'domain16', 'derive16', 'chunks32'):
                        # Remove the odd chunks' 1024-byte offset. Every
                        # read still fits, but the code now reads the even
                        # chunks twice. A long zero displacement fails to
                        # decode. Use mov r8,rsi; add r8,0 in the same seven
                        # bytes to reach the two word proofs as well.
                        text, = ode_audit.parse_elf64(good)['by_name']['.text']
                        lea = bytes.fromhex('4c 8d 86 00 04 00 00')
                        self.assertEqual(text['body'].count(lea), 1)
                        start = text['offset'] + text['body'].index(lea)
                        for label, code in [('long zero', '4c 8d 86 00 00 00 00'),
                                            ('odd chunks', '49 89 f0 49 83 c0 00')]:
                            cases.append((label, [good[:start] + bytes.fromhex(code) + good[start+len(lea):]]))
                    if member['coverage']['local_helpers']:
                        # A header alone can suffice for a straight-line leaf.
                        # It cannot replace the evidence for the tree.
                        header = f"for ode_{member['contract_b32']}\n".encode()
                        cases.append(('entry alone', [changed(good, body=header)]))
                    for why, replacement in cases:
                        with self.subTest(kernel=name, changed=why):
                            if why == 'missing' and len(units) == 1:
                                payload = ode_link.MAGIC
                            else:
                                # Put the case under test first. A late
                                # failure need not replay every other proof.
                                payload = ode_link.archive(replacement + units[:index] + units[index+1:])
                            path.write_bytes(payload)
                            r = ode_link.audit(payload, needs)
                            self.assertEqual(r['verdict'], 'refused')
                            if why == 'long zero':
                                self.assertIn('instruction decode failed', r['errors'][0])
                            if why in ('code', 'odd chunks', 'key', 'flag', 'root'):
                                self.assertEqual({k:t['returncode'] for k,t in r['verifiers'].items()},
                                                 {'odeverify':1, 'verify2':1})
                            if why in ('key', 'flag'):
                                for v in r['verifiers'].values():
                                    self.assertIn('word', v['output'])
                            if why in ('odd chunks', 'root') or (name.endswith('x2') and why == 'code'):
                                # A wrong counter changes the compression terms.
                                # A wrong prefix stores a different known word.
                                text = ('a word of the run is not known to hold what the specification says'
                                        if name in ('nodes32x2', 'nodes64x2')
                                        else "the specification's words are not followed")
                                for v in r['verifiers'].values():
                                    self.assertIn(text, v['output'])
                            with self.assertRaisesRegex(ValueError, 'kernel receipt'):
                                prepare.receive(d, ARCH)
                            self.assertEqual((d/'kernels.a').read_bytes(), data)
                    # Locate the placed bytes outside the embedded archive.
                    # A shared prefix appears once there, even with two orders.
                    symbol = 'ode_' + member['contract_b32']
                    code, entry = ode_link.local_text(good, symbol)
                    packet = raw.index(data)
                    start, = [m.start() for m in re.finditer(re.escape(code), raw)
                              if m.end() <= packet or m.start() >= packet+len(data)]
                    trials = [('constant', site, bit)]
                    if entry:
                        _, call = next(ode_audit._call_relocations(good))
                        trials.extend([('call', call, 1), ('entry', entry, 1)])
                    for what, pos, mask in trials:
                        with self.subTest(kernel=name, placed=what):
                            other = bytearray(raw)
                            other[start+pos] ^= mask
                            self.assertIn(data, other)
                            with self.assertRaisesRegex(ValueError, 'placed bytes'):
                                receipt.inspect(bytes(other), ARCH)
                    self.assertEqual(raw.count(good), 1)
                    with self.assertRaisesRegex(ValueError, 'kernel evidence'):
                        receipt.inspect(raw.replace(good, altered), ARCH)


if __name__ == '__main__':
    ARCH = 'arm64' if os.uname().machine in ('arm64', 'aarch64') else 'x86_64'
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('rlib', type=Path)
    args, tests = parser.parse_known_args()
    RLIB = args.rlib
    unittest.main(argv=[sys.argv[0], *tests])
