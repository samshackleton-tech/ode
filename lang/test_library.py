"""A recipient gets exactly one library, not a compiler or a proof file."""
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import ode_audit as audit
import ode_lib
import ode_link
import ode_proof_view
import prove
from elf_fixture import changed


def read(path):
    with path.open('rb') as f:
        return f.read()


class Library(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def pack(self, arch):
        obj = self.dir/(arch+'.o')
        res = audit.pack_verified(str(ROOT/'paper/examples/quad.ode'), str(obj),
                                  target=arch, c_abi=True, verifier='both')
        self.assertEqual(res['verdict'], 'shown', res)
        self.assertFalse(obj.with_suffix('.proof').exists())
        return obj, res['contract_b32']

    def test_one_library(self):
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                data = read(obj)
                elf = audit.parse_elf64(data)
                cert, = elf['by_name']['.accord.proof']
                self.assertEqual((cert['type'], cert['flags']), (1, 0))
                self.assertIn(b'=== accord-helpers ===\n', cert['body'])
                order, helper, raw = audit.split_proof_bundle(cert['body'])
                self.assertEqual(order, ['h0', 'accord_'+cid])
                self.assertIn('contract h0(', helper)
                self.assertEqual(raw.count(b'for '), 2)
                with patch.object(prove, 'prove', side_effect=AssertionError('proof search')):
                    lib = ode_lib.load_compiled_lib(cid, [self.dir], arch, 'test_', verifier='both')
                    self.assertEqual(lib['sym_order'], ['test_h0', 'test_entry'])
                    unit = lib['prefixed_elf']
                    blocks = ode_lib.proof_blocks(audit.embedded_proof(audit.parse_elf64(unit)))
                    self.assertEqual(list(blocks), lib['sym_order'])
                    self.assertIn(' -> u64', lib['entry_contract'])
                    self.assertTrue(any(s.startswith('spec fn test_') for s in lib['spec_defs']))
                    self.assertIn('calling {', lib['helper_contracts'][0][1])
                    spec = '\n'.join([*lib['spec_defs'], lib['helper_contracts'][0][1], lib['entry_contract']])
                    repacked = audit.pack_bundle([unit], lib['sym_order'], lib['entry_sym'], spec,
                                                 self.dir/'again.o', verifier='both')
                    self.assertEqual(repacked['verdict'], 'shown', repacked)
                    self.assertEqual(repacked['contract_b32'], cid)
                    self.assertEqual(read(self.dir/'again.o'), data)
                    self.assertEqual(ode_proof_view.inspect(obj, expect=cid)['verdict'], 'shown')
                    for v in ('odeverify', 'verify2', 'both'):
                        r = audit.audit_binary(str(obj), expect_contract=cid, verifier=v)
                        self.assertEqual(r['verdict'], 'shown', r)
                        self.assertEqual(r['proof_bytes'], cert['size'])
                        self.assertEqual(r['binary_b32'], audit.ode_canon.blake3_b32(data))

    def test_match_the_whole_order_before_replaying_any_member(self):
        one, cid = self.pack('x86_64')
        raw = read(one)
        other = self.dir/'echo.o'
        source = self.dir/'echo.ode'
        source.write_text('extern "C" fn echo(x:u64) -> u64 ensures result == x stack(0) { return x }')
        order = audit.pack_verified(str(source), str(other), target='x86_64', c_abi=True, verifier='both')
        two = read(other)
        needs = {'accord_'+cid: audit.parse_elf64(raw)['by_name']['.accord'][0]['body'],
                 order['symbol']: order['canonical_ocl'].encode()}
        for items, message in (([raw], 'missing'), ([raw, two, raw], 'duplicate')):
            with self.subTest(message=message), patch.object(audit, 'audit_binary', wraps=audit.audit_binary) as replay:
                r = ode_link.audit(ode_link.archive(items), needs)
                self.assertEqual(r['verdict'], 'refused')
                self.assertIn(message, r['errors'][0])
                self.assertEqual(replay.call_count, 0)
        for last, verdict in ((two, 'shown'), (changed(two, body=b''), 'refused')):
            with self.subTest(verdict=verdict), patch.object(audit, 'audit_binary', wraps=audit.audit_binary) as replay:
                r = ode_link.audit(ode_link.archive([raw, last]), needs)
                self.assertEqual(r['verdict'], verdict)
                self.assertEqual(replay.call_count, 2)

    def test_failed_pack_never_publishes_a_candidate(self):
        source = str(ROOT/'paper/examples/quad.ode')
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                previous, _ = self.pack(arch)
                original = read(previous)
                fresh = self.dir/'new.o'
                donor = self.dir/'donor.o'
                with donor.open('wb') as f:
                    f.write(changed(original, body=b''))
                with patch.object(prove, 'prove', side_effect=AssertionError('proof search')):
                    for dest in (fresh, previous):
                        r = audit.pack_verified(source, dest, proof_from=donor,
                                                c_abi=True, target=arch, verifier='both')
                        self.assertEqual(r['verdict'], 'refused')
                        self.assertIn('no helper proof block', str(r['errors']))
                self.assertFalse(fresh.exists())
                self.assertEqual(read(previous), original)
                self.assertFalse(list(self.dir.glob('.ode-pack-*')))

    def test_glossary_must_not_overwrite_the_current_library(self):
        src = str(ROOT/'paper/examples/quad.ode')
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                obj, _ = self.pack(arch)
                library = read(obj)
                alias = obj.with_suffix('.json')
                os.link(obj, alias)
                with self.assertRaisesRegex(ValueError, 'distinct output paths'):
                    audit.pack_verified(src, obj, glossary_out=alias, proof_from=obj,
                                        target=arch, c_abi=True, verifier='both')
                self.assertEqual(read(obj), library)
                self.assertEqual(read(alias), library)

    def test_worker_reads_the_same_section_as_the_cli(self):
        tool = [sys.executable, HERE/'ode_tool.py']
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                proof = audit.read_proof(obj)
                other = obj.with_suffix('.proof')
                with other.open('wb') as f:
                    f.write(proof)
                library = obj.with_suffix('')
                obj.rename(library)
                with obj.open('wb') as f:
                    f.write(changed(read(library), sh_name=0))
                view = subprocess.run([*tool, 'advise', library, '--json', '--asm', '--expect-contract', cid],
                                      capture_output=True, text=True, check=True)
                request = dict(cmd='advise', source=str(library), expect_contract=cid, asm=True)
                requests = [request, dict(request, source=str(obj)), dict(request, proof=str(other)),
                            dict(request, expect_contract='a'*52), dict(request, trace=True),
                            dict(cmd='check', source=str(ROOT/'paper/examples/quad.ode'), out=str(self.dir))]
                data = ''.join(json.dumps(r)+'\n' for r in requests)
                worker = subprocess.run([*tool, 'serve'], input=data, capture_output=True, text=True, check=True)
                ok, missing, detached, mismatch, trace, bare = map(json.loads, worker.stdout.splitlines())
                self.assertTrue(ok['ok'], ok)
                self.assertEqual(ok['result'], json.loads(view.stdout))
                self.assertEqual(ok['result']['proof_b32'], audit.ode_canon.blake3_b32(proof))
                for reply in (missing, detached, mismatch, trace, bare):
                    self.assertFalse(reply['ok'], reply)
                self.assertIn('.accord.proof', str(missing['result']['errors']))
                self.assertIn('.accord.proof', detached['error'])
                self.assertIn('contract hash mismatch', str(mismatch['result']['errors']))
                self.assertIn('simulation', trace['error'])
                self.assertIn('use pack', bare['error'])

    def test_no_second_source(self):
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                data = read(obj)
                proof = audit.read_proof(obj)
                other = obj.with_suffix('.proof')
                with other.open('wb') as f:
                    f.write(proof)
                with self.assertRaisesRegex(ValueError, 'not an ELF'):
                    audit.pack_verified(str(ROOT/'paper/examples/quad.ode'), obj, proof_from=other,
                                        c_abi=True, target=arch, verifier='both')
                self.assertEqual(read(obj), data)
                # A second proof with even the same bytes is not a choice for the reader.
                duplicate = audit.append_elf_section(data, '.accord.other', proof)
                duplicate = duplicate.replace(b'.accord.other\0', b'.accord.proof\0')
                extra = audit.parse_elf64(data)
                idx = extra['by_name']['.accord.proof'][0]['idx']
                extra['by_name']['.rela.text'][0]['info'] = idx
                moved = audit._rebuild_elf64(extra['machine'], extra['shstrndx'], extra['sections'])
                for bad in (duplicate, moved, changed(data, sh_name=0), changed(data, flags=1)):
                    with obj.open('wb') as f:
                        f.write(bad)
                    r = audit.audit_binary(str(obj), expect_contract=cid, verifier='both')
                    self.assertEqual(r['verdict'], 'refused')
                    self.assertIn('.accord.proof', str(r['errors']))
                    self.assertNotIn('verifiers', r)
                    self.assertNotEqual(ode_proof_view.inspect(obj, expect=cid)['verdict'], 'shown')
                    with self.assertRaisesRegex(ValueError, 'refused by audit'):
                        ode_lib.load_compiled_lib(cid, [self.dir], arch, 'test_', verifier='both')

    def test_check_does_not_offer_a_bare_object(self):
        src = ROOT/'paper/examples/quad.ode'
        for cmd in ([HERE/'ode_tool.py', 'check', src, '--out', self.dir],
                    [HERE/'odec.py', src, 'quad', self.dir/'quad.o'],
                    [HERE/'odec.py', src, '--all', self.dir]):
            r = subprocess.run([sys.executable, *cmd], capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0, r)
            self.assertNotIn('Traceback', r.stderr)
            self.assertEqual(list(self.dir.iterdir()), [])

    def test_producer_has_no_detached_output_command(self):
        r = subprocess.run([sys.executable, ROOT/'proof-core/prove.py', 'spec', 'job.statement',
                            'other.proof', 'x.o:f'], cwd=self.dir, capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0, r)
        self.assertIn('ode_tool.py pack', r.stderr)
        self.assertEqual(list(self.dir.iterdir()), [])

    def test_local_placement_uses_the_chosen_export(self):
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                raw = read(obj)
                elf = audit.parse_elf64(raw)
                entry, = [s for s in elf['symbols'] if s['name'] == 'accord_'+cid]
                self.assertGreater(entry['value'], 0)
                with patch.object(prove, 'prove', side_effect=AssertionError('proof search')):
                    code, start = ode_link.local_text(raw, 'accord_'+cid)
                self.assertEqual(start, entry['value'])
                self.assertEqual(len(code), elf['by_name']['.text'][0]['size'])
                self.assertNotEqual(code, elf['by_name']['.text'][0]['body'])
                with self.assertRaisesRegex(ValueError, 'entry'):
                    ode_link.local_text(raw, 'h0')
                # No site may be applied twice. An addend must take the
                # branch to the entry itself, never into its body.
                calls, = elf['by_name']['.rela.text']
                records = calls['body']
                off, info, add = struct.unpack_from('<QQq', records)
                for invalid in (records[:24] + records,
                                struct.pack('<QQq', off, info, add + 4) + records[24:]):
                    calls['body'] = invalid
                    trial = audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections'])
                    with self.assertRaisesRegex(ValueError, 'distinct call site|function entry'):
                        ode_link.local_text(trial, 'accord_'+cid)

    def check_link(self, arch, linker, objcopy):
        obj, cid = self.pack(arch)
        exe = self.dir/'image'
        # Compare both the linker output and the embedded evidence. The
        # whole text includes helper bodies before the exported entry.
        subprocess.run([linker, '--gc-sections', '-e', 'accord_'+cid, '-o', exe, obj], check=True)
        code, _ = ode_link.local_text(read(obj), 'accord_'+cid)
        for section in ('.text', '.accord', '.accord.proof'):
            copy = self.dir/section
            subprocess.run([objcopy, '--dump-section', f'{section}={copy}', exe, self.dir/'copy'], check=True)
            expected = code if section == '.text' else audit.parse_elf64(read(obj))['by_name'][section][0]['body']
            self.assertEqual(read(copy), expected)
        # A final image is not a relocatable object. Do not extend the verdict to it.
        result = audit.audit_binary(str(exe), verifier='both')
        self.assertIn('ET_REL', str(result['errors']))
        self.assertEqual(result['verdict'], 'refused')

    @unittest.skipUnless(sys.platform == 'linux' and shutil.which('ld') and shutil.which('objcopy'),
                         'needs the Linux ELF linker and objcopy')
    def test_x86_link_retains_proof(self):
        self.check_link('x86_64', 'ld', 'objcopy')

    @unittest.skipUnless(shutil.which('ld.lld') and shutil.which('llvm-objcopy'),
                         'needs the LLVM ELF linker and objcopy')
    def test_arm_link_retains_proof(self):
        self.check_link('arm64', 'ld.lld', 'llvm-objcopy')


if __name__ == '__main__':
    unittest.main()
