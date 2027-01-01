"""A recipient gets one file, or an archive of such files: no compiler, and no proof beside it. (What is in the file: `test_delivered.py`.)"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import delivered
import ode_audit as audit
import ode_canon
import ode_link
import prove
from elf_fixture import changed

QUAD = str(ROOT/'paper/examples/quad.ode')
ARCHES = ('x86_64', 'arm64')


class Library(unittest.TestCase):
    def setUp(self):
        self.dir = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def pack(self, arch):
        obj = self.dir/(arch+'.o')
        res = audit.pack_verified(QUAD, obj, target=arch, verifier='both')
        self.assertEqual(res['verdict'], 'shown', res)
        return obj, res['contract_b32']

    def test_one_file(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                for v in ('lean', 'rust', 'both'):
                    r = audit.audit_binary(str(obj), contract=cid, verifier=v)
                    self.assertEqual((r['verdict'], r['binary_b32'], len(r['verifiers'])), ('shown', ode_canon.blake3_b32(obj.read_bytes()), 1 + (v == 'both')), r)
        self.assertEqual({p.name for p in self.dir.iterdir()}, {'x86_64.o', 'arm64.o'})

    def test_an_archive_has_exactly_the_contracts_that_were_chosen(self):
        """That is settled before a verifier is asked about any member."""
        one, cid = self.pack('x86_64')
        source, other = self.dir/'echo.ode', self.dir/'echo.o'
        source.write_text('extern "C" fn echo(x:u64) -> u64 ensures result == x stack(0) { return x }')
        echo = audit.pack_verified(str(source), other, target='x86_64', verifier='both')['contract_b32']
        one, two, arm = one.read_bytes(), other.read_bytes(), self.pack('arm64')[0].read_bytes()
        for members, chosen, asked, message in (
                ([one, two], [cid, echo], 2, None), ([two, one], [cid, echo], 2, None), ([one], [cid], 1, None),
                ([one], [cid, echo], 0, 'missing library contracts: ' + echo), ([one, two, one], [cid, echo], 0, 'duplicate contract: ' + cid),
                ([one, two], [cid], 0, 'differs from the chosen contracts: ' + echo), ([one], ['a' * 52], 0, 'differs from the chosen contracts: ' + cid),
                ([one, changed(two, body=b'')], [cid, echo], 2, echo + ': accord-verify-lean: refused')):
            with self.subTest(message=message, members=len(members)), patch.object(audit, 'ask', wraps=audit.ask) as ask:
                r = ode_link.audit(ode_link.archive(members), chosen)
                self.assertEqual((r['verdict'], ask.call_count), ('refused' if message else 'shown', asked), r)
                if message: self.assertIn(message, r['errors'][0])
        # Two machines in one archive: a linker could take only some of it.
        r = ode_link.audit(ode_link.archive([two, arm]), [echo, ode_canon.blake3_b32(delivered.contract_of(arm))])
        self.assertEqual((r['verdict'], r['errors']), ('refused', ['members for different machines in the same archive']))

    def test_failed_pack_writes_nothing(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                previous, _ = self.pack(arch)
                original, fresh, donor = previous.read_bytes(), self.dir/'new.o', self.dir/'donor.o'
                donor.write_bytes(changed(original, body=b''))
                with patch.object(prove, 'prove', side_effect=AssertionError('proof search')):
                    for dest in (fresh, previous):
                        r = audit.pack_verified(QUAD, dest, proof_from=donor, target=arch, verifier='both')
                        self.assertEqual(r['verdict'], 'refused')
                        self.assertIn('the proof is of other functions than the file has', str(r['errors']))
                    # With a proof that fits, no other is searched for.
                    donor.write_bytes(original)
                    self.assertEqual(audit.pack_verified(QUAD, self.dir/'again.o', proof_from=donor, target=arch, verifier='both')['verdict'], 'shown')
                self.assertEqual((self.dir/'again.o').read_bytes(), original)
                # The proof of a file is in that file, and in no other form.
                donor.write_bytes(delivered.proof_of(previous))
                with self.assertRaisesRegex(ValueError, 'not an ELF'):
                    audit.pack_verified(QUAD, fresh, proof_from=donor, target=arch, verifier='both')
                self.assertFalse(fresh.exists())
                self.assertEqual(previous.read_bytes(), original)
                self.assertFalse(list(self.dir.glob('.ode-*')))

    def test_a_glossary_never_replaces_the_library(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                library, alias, link = obj.read_bytes(), obj.with_suffix('.json'), self.dir/'link'
                pack = lambda glossary: audit.pack_verified(QUAD, obj, glossary_out=glossary, proof_from=obj, target=arch, verifier='both')
                link.unlink(missing_ok=True), link.symlink_to(obj)
                for same in (obj, link):
                    with self.assertRaisesRegex(ValueError, 'distinct output paths'): pack(same)
                    self.assertEqual(obj.read_bytes(), library)
                os.link(obj, alias)                                         # a second name of the same file: only that name is given to another
                self.assertEqual(pack(alias)['verdict'], 'shown')
                self.assertEqual((obj.read_bytes(), json.loads(alias.read_text())['contract_id']), (library, cid))

    def test_worker_reads_the_same_section_as_the_cli(self):
        tool = [sys.executable, HERE/'ode_tool.py']
        for arch in ARCHES:
            with self.subTest(arch=arch):
                obj, cid = self.pack(arch)
                proof, other, library = delivered.proof_of(obj), obj.with_suffix('.proof'), obj.with_suffix('')
                other.write_bytes(proof)
                obj.rename(library)                                         # what it is follows from its bytes, not from its name
                obj.write_bytes(changed(library.read_bytes(), sh_name=0))
                view = subprocess.run([sys.executable, HERE/'accord_tool.py', 'verify', library, '--json', '--asm', '--contract', cid], capture_output=True, text=True, check=True)
                request = dict(cmd='verify', binary=str(library), contract=cid, asm=True)
                requests = [request, dict(request, binary=str(obj)), dict(request, proof=str(other)), dict(request, contract='a'*52),
                            dict(cmd='advise', source=str(library)),
                            dict(cmd='check', source=QUAD, out=str(self.dir))]
                worker = subprocess.run([*tool, 'serve'], input=''.join(json.dumps(r)+'\n' for r in requests), capture_output=True, text=True, check=True)
                ok, missing, detached, mismatch, adv_bin, bare = map(json.loads, worker.stdout.splitlines())
                self.assertTrue(ok['ok'], ok)
                self.assertEqual(ok['result'], json.loads(view.stdout))
                self.assertEqual(ok['result']['proof_b32'], ode_canon.blake3_b32(proof))
                for reply in (missing, detached, mismatch, adv_bin, bare): self.assertFalse(reply['ok'], reply)
                self.assertIn('.accord.proof', str(missing['result']['errors']))
                self.assertIn('.accord.proof', detached['error'])
                self.assertIn(f"the contract in this file is {cid}, and not {'a'*52}", str(mismatch['result']['errors']))
                self.assertIn('inspect', adv_bin['error'])
                self.assertIn('use pack', bare['error'])

    def test_nothing_is_written_without_a_proof(self):
        for cmd in ([HERE/'ode_tool.py', 'check', QUAD, '--out', self.dir], [HERE/'odec.py', QUAD, 'quad', self.dir/'quad.o'], [HERE/'odec.py', QUAD, '--all', self.dir],
                    [ROOT/'proof-core/prove.py', 'spec', 'job.statement', 'other.proof', 'x.o:f']):
            r = subprocess.run([sys.executable, *cmd], cwd=self.dir, capture_output=True, text=True)
            self.assertNotEqual(r.returncode, 0, r)
            self.assertNotIn('Traceback', r.stderr)
            self.assertEqual(list(self.dir.iterdir()), [])
        self.assertIn('ode_tool.py pack', r.stderr)


if __name__ == '__main__':
    unittest.main()
