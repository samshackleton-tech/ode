"""A specification can select words without a machine load of every other word."""
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ode_audit as audit
import ode_canon as canon


PROGRAM = '''
spec fn pick(src: &[u32; 12]) -> [u32; 4] {
    [src[4], src[5], src[6], src[7]]
}
extern "C" fn middle(dst: &out [u32; 4], src: &[u32; 12])
    ensures dst == pick(src)
    stack(0)
{
    let v: u32x4 = src.u32x4(16)
    dst.u32x4(0) := v
}
'''


class WordViews(unittest.TestCase):
    def test_a_caller_sees_the_word_alignment_and_exclusive_borrow(self):
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    path.write_text(PROGRAM)
                    got = audit.pack_verified(str(path), str(out), target=arch, c_abi=True, verifier='both')
                    for condition in ('aligned(a0, 4)', 'aligned(a1, 4)', 'disjoint(a0, a1, 1)'):
                        self.assertIn(condition, got['obligations']['requires'])
                        self.assertIn(condition, audit.format_audit_report(got))

    def test_explicit_alignment_reaches_the_verifiers(self):
        for arg, detail in (('&align(16) [u32; 12]', 'align a1 16'), ('&align(32) [u8]', 'align a1 32')):
            with self.subTest(arg=arg):
                src = f'''spec fn read(a: &[u32; 12]) -> [u32; 4] {{ [a[i] for i in 0..4] }}
contract (o: &out [u32; 4], s: {arg}) {{
    ensures o == read(s)
    stack(0)
}}
'''
                if 'u8' in arg:
                    src = src.replace('    ensures o == read(s)', '    requires s.len >= 48\n    ensures o == read(words(s[0..48]))')
                spec = audit.ode.Spec(canon.canonicalize(src)['canonical'])
                name, c = next(iter(spec.contracts.items()))
                self.assertIn(detail, audit.statement.contract_lines(c, name))

    def test_byte_and_word_contracts_cover_the_same_instructions(self):
        # A caller with arbitrary byte addresses must demand the byte order.
        # Keep the same word equation, and convert at the interface.
        byte = PROGRAM.replace('dst: &out [u32; 4], src: &[u32; 12]', 'dst: &out [u8; 16], src: &[u8; 48]')
        byte = byte.replace('ensures dst == pick(src)', 'ensures dst == bytes_of(pick(words(src)))')
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    def build(source):
                        path.write_text(source)
                        got = audit.pack_verified(str(path), str(out), target=arch, c_abi=True, verifier='both')
                        self.assertEqual(got['verdict'], 'shown', got)
                        code = audit.parse_elf64(out.read_bytes())['by_name']['.text'][0]['body']
                        return got, code
                    old, before = build(PROGRAM)
                    new, after = build(byte)
                    self.assertNotEqual(old['contract_b32'], new['contract_b32'])
                    self.assertEqual(before, after)
                    self.assertEqual(new['obligations']['requires'], ['disjoint(a0, a1, 1)'])
                    with self.assertRaises(audit.PackProofError):
                        build(byte.replace('src[4]', 'src[3]'))
                    mismatch = audit.audit_binary(str(out), expect_contract=old['contract_b32'], verifier='both')
                    self.assertEqual(mismatch['verdict'], 'refused')
                    self.assertIn('contract hash mismatch', str(mismatch['errors']))

    def test_numeric_index_does_not_become_a_word(self):
        # The enclosing result contains words. The start of the selection
        # is an ordinary number, including the literal in its initializer.
        text = '''spec fn pick(s: &[u8; 48], start: nat) -> [u32; 4] {
    let offset: nat = start + 1
    let w = words(s)
    [w[offset + j] for j in 0..4]
}
extern "C" fn copy(dst: &out [u8; 16], src: &[u8; 48])
    ensures dst == bytes_of(pick(src, 3))
    stack(0)
{
    dst.u32x4(0) := src.u32x4(16)
}
'''
        with tempfile.TemporaryDirectory() as root:
            src, out = Path(root) / 'copy.ode', Path(root) / 'copy.o'
            for arch in ('arm64', 'x86_64'):
                with self.subTest(arch=arch):
                    src.write_text(text)
                    got = audit.pack_verified(str(src), str(out), target=arch, c_abi=True, verifier='both')
                    self.assertEqual(got['verdict'], 'shown')
                    src.write_text(text.replace('start + 1', 'start + 2'))
                    with self.assertRaises(audit.PackProofError):
                        audit.pack_verified(str(src), str(out), target=arch, c_abi=True, verifier='both')

    def test_words_of_bytes_use_the_same_output_order(self):
        # No word-typed parameters: the call to words supplies the word view.
        # A second definition selects from it before the result is serialized.
        defs = '''spec fn pick(src: &[u8; 48]) -> [u32; 4] {
    let w = words(src)
    [w[i+4] for i in 0..4]
}
spec fn selected(src: &[u8; 48]) -> [u32; 4] { pick(src) }
'''
        body = PROGRAM[PROGRAM.index('extern'):].replace('u32; 12', 'u8; 48').replace('pick(src)', 'selected(src)')
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    path.write_text(defs + body)
                    got = audit.pack_verified(str(path), str(out), target=arch, c_abi=True, verifier='both')
                    self.assertEqual(got['verdict'], 'shown', got)
                    self.assertEqual(got['coverage']['instructions'], 3)
                    path.write_text(defs.replace('i+4', 'i+3') + body)
                    with self.assertRaises(audit.PackProofError):
                        audit.pack_verified(str(path), str(out), target=arch, c_abi=True, verifier='both')

    def test_only_used_words_need_terms(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root)/'middle.ode'
            out = Path(root)/'middle.o'
            for arch in ('x86_64','arm64'):
                with self.subTest(arch=arch):
                    path.write_text(PROGRAM)
                    result = audit.pack_verified(str(path), str(out), target=arch, c_abi=True, verifier='both')
                    self.assertEqual(result['verdict'], 'shown', result)
                    self.assertEqual(result['coverage']['instructions'], 3)
                    self.assertEqual({k:v['ok'] for k,v in result['verifiers'].items()},
                                     {'odeverify':True, 'verify2':True})
                    original = out.read_bytes()
                    for other in (0, 5, 11):
                        wrong = PROGRAM.replace('src[4]', f'src[{other}]')
                        path.write_text(wrong)
                        with self.assertRaises(audit.PackProofError):
                            audit.pack_verified(str(path), str(out), target=arch, c_abi=True, verifier='both')
                        self.assertEqual(out.read_bytes(), original)
                        # Change the expected answer and rebind the ELF symbol
                        # and proof header. Both readers must stop on the value,
                        # not on an ID mismatch or on the packing step above.
                        order = canon.canonicalize_ode(wrong, target=arch)
                        old, new = result['symbol'], order['symbol']
                        elf = audit.parse_elf64(audit.rename_elf_symbol(original, old, new))
                        elf['by_name']['.ode.ocl'][0]['body'] = order['canonical'].encode()
                        proof = elf['by_name'][audit.PROOF_SECTION][0]
                        proof['body'] = proof['body'].replace(old.encode(),new.encode())
                        trial = Path(root)/'wrong.o'
                        trial.write_bytes(audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections']))
                        bad = audit.audit_binary(str(trial), expect_contract=order['contract_id'], verifier='both')
                        self.assertEqual(bad['verdict'], 'refused', bad)
                        self.assertEqual({k:v['returncode'] for k,v in bad['verifiers'].items()},
                                         {'odeverify':1,'verify2':1},bad)


if __name__ == '__main__':
    unittest.main()
