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
