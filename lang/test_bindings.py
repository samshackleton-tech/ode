"""The same spelling can name a function and its argument in one file."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_audit
import ode_canon
import ode_unified


MATH = '''spec fn plus(x: nat) -> nat { x + 1 }
spec fn next(plus: nat) -> nat { plus(plus) }
'''
CLIENT = '''use math = "math.ode"
spec fn plus(n: nat) -> nat { n + 2 }
extern "C" fn apply(b: u8) -> u64
    ensures result == math.next(b)
    stack(0)
{ return b + 1 }
'''


class Bindings(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name)
        self.math = root / 'math.ode'
        self.entry = root / 'entry.ode'
        self.obj = root / 'library.o'

    def pack(self, target):
        return ode_audit.pack_verified(str(self.entry), str(self.obj), fn_name='apply',
                                       target=target, c_abi=True, verifier='both')

    def test_client_cannot_change_an_imported_equation(self):
        # Choose the agreement without the importing file or either body.
        wanted = ode_canon.canonicalize(MATH + 'contract (b: u8) -> u64 {\n'
                                         '    ensures result == next(b)\n    stack(0)\n}\n')
        self.math.write_text(MATH)
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.entry.write_text(CLIENT)
                actual = ode_canon.canonicalize_file(str(self.entry), 'apply', target=target)
                self.assertEqual(actual['canonical'], wanted['canonical'])
                self.assertEqual(self.pack(target)['verdict'], 'shown')
                result = ode_audit.audit_binary(str(self.obj), expect_contract=wanted['contract_id'],
                                                 verifier='both')
                self.assertEqual(result['verdict'], 'shown')
                self.obj.unlink()
                self.entry.write_text(CLIENT.replace('return b + 1', 'return b + 2'))
                with self.assertRaisesRegex(ode_audit.PackProofError, 'return value'):
                    self.pack(target)
                self.assertFalse(self.obj.exists())

    def test_helper_clause_keeps_callee_separate_from_value(self):
        program = '''spec fn plus(x: nat) -> nat { x + 1 }
fn step(plus: u8) -> u64 ensures result == plus(plus) stack(0) { return plus + 1 }
extern "C" fn apply(b: u8) -> u64 ensures result == plus(b) stack(0) { return step(b) }
'''
        self.entry.write_text(program)
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.assertEqual(self.pack(target)['verdict'], 'shown')
                _, helper, _ = ode_audit.split_proof_bundle(ode_audit.read_proof(self.obj))
                self.assertIn('result == f0(plus)', helper)

    def test_imports_cannot_borrow_declarations_from_the_client(self):
        for local, other in [
            ('spec fn next(x: nat) -> nat { plus(x) }', 'spec fn plus(n: nat) -> nat { n + 2 }'),
            ('spec fn next(x: nat) -> nat { x + delta }', 'const delta: u64 = 2'),
            ('fn next(x: u8) -> u64 ensures result == x + 2 { return plus(x) }',
             'fn plus(n: u8) -> u64 ensures result == n + 2 { return n + 2 }'),
        ]:
            with self.subTest(local=local):
                self.math.write_text(local)
                client = 'use math = "math.ode"\n' + other + '\n'
                self.entry.write_text(client)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, r'math\.ode: line 1:.*(plus|delta)'):
                    ode_unified.parse_unified(client, str(self.entry))

    def test_only_function_parameters_bind_a_call(self):
        helper = 'fn plus(n: u8) -> u64 ensures result == n + 1 stack(0) { return n + 1 }\n'
        for kind in ('fn', 'inline fn'):
            self.math.write_text(helper + kind + ' next(plus: u8) -> u64 ensures result == plus + 1 '
                                 '{ return plus(plus) }\n')
            self.entry.write_text('use math = "math.ode"\nextern "C" fn apply(n: u8) -> u64 '
                                  'ensures result == n + 1 stack(16) { return math.next(n) }\n')
            for target in ('arm64', 'x86_64'):
                with self.subTest(target=target, kind=kind):
                    self.assertEqual(self.pack(target)['verdict'], 'shown')

        self.entry.write_text(helper + '''inline fn next(plus: u8) -> u64
    ensures result == plus + 1 { return plus(plus) }
extern "C" fn apply(n: u8) -> u64 ensures result == n + 1 stack(16) { return next(n) }
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target, kind='local inline'):
                self.assertEqual(self.pack(target)['verdict'], 'shown')

        self.math.write_text(helper + '''inline fn next(x: u64, plus: inline fn(y: u64) -> u64
    ensures result == y +% 2) -> u64 ensures result == x +% 2 { return plus(x) }
''')
        self.entry.write_text('''use math = "math.ode"
extern "C" fn apply(n: u64) -> u64 ensures result == n +% 2 stack(16) {
    return math.next(n, inline fn(y: u64) -> u64 { y +% 2 })
}
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target, kind='callback'):
                self.assertEqual(self.pack(target)['verdict'], 'shown')


if __name__ == '__main__':
    unittest.main()
