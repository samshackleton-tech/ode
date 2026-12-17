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

    def test_duplicate_module_alias_does_not_select_the_second(self):
        self.math.write_text(MATH.replace('x + 1', 'x + 2'))
        self.math.with_name('second.ode').write_text(MATH)
        self.entry.write_text(CLIENT.replace('spec fn plus', 'use math = "second.ode"\nspec fn plus'))
        with self.assertRaisesRegex(ode_unified.UnifiedErr, 'duplicate.*math'):
            self.pack('arm64')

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

    def test_a_value_field_is_not_an_import(self):
        self.math.write_text('const len: u64 = 7\n')
        self.entry.write_text('''use lib = "math.ode"
extern "C" fn apply(lib: &[trace u8]) -> trace u64
    requires lib.len <= 64
    ensures result == lib.len
    stack(0)
{ return lib.len }
''')
        wanted = ode_canon.canonicalize('''contract (s: &[trace u8]) -> trace u64 {
    requires s.len <= 64
    ensures result == s.len
    stack(0)
}''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.assertEqual(self.pack(target)['contract_b32'], wanted['contract_id'])

    def test_function_names_also_work_after_a_module_dot(self):
        for spec, code in (('on', 'mix'), ('mix', 'on')):
            self.math.write_text(f'''spec fn {spec}(v: nat) -> nat {{ v + 1 }}
inline fn {code}(v: u8) -> u64 {{ return v + 1 }}
''')
            self.entry.write_text(f'''use lib = "math.ode"
inline fn {code}(v: u8) -> u64 {{ return v + 2 }}
extern "C" fn apply(x: u8) -> u64 ensures result == lib.{spec}(x) stack(0) {{
    return lib.{code}(x)
}}
''')
            for target in ('arm64', 'x86_64'):
                with self.subTest(target=target, code=code):
                    self.assertEqual(self.pack(target)['verdict'], 'shown')

    def test_pack_selects_code_for_the_entry_and_the_calls_it_makes(self):
        body = '''use lib = "math.ode"
extern "C" fn apply(x: u64) -> u64 ensures result == x stack(32) {
    return lib.portable(x)
}
'''
        for arch, other in [('x86_64', 'arm64'), ('arm64', 'x86_64')]:
            part = f'''fn only(x: u64) -> u64 ensures result == x stack(0) {{
    for {other} {{ return x }}
}}
'''
            self.math.write_text(part + 'fn portable(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
            with self.subTest(target=arch, choice='portable'):
                self.entry.write_text(body)
                expected = ode_canon.canonicalize_file(str(self.entry), 'apply', target=arch)
                result = self.pack(arch)
                self.assertEqual(result['verdict'], 'shown')
                self.assertEqual(result['contract_b32'], expected['contract_id'])
                self.assertEqual(result['coverage']['functions'], 2)
            with self.subTest(target=arch, choice='other'):
                self.entry.write_text(body.replace('lib.portable', 'lib.only'))
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'no implementation'):
                    self.pack(arch)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'no implementation'):
                    ode_canon.canonicalize_file(str(self.math), 'only', target=arch)
                self.assertEqual(self.pack(other)['verdict'], 'shown')

    def test_wide_neighbor_does_not_force_a_vector_isa_on_the_entry(self):
        self.entry.write_text('''fn columns(dst: &out [u32; 16], src: &[u32; 16])
    ensures dst == src
    needs(avx512)
    stack(0)
{
    dst.u32x16(0) := src.u32x16(0)
}
extern "C" fn apply(x: u64) -> u64 ensures result == x stack(0) { return x }
''')
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                result = self.pack(target)
                self.assertEqual(result['coverage']['functions'], 1)
                self.assertFalse(result['obligations']['needs'])
        with self.assertRaisesRegex(ode_unified.UnifiedErr, 'u32x16'):
            ode_audit.pack_verified(str(self.entry), str(self.obj), fn_name='columns',
                                    target='arm64', c_abi=True, verifier='both')

    def test_helper_error_precedes_its_missing_argument_registers(self):
        # Nine arguments fit the private convention on both processors.
        # The convention cannot be computed until the helper lowers.
        source = '''fn ninth(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64,x:u64) -> u64
    ensures result == x / 3 { return x / 3 }
extern "C" fn apply(x:u64) -> u64 ensures result == x / 3 {
    return ninth(1,2,3,4,5,6,7,8,x)
}'''
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                self.entry.write_text(source)
                with self.assertRaises(ode_unified.UnifiedErr) as stop:
                    self.pack(target)
                self.assertIn('power of two', str(stop.exception))
                self.assertNotIn('too many arguments', str(stop.exception))
                good = source.replace('/ 3', '/ 2')
                self.entry.write_text(good)
                self.assertEqual(self.pack(target)['verdict'], 'shown')
                self.entry.write_text(good.replace('8,x)', 'x)'))
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'expects 9'):
                    self.pack(target)

    def test_recursive_call_uses_its_own_argument_registers(self):
        # Positions eight and nine are not C argument registers on x86-64;
        # the ninth is not one on AArch64 either.
        text = '''spec fn answer(x: nat, n: nat) -> nat decreases n {
    if n == 0 { x } else { answer(x + 1, n - 1) }
}
fn count(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, x: trace u64, n: trace u64) -> trace u64
    requires x + n <= 255
    ensures result == answer(x, n)
    decreases n
    stack(32 + 32 * n)
{
    if n == 0 { return x }
    return count(a, b, c, d, e, f, g, x + 1, n - 1)
}
extern "C" fn apply(x: trace u64, n: trace u64) -> trace u64
    requires x + n <= 255
    ensures result == answer(x, n)
    stack(8256)
{ return count(1, 2, 3, 4, 5, 6, 7, x, n) }
'''
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                self.entry.write_text(text)
                got = self.pack(target)
                self.assertEqual(got['verdict'], 'shown', got)
                self.assertEqual(got['coverage']['functions'], 2)
                self.entry.write_text(text.replace('g, x + 1, n - 1', 'g, x, n - 1'))
                with self.assertRaises(ode_audit.PackProofError):
                    self.pack(target)

    def test_inline_parameter_can_call_a_named_function(self):
        self.math.write_text('''fn inc(v: u8) -> u64 ensures result == v + 1 stack(0) { return v + 1 }
''')
        self.entry.write_text('''use lib = "math.ode"
inline fn invoke(x: u8, op: inline fn(y: u8) -> u64 ensures result == y + 1) -> u64
    ensures result == x + 1 { return op(x) }
extern "C" fn apply(x: u8) -> u64 ensures result == x + 1 stack(16) {
    return invoke(x, lib.inc)
}
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                r = self.pack(target)
                self.assertEqual(r['verdict'], 'shown')
                self.assertEqual(r['coverage']['functions'], 2)

    def test_callback_clause_ends_before_the_next_parameter(self):
        self.entry.write_text('''inline fn inc(y: u64) -> u64 ensures result == y +% 1 { return y +% 1 }
inline fn via(op: inline fn(y: u64) -> u64 ensures result == y +% 1, x: u64) -> u64
    ensures result == x +% 1 { return op(x) }
extern "C" fn apply(v: u64) -> u64 ensures result == v +% 1 stack(0) { return via(inc, v) }
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.assertEqual(self.pack(target)['verdict'], 'shown')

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
