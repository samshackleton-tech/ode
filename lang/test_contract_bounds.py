"""A declared interval has to reach the machine statement or stop translation."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode2_ocl
import ode_audit
import ode_unified


TARGETS = ('x86_64', 'arm64')


class ContractBounds(unittest.TestCase):
    def pack(self, source, arch):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'count.ode'
            path.write_text(source)
            return ode_audit.pack_verified(str(path), str(path.with_suffix('.o')), fn_name='count',
                                           target=arch, c_abi=True, verifier='both')

    def test_result_bound_cannot_vanish_at_either_boundary(self):
        # The old translator turned 1..3 into just < 3, for both readers.
        for ty in ('u64<1..3>', 'u64<1..>', 'u64<0..n>', '{ y: u64 | y > 0 }'):
            with self.subTest(ty=ty, step='receipt'):
                with self.assertRaisesRegex(ode2_ocl.OclErr, 'result'):
                    ode2_ocl.parse_ocl_file('contract (n:u64) -> '+ty+' { ensures result == 0 stack(0) }')
            for arch in TARGETS:
                source = 'extern "C" fn count(n:u64) -> '+ty+' ensures result == 0 stack(0) { return 0 }'
                with self.subTest(ty=ty, arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'result'):
                    self.pack(source,arch)

    def test_fields_and_elements_do_not_lose_promises(self):
        for source in (
            '''struct Pair { x: u64<1..3>, y: u64 }
extern "C" fn count(o: &out Pair) ensures o.x == 0, o.y == 1 stack(0) {
    o.x := 0
    o.y := 1
}''',
            '''extern "C" fn count(o: &out [u8<1..3>; 1]) ensures o == [0] stack(0) { o[0] := 0 }''',
            '''extern "C" fn count(o: &mut [u8; 1] ~> [u8<1..3>; 1]) ensures o == [0] stack(0) { o[0] := 0 }''',
        ):
            for arch in TARGETS:
                with self.subTest(source=source,arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'field|element'):
                    self.pack(source,arch)
        with self.assertRaisesRegex(ode2_ocl.OclErr, 'element'):
            ode2_ocl.parse_ocl_file('contract (o: &out [u8<1..3>; 1]) { ensures o == [0] stack(0) }')

    def test_zero_based_range_and_input_lower_bound_survive(self):
        for arch in TARGETS:
            source = '''extern "C" fn count(x: u64<1..4>) -> u64<0..=2>
    ensures result == x - 1 stack(0) { return x - 1 }'''
            with self.subTest(arch=arch):
                self.assertEqual(self.pack(source,arch)['verdict'], 'shown')
                for change in (source.replace('1..4','0..4'), source.replace('0..=2','0..2')):
                    with self.assertRaises(ode_audit.PackProofError):
                        self.pack(change,arch)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'result'):
                    self.pack(source.replace('stack(0)', ', result < 0 stack(0)'),arch)

    def test_result_equation_and_range_are_separate(self):
        with self.assertRaisesRegex(ode2_ocl.OclErr, 'equation'):
            ode2_ocl.parse_ocl_file('contract (x:u64) -> u64<0..3> { ensures x == x stack(0) }')
        for arch in TARGETS:
            with self.subTest(arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'bool result'):
                self.pack('extern "C" fn count() -> bool ensures result == 1, result < 1 stack(0) { return 1 }',arch)

    def test_a_refinement_cannot_widen_a_byte(self):
        _,_,decls = ode2_ocl.parse_ocl_file('contract f(x: u8<0..300>) -> u8<0..300> { ensures result == x stack(0) }')
        self.assertEqual(decls['f']['ret_below'],256)
        self.assertIn(('bin','<',('name','x'),('num',256)),decls['f']['asks'])
        for arch in TARGETS:
            with self.subTest(arch=arch), self.assertRaises(ode_audit.PackProofError):
                self.pack('extern "C" fn count() -> u8<0..300> ensures result == 299 stack(0) { return 299 }',arch)


if __name__ == '__main__':
    unittest.main()
