"""Both operands fit in k bits. The proof should keep that bound at any width."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_audit


class BitBounds(unittest.TestCase):
    def test_common_bit_width(self):
        # The 24-bit case is the XOR in a CRC-24 update. Its arithmetic
        # justification applies to other widths and to disjunction too.
        with tempfile.TemporaryDirectory() as td:
            src = Path(td)/'narrow.ode'
            obj = Path(td)/'narrow.o'
            for arch in ('x86_64','arm64'):
                for bits in (7, 9, 17, 23, 24, 25, 31, 32, 47):
                    hi = 1 << bits
                    for op in ('^', '|'):
                        with self.subTest(arch=arch,bits=bits,op=op):
                            text = f'''extern "C" fn combine(x:u64, y:u64 in 0..{hi}) -> u64 in 0..{hi}
    ensures result == (x % {hi}) {op} y
    stack(0)
{{ return (x & {hi-1}) {op} y }}
'''
                            def pack(upper):
                                src.write_text(text.replace('y:u64 in 0..'+str(hi), 'y:u64 in 0..'+str(upper)))
                                return ode_audit.pack_verified(str(src),str(obj),fn_name='combine',
                                    c_abi=True,target=arch,verifier='both')
                            # x=0 and y=hi shows why both operands matter.
                            with self.assertRaises(ode_audit.PackProofError):
                                pack(hi+1)
                            self.assertEqual(pack(hi)['verdict'],'shown')
                # The recorded shape: a masked value and a constant of the same width.
                with self.subTest(arch=arch,shape='constant'):
                    src.write_text('''extern "C" fn step(x: u64) -> u64 in 0..16777216
    ensures result == (x % 16777216) ^ 8801531
    stack(0)
{ return (x & 16777215) ^ 8801531 }
''')
                    self.assertEqual(ode_audit.pack_verified(str(src),str(obj),fn_name='step',
                        c_abi=True,target=arch,verifier='both')['verdict'],'shown')


if __name__ == '__main__':
    unittest.main()
