"""Two suppliers for five orders, on both targets, and what the recipient makes of them.

    python3 examples/reading/test_reading.py

Build both verifiers and `Receipt` first. The calls of the machine code need x86-64 Linux and `cc`.
"""
import ctypes
from pathlib import Path
import platform
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / 'lang'), str(HERE.parent)]
import ode_audit
import ode_canon
import receipt

ORDERS = {
    'line_end': 'vbzoc5kr5f5kvpzpfdvdpp6ro4z5fihtjz63kz5atoeolvtu5wja',
    'decimal_word': 'degdjywjpuw42pied7ir3pgbolaks4ma6ygwly7c3klhuryw625q',
    'hex_chunk': 'gqokojo2wr4uvm4kgmpqotuv4gm57xbsvtqjx2taqsy7lwk7saoa',
    'contract_spelling': 'o6q62zfujxdom2yfnt2zg57rfayv6c3vp6lyapkxmjjig4ve4h7q',
    'cancel_pair': 'aynl6az2hmfwmiogtasmtavkwgrad67v2nq6y5hqjpxowtw25vta',
}
OTHER = 1 << 32
DIGITS = b"0123456789abcdefABCDEF"


def number(s):
    return min(int(s), OTHER) if s and all(48 <= c <= 57 for c in s) else OTHER


def octets(s):
    ok = 1 <= len(s) <= 8 and len(s) % 2 == 0 and all(c in DIGITS for c in s)
    return int(s, 16) if ok else OTHER


def spelling(s):
    return int(len(s) == 52 and all(c in b"abcdefghijklmnopqrstuvwxyz234567" for c in s) and s[51] in b"aq")


def cancels(s):
    """Two rows of offsets, first the constants: do they add to a negative constant and nothing else?"""
    pairs = list(zip(s[::2], s[1::2]))
    return int(len(s) >= 2 and len(s) % 2 == 0 and sum(pairs[0]) < 256 and all(a + b == 256 for a, b in pairs[1:]))


MEANING = {
    'line_end': lambda s: (s + b"\n").index(b"\n"),
    'decimal_word': number,
    'hex_chunk': octets,
    'contract_spelling': spelling,
    'cancel_pair': cancels,
}


def inputs():
    rng = random.Random(20261222)
    yield from (b"", b"\n", b"0", b"4294967295", b"4294967296", b"00000000000007", b"+A", b"0A", b"00af", b"123456789a",
                b"a" * 52, b"a" * 51 + b"b", b"q" * 52, b"a" * 53, bytes([125, 130, 129, 127]), bytes([125, 131, 129, 127]),
                bytes([0, 0, 0, 0]), bytes([125, 130, 129]))
    for alphabet in (bytes(range(256)), b"0123456789", DIGITS, b"abcdefghijklmnopqrstuvwxyz234567", b"x\n"):
        for _ in range(300):
            yield bytes(rng.choices(alphabet, k=rng.choice((1, 2, 4, 6, 8, 9, 10, 11, 40, 52))))
    for _ in range(300):
        rows = [rng.randrange(1, 256) for _ in range(rng.randrange(1, 9))]
        yield bytes(x for a in rows for x in (a, 256 - a if a != rows[0] else rng.randrange(256)))


class ReadingTests(unittest.TestCase):
    def test_two_suppliers_for_each_order(self):
        native = platform.system() == 'Linux' and platform.machine() == 'x86_64'
        for arch in ('x86_64', 'arm64'):
            for task, cid in ORDERS.items():
                with self.subTest(arch=arch, task=task), TemporaryDirectory() as d:
                    objects = []
                    for source in (task, 'blocks'):
                        objects.append(Path(d) / f'{source}.o')
                        made = ode_audit.pack_verified(str(HERE / (source + '.ode')), str(objects[-1]), fn_name=task,
                                                       target=arch, c_abi=True, verifier='both')
                        self.assertEqual((made['verdict'], made['contract_b32']), ('shown', cid))
                    for report in receipt.receive(HERE / 'Reading.lean', cid, *objects):
                        self.assertEqual(report['means'], ['Reading.' + task])
                    self.assertGreaterEqual(receipt.controls(HERE / 'Reading.lean', objects[0].read_bytes()), 4)
                    if native and arch == 'x86_64':
                        for obj in objects:
                            self.compare(task, obj)

    def compare(self, task, obj):
        shared = obj.with_suffix('.so')
        subprocess.run(['cc', '-shared', '-o', shared, obj], check=True)
        call = getattr(ctypes.CDLL(str(shared)), ode_canon.accord_symbol(ORDERS[task]))
        call.argtypes, call.restype = [ctypes.c_char_p, ctypes.c_uint64], ctypes.c_uint64
        seen = set()
        for s in inputs():
            want = MEANING[task](s)
            self.assertEqual(call(s, len(s)), want, (obj.name, s))
            seen.add(want)
        self.assertGreater(len(seen), 1)


if __name__ == '__main__':
    unittest.main()
