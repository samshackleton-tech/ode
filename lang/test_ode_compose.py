"""An author may reuse an equation without requiring a callable object."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_audit
import ode_canon as canon
from ode_compose import compose


def order(text):
    r = canon.canonicalize(text)
    return r['contract_id'], r['canonical'].encode()


# f1 (`twice`) depends on a second definition f0 (`add`) and a constant C0, both private. The
# stack allowance and feature belong only to this source order.
PLUS = '''const K: u64 = 7
spec fn add(x: nat) -> nat { x + K }
spec fn twice(x: nat) -> nat { add(add(x)) }
contract (x: u64 in 0..256) -> u64 { ensures result == twice(x) needs(avx) stack(64) }
'''
CLAIM = 'contract (x: u64 in 0..256) -> u64 { ensures result == next(x) stack(0) }'


class Equations(unittest.TestCase):
    def test_different_orders_reuse_local_numbers(self):
        left, right = order(PLUS), order(PLUS.replace('= 7', '= 9'))
        ids = {'times': (left[0], 'f1'), 'plus': (right[0], 'f0')}
        data = dict((left, right))
        # Local values and equation calls have different binding rules.
        text = '''const C0: u64 = 100
spec fn f1(a0: nat) -> nat { a0+C0 }
spec fn combine(plus: nat) -> nat {
    let times = f1(plus)
    plus(times(times))
}
contract (x: u64 in 0..256) -> u64 { ensures result == combine(x) stack(0) }'''
        r = compose(text, ids, data.__getitem__)
        rev = compose(text, dict(reversed(list(ids.items()))), data.__getitem__)
        self.assertEqual(r, rev)
        self.assertEqual(r['canonical'].count('spec fn '), 5)
        self.assertNotIn('avx', r['canonical'])
        self.assertNotIn('stack(64)', r['canonical'])
        import ode
        spec = ode.Spec(canon.bind_symbol(r['canonical'], r['symbol']))
        top_fn = r['alias_map']['combine']
        for i in (0, 1, 255):
            self.assertEqual(spec.call(ode.Numbers(), top_fn, i), i + 100 + 14 + 9)

    def test_arity_at_either_end_of_an_import(self):
        cid, raw = order(PLUS)
        for call in ('next()', 'next(x,x)'):
            with self.subTest(call=call), self.assertRaisesRegex(ValueError, 'next.*expects 1'):
                compose(CLAIM.replace('next(x)', call), {'next': (cid, 'f1')}, {cid:raw}.__getitem__)
        with self.assertRaisesRegex(ValueError, 'add.*expects 1'):
            canon.canonicalize(PLUS.replace('add(add(x))', 'add(x,x)'))

    def test_one_snapshot_and_shared_children(self):
        digest, raw = order(PLUS)
        reads = []
        def read(cid):
            reads.append(cid)
            return raw
        text = CLAIM.replace('next(x)', 'next(once(x))')
        r = compose(text, {'next': (digest, 'f1'), 'once': (digest, 'f0')}, read)
        self.assertEqual(reads, [digest])
        self.assertEqual(r['canonical'].count('spec fn '), 2)
        self.assertEqual(canon.contract_id(r['canonical'].encode()), r['contract_id'])
        other = compose(CLAIM, {'next': (digest, 'f0')}, read)
        self.assertEqual(other['canonical'].count('spec fn '), 1)
        self.assertNotEqual(r['contract_id'], other['contract_id'])

    def test_no_capture_or_implicit_lookup(self):
        digest, raw = order(PLUS)
        read = {digest: raw}.__getitem__
        binding = {'next': (digest, 'f0')}
        for alias in ('words', 'n x', ' fn ', 'next()'):
            with self.subTest(alias=alias), self.assertRaises(ValueError):
                compose(CLAIM, {alias: (digest, 'f0')}, read)
        with self.assertRaisesRegex(ValueError, 'fresh'):
            compose('spec fn next(x: nat) -> nat { x }\n' + CLAIM, binding, read)
        with self.assertRaisesRegex(ValueError, 'already selected'):
            compose(CLAIM, dict(binding, more=(digest, 'f0')), read)
        for name in ('eq0_f1', 'f1'):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'no definition of'):
                compose(CLAIM.replace('next(x)', f'next({name}(x))'), binding, read)
        with self.assertRaisesRegex(ValueError, 'does not use'):
            compose(CLAIM.replace('next(x)', 'x'), binding, read)
        # A buyer's local definition may not take the place of what the
        # language has itself inside the selected equation.
        take = 'contract (out d: [4]u8,x: [4]u8) { ensures d == bytes_of(next(x)) stack(0) }'
        cast = order('spec fn next(x: [4]u8) -> [1]u32 { words(x) }\n' + take)
        with self.assertRaisesRegex(ValueError, '`words` is a name of the language'):
            compose('spec fn words(x: [4]u8) -> [1]u32 { [0] }\n' + take,
                    {'next': (cast[0], 'f0')}, lambda _: cast[1])

    def test_exact_snapshot_before_selection(self):
        digest, raw = order(PLUS)
        other = order(PLUS.replace('= 7', '= 9'))[1]
        for cid, fn, data, message in (
            (digest[:15], 'f0', raw, 'full contract ID'),
            (digest, 'f0', other, 'expected the bytes'),
            (digest, 'f0', raw[:-1], 'expected the bytes'),
            (canon.blake3_b32(raw+b'\n'), 'f0', raw+b'\n', 'canonical'),
            (digest, 'f2', raw, 'no specification'),
            (digest, 'C0', raw, 'no specification'),
        ):
            with self.subTest(message=message, fn=fn), self.assertRaisesRegex(ValueError, message):
                compose(CLAIM, {'next': (cid, fn)}, lambda _: data)
        with self.assertRaises(KeyError):
            compose(CLAIM, {'next': (digest, 'f0')}, {}.__getitem__)

    def test_ordinary_object_has_no_supplier_dependency(self):
        cid, raw = order(PLUS)
        chosen = compose(CLAIM, {'next': (cid, 'f1')}, {cid:raw}.__getitem__)
        different = compose(CLAIM, {'next': (cid, 'f0')}, {cid:raw}.__getitem__)
        src = PLUS.split('contract (')[0] + '''extern "C" fn answer(x: u64 in 0..256) -> u64
    ensures result == twice(x) stack(0) { return x + 14 }'''
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'answer.ode'
            path.write_text(src)
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    obj = path.with_suffix('.o')
                    r = ode_audit.pack_verified(str(path), str(obj), fn_name='answer', target=arch, verifier='both')
                    self.assertEqual(r['canonical_acc'], chosen['canonical'])
                    self.assertEqual(r['code']['functions'], 1)
                    for expected, outcome in ((chosen, 'shown'), (different, 'refused')):
                        a = ode_audit.audit_binary(obj, contract=expected['contract_id'], verifier='both')
                        self.assertEqual(a['verdict'], outcome)


if __name__ == '__main__':
    unittest.main()
