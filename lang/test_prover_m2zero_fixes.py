#!/usr/bin/env python3
"""Causal dual-ISA tests for M2=0 prover fixes (`need compare` return split & `opened == 0` `t same`)."""
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import delivered
import ode_audit
import ode_tool
import prove
from by_hash import by_hash




class TestProverM2ZeroFixes(unittest.TestCase):
    def test_01_need_compare_return_split_branchless_select_both_isas(self):
        """Branchless `select(f == 3, 4, f)` proves against chained `if f == 0 ...` equality
        dispatch via proof-only `t split` (M2 = 0) on both x86-64 and AArch64, including when
        `f` is kept out of the trace (zero machine branches)."""
        src = """spec fn did_size(f: nat) -> nat {
    if f == 0 {
        0
    } else if f == 1 {
        1
    } else if f == 2 {
        2
    } else {
        4
    }
}

extern "C" fn dictionary_size(f: u64 in 0..4) -> u64
    ensures result == did_size(f)
    stack(0)
{
    return select(f == 3, 4, f)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_cmp_split_") as td:
            sp = os.path.join(td, "did_size.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"did_size_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="dictionary_size", target=arch, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_02_need_compare_upper_bounded_flag_both_isas(self):
        """Upper-bounded `c == 1` (`c: u64 in 0..2`, kept out of trace) settles via single
        half-bounded `t split` (`d_le0`) on both x86-64 and AArch64."""
        src = """spec fn pick_one(c: nat, a: nat, b: nat) -> nat {
    if c == 1 { a } else { b }
}

extern "C" fn pick(c: u64 in 0..2, a: u64, b: u64) -> u64
    ensures result == pick_one(c, a, b)
    stack(0)
{
    return select(c == 1, a, b)
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_cmp_flag_") as td:
            sp = os.path.join(td, "pick.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"pick_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="pick", target=arch, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_folded_letter_across_an_arithmetic_witness(self):
        # The last comparison can be only a few decisions from the
        # return but separated from it by more than a hundred row lines.
        source = '''spec fn nibble(c: nat) -> nat {
    if c >= 48 && c <= 57 { c - 48 }
    else if c >= 65 && c <= 70 { c - 55 }
    else if c >= 97 && c <= 102 { c - 87 }
    else { 16 }
}
extern "C" fn digit(c: vartime u64 in 0..256) -> vartime u64 in 0..17
    ensures result == nibble(c)
    stack(0)
{
    let digit = c -% 48
    if digit < 10 { return digit }
    let letter = (c & 223) -% 65
    if letter < 6 { return letter + 10 }
    return 16
}
'''
        self.check_both(source,'digit')

    def test_repeated_exits_require_independent_cases(self):
        # Letters and digits are disjoint. Every early return must prove
        # that this character is in neither interval, at its own offset.
        source = '''use text = "records.ode"
extern "C" fn spell(s: []vartime u8) -> vartime u64 in 0..2
    requires s.len <= 65535
    ensures result == text.spelling(s)
    stack(256)
{
    if s.len != 52 { return 0 }
    unroll i in 0..51 {
        let b = u64(s[i])
        if b -% 97 >= 26 {
            if b -% 50 >= 6 { return 0 }
        }
        join invariant text.spelling(s) == text.letters(s,i+1)
    }
    if s[51] == 97 { return 1 }
    return select(s[51] == 113, 1, 0)
}
'''
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            (folder/'records.ode').write_bytes((ROOT/'examples/reading/records.ode').read_bytes())
            src, obj = folder/'spell.ode', folder/'spell.o'
            src.write_text(by_hash(folder, source))
            for target in ('x86_64', 'arm64'):
                with self.subTest(target=target):
                    result = ode_audit.pack_verified(str(src),str(obj),fn_name='spell',target=target,verifier='both')
                    for v in ('lean','rust'):
                        self.assertTrue(result['verifiers'][v]['ok'])
                    proof = delivered.proof_of(obj)
                    self.assertGreaterEqual(proof.count(b't split\n'), 51)
                    # Repeating one case at another suffix is no evidence
                    # about that suffix. Both readers must notice the swap.
                    i = proof.index(b't open 25\n', proof.index(b't split\n'))
                    wrong = proof[:i] + proof[i:].replace(b't open 25\n',b't open 26\n',1)
                    raw = obj.read_bytes()
                    self.assertEqual(raw.count(proof),1)
                    obj.write_bytes(raw.replace(proof,wrong))
                    answer = ode_audit.audit_binary(str(obj),contract=result['contract_b32'],verifier='both')
                    for v in ('lean','rust'):
                        self.assertFalse(answer['verifiers'][v]['ok'])

    def test_a_clear_is_not_repeated(self):
        # Where the whole register is compared, nothing that is cleared helps. The same `clear` after itself was tried
        # again and again: hundreds of them, each in a longer proof.
        source = '''spec fn absent(a: []u8, b: u8, n: nat) -> nat
    decreases n
{
    if n == 0 { 1 } else if a.len < n { 0 } else { if a[n - 1] == b { 0 } else { absent(a, b, n - 1) } }
}

extern "C" fn find(a: []vartime u8, b: u64) -> u64
    ensures result <= a.len
    ensures absent(a, u8(b), result) == 1
    ensures a.len <= result || a[result] == u8(b)
    reveal u8(b)
    stack(0)
{
    let c = CUT
    for i in 0..a.len
        invariant absent(a, u8(b), i) == 1KEEPS
    {
        if a[i] == c { return i }
    }
    return a.len
}
'''
        ask, proofs = prove.Prover.ask, []
        def observe(prover, proof, *args, **kw):
            proofs.append(proof)
            return ask(prover, proof, *args, **kw)
        for target in ('x86_64', 'arm64'):
            for cut, keeps, right in (('b & 255', ', c == u8(b)', True), ('b', '', False)):
                with self.subTest(target=target, right=right), tempfile.TemporaryDirectory() as td, \
                        patch.dict(os.environ, ODE_PROOF_CACHE='0'), patch.object(prove.Prover, 'ask', observe):
                    path = Path(td)/'find.ode'; path.write_text(source.replace('CUT', cut).replace('KEEPS', keeps)); proofs.clear()
                    verdict = ode_tool.run_check(str(path), target=target, verifier='lean')['verdict']
                    self.assertEqual(verdict == 'shown', right, verdict)
                    for proof in proofs:
                        self.assertFalse(any(a == b and a.startswith('clear ') for a, b in zip(proof, proof[1:])))

    def test_two_packed_words_advance_the_same_recursive_equation(self):
        # A mismatch can be in the second word. Follow the suffix at
        # the cursor before spending the search on earlier calls.
        source = '''use spec = "records.ode"
extern "C" fn cancel(s: []vartime u8) -> vartime u64 in 0..2
    requires s.len <= 65535
    ensures result == spec.contradiction(s)
    stack(256)
{
    if s.len < 2 { return 0 }
    if s[0] + s[1] >= 256 { return 0 }
    var p: u64 := 2
    while p + 16 <= s.len
        invariant 2 <= p, p <= s.len
        invariant spec.contradiction(s) == spec.opposed(s,p)
        decreases s.len - p
    {
        unroll i in 0..2 {
            let w = s.u64(p + i*8)
            let m: u64 = 0x00ff00ff00ff00ff
            if (w & m) + ((w >> 8) & m) != 0x0100010001000100 { return 0 }
        }
        p := p + 16
    }
    while p < s.len
        invariant 2 <= p, p <= s.len
        invariant spec.contradiction(s) == spec.opposed(s,p)
        decreases s.len - p
    {
        if p+1 >= s.len { return 0 }
        if s[p] + s[p+1] != 256 { return 0 }
        p := p+2
    }
    return 1
}
'''
        self.check_both(source, 'cancel')

    def test_two_letters_with_one_bit_cleared(self):
        self.check_both('''extern "C" fn flag(c: vartime u64 in 0..256) -> vartime u64 in 0..2
    ensures result == if c == 97 || c == 113 { 1 } else { 0 }
    stack(0)
{
    return select((c & 239) == 97, 1, 0)
}
''', 'flag')

    def test_a_byte_read_before_the_one_that_asks_keeps_a_byte_of_its_own(self):
        """`b[j]` reads a byte whose place only the arithmetic knows. A read before it took a byte of its own where the proof ended; the
        answer to the later read's `need samebyte` must reach the later read, so the earlier one is given `t newbyte 0`. With `& 6` the
        function reads another byte than its contract says, and is refused with a proof."""
        code = '''extern "C" fn f(k: vartime u64, i: vartime u64 in 0..16, b: [8]vartime u8) -> vartime u64
    ensures result == b[(k + i) % 8]
    stack(64)
{
    let j = (k +% i) & MASK
    return b[j]
}
'''
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / 'f.ode'
            for mask, verdict in (('7', 'shown'), ('6', 'refused with a proof')):
                src.write_text(code.replace('MASK', mask))
                for arch in ('x86_64', 'arm64'):
                    with self.subTest(mask=mask, arch=arch):
                        r = ode_tool.run_check(str(src), ['f'], target=arch, verifier='both')
                        self.assertEqual(r['verdict'], verdict, r.get('diagnostic'))

    def test_recursive_equation_after_a_packed_comparison(self):
        source = '''spec fn equal_sums(s: [8]u8, i: nat) -> nat
    decreases 8-i
{
    if i >= 8 { 1 }
    else if s[i]+s[i+1] != 256 { 0 }
    else { equal_sums(s,i+2) }
}
extern "C" fn sums(s: [8]vartime u8) -> vartime u64 in 0..2
    ensures result == equal_sums(s,0)
    stack(0)
{
    let w = s.u64(0)
    let m: u64 = 0x00ff00ff00ff00ff
    if (w & m) + ((w >> 8) & m) != 0x0100010001000100 { return 0 }
    return 1
}
'''
        self.check_both(source,'sums')

    def check_both(self, source, fn):
        with tempfile.TemporaryDirectory() as td:
            p, obj = Path(td)/'sample.ode', Path(td)/'sample.o'
            p.write_text(by_hash(ROOT/'examples/reading', source))
            shutil.copy(ROOT/'examples/reading/records.ode', td)
            for arch in ('x86_64','arm64'):
                with self.subTest(arch=arch):
                    result=ode_audit.pack_verified(str(p),str(obj),fn_name=fn,target=arch,verifier='both')
                    self.assertEqual(result['verdict'],'shown')
                    self.assertIn(b't split',delivered.proof_of(obj))
                    for v in ('lean','rust'):
                        self.assertTrue(result['verifiers'][v]['ok'])

    def test_03_multi_field_struct_opened0_same_pairs_both_isas(self):
        """Multi-field struct `ensures` whose first field (`o.w0`) leaves a `same_pairs` match
        for a recursive spec call still runs deterministic `opened == 0` wrapper collapse for
        subsequent fields (`o.w1`, `o.w2`, `o.w3`) instead of unrolling recursion."""
        src = """record Quad {
    w0: u64,
    w1: u64,
    w2: u64,
    w3: u64,
}

spec fn rec_mix(x: nat, c: nat, steps: nat, w: nat) -> nat
    decreases steps
{
    if steps == 0 {
        (x + c + w) % 18446744073709551616
    } else {
        rec_mix((x + c + 1) % 18446744073709551616, c, steps - 1, w)
    }
}

spec fn wrap_call(x: nat, c: Quad, steps: nat, w: nat) -> nat {
    rec_mix(x, c.w0, steps, w)
}

spec fn fixed_mix(x: nat, w: nat) -> nat {
    rec_mix(x, 121665, 17, w)
}

fn set_quad(out o: Quad, a: u64, b: u64, c: u64, d: u64)
    ensures o.w0 == a, o.w1 == b, o.w2 == c, o.w3 == d
    stack(0)
{
    o.w0 := a
    o.w1 := b
    o.w2 := c
    o.w3 := d
}

fn step_helper(x: u64, c: Quad, steps: vartime u64 in 0..18, w: vartime u64 in 0..4) -> u64
    ensures result == wrap_call(x, c, steps, w)
    stack(0)
{
    let cv = c.w0
    var acc: u64 := x
    for i in 0..steps
        invariant rec_mix(x, cv, steps, w) == rec_mix(acc, cv, steps - i, w)
    {
        acc := acc +% cv +% 1
    }
    return acc +% cv +% w
}

extern "C" fn small_quad(out o: Quad, x: u64)
    ensures o.w0 == fixed_mix(x, 0),
            o.w1 == fixed_mix(x, 1),
            o.w2 == fixed_mix(x, 2),
            o.w3 == fixed_mix(x, 3)
    stack(128)
{
    frame var c: Quad
    set_quad(out c, 121665, 0, 0, 0)
    let t0 = step_helper(x, c, 17, 0)
    o.w0 := t0
    let t1 = step_helper(x, c, 17, 1)
    o.w1 := t1
    let t2 = step_helper(x, c, 17, 2)
    o.w2 := t2
    let t3 = step_helper(x, c, 17, 3)
    o.w3 := t3
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_same_quad_") as td:
            sp = os.path.join(td, "small_quad.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"small_quad_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="small_quad", target=arch, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))


if __name__ == "__main__":
    unittest.main()
