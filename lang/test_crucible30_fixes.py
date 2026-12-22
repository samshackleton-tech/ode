"""Check private caller context, block-local types, and proof reports on both targets."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_audit
import ode_tool
import ode_unified


TARGETS = ('arm64', 'x86_64')


class TestWorkshopFindings(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / 'sample.ode'

    def pack(self, src, arch):
        self.path.write_text(src)
        return ode_audit.pack_verified(str(self.path), str(self.path.with_suffix('.o')),
                                       fn_name='entry', target=arch, c_abi=True, verifier='both')

    def same_lowering(self, source, renamed, arch):
        code = []
        for text in (source, renamed):
            self.path.write_text(text)
            _, compiled = ode_tool.compile_source(str(self.path), ['entry'], target=arch)
            code.append([item['elf'] for item in compiled])
        self.assertEqual(code[0], code[1])

    def test_a_later_layout_cannot_change_a_local_field_offset(self):
        # The two fields have the same spelling but different offsets.
        src = '''record A { l0: u64, other: u64, }
record B { other: u64, l0: u64, }
fn fill_a(out o: A) ensures o.l0 == 11, o.other == 17 {
    o.l0 := 11
    o.other := 17
}
fn fill_b(out o: B) ensures o.l0 == 11, o.other == 17 {
    o.other := 17
    o.l0 := 11
}
extern "C" fn entry(flag: vartime u64) -> u64 ensures result == 11 stack(128) {
    if flag == 0 {
        var r: A
        fill_a(out r)
        return r.l0
    }
    var r: B
    fill_b(out r)
    return r.l0
}
'''
        for arch in TARGETS:
            head, tail = src.split('    var r: B')
            self.same_lowering(src, head + '    var t: B' + tail.replace('out r', 'out t').replace('r.l0', 't.l0'), arch)
            # A separate proof boundary: the constant 11 is held as a call
            # value, not an arithmetic fact at the caller's scalar return.
            with self.assertRaises(ode_audit.PackProofError) as gap:
                self.pack(src, arch)
            self.assertIn('obligation returns', gap.exception.reason)
            self.assertIn('call __ode2_elem_fill_a', gap.exception.reason)
            bounded = src.replace('l0: u64', 'l0: u64 in 0..1').replace('11', '0')
            self.assertEqual(self.pack(bounded, arch)['verdict'], 'shown')
            with self.assertRaises(ode_audit.PackProofError) as caught:
                self.pack(src.replace('return r.l0', 'return r.other', 1), arch)
            self.assertIn('refused with a proof', caught.exception.reason)

    def test_field_assignment_after_a_call_in_a_loop(self):
        src = '''record Limbs { l0: u64, }
record Other { x: u64, }
fn advance(out o: Limbs) ensures o.l0 == 7 {
    o.l0 := 7
}
extern "C" fn entry(n: vartime u64 in 0..9) -> u64 ensures result == 7 stack(128) {
    var v: u64 := 7
    for i in 0..n invariant v == 7 {
        var r: Limbs
        advance(out r)
        v := r.l0
    }
    var r: Other
    r.x := v
    return r.x
}
'''
        for arch in TARGETS:
            self.same_lowering(src, src.replace('var r: Other', 'var z: Other').replace('r.x', 'z.x'), arch)
            with self.assertRaises(ode_audit.PackProofError) as gap:
                self.pack(src, arch)
            self.assertIn('obligation loop-back-edge', gap.exception.reason)
            bounded = src.replace('l0: u64', 'l0: u64 in 0..1').replace('7', '0')
            self.assertEqual(self.pack(bounded, arch)['verdict'], 'shown')
            with self.assertRaisesRegex(ode_unified.UnifiedErr, 'r.bad'):
                self.pack(src.replace('r.l0', 'r.bad'), arch)

    def test_helper_selection_excludes_other_drafts_but_never_its_callees(self):
        src = '''fn leaf(x: u64) -> u64 ensures result == x { return x }
fn use_leaf(x: u64) -> u64 ensures result == x { return leaf(x) }
fn draft(a: u64,b: u64,c: u64,d: u64,e: u64,f: u64,g: u64,h: u64,i: u64) -> u64
    ensures result == i { return i }
'''
        self.path.write_text(src)
        for arch in TARGETS:
            result = ode_tool.run_check(str(self.path), ['use_leaf'], target=arch, as_helper=True, verifier='both')
            self.assertEqual(set(result['functions']), {'use_leaf','leaf'})
            self.assertEqual(result['verdict'], 'shown')
            self.assertEqual(set(result['verifiers']), {'odeverify','verify2'})
            with self.assertRaisesRegex(ode_unified.UnifiedErr, '9 ABI register arguments'):
                ode_tool.run_check(str(self.path), ['draft'], target=arch, verifier='both')
            # Selecting the same nine-argument function as an Ode helper is legal.
            private = ode_tool.run_check(str(self.path), ['draft'], target=arch, as_helper=True, verifier='both')
            self.assertEqual(private['verdict'], 'shown')
            with patch.object(ode_audit, '_find_verify2', return_value=[sys.executable, '-c', 'raise SystemExit(1)']):
                mismatch = ode_tool.run_check(str(self.path), ['use_leaf'], target=arch, as_helper=True, verifier='both')
            self.assertNotEqual(mismatch['verdict'], 'shown')
            self.assertIn('disagree', mismatch['diagnostic'])

    def test_search_summary_is_only_a_projection(self):
        self.path.write_text('''extern "C" fn entry(x: vartime u64) -> u64 ensures result == x stack(0) {
    if x == 0 { return 0 }
    return x
}
''')
        for target in TARGETS:
            cmd = [sys.executable, '-B', ode_tool.__file__, 'pack', str(self.path), '--json', '--fn', 'entry',
                   '--verifier', 'both', '--c-abi', '--target', target, '--out', str(self.path.with_suffix('.o'))]
            seen = []
            with patch.dict('os.environ', ODE_PROOF_CACHE='0'):
                for flag in ('--show-search', '--search-summary'):
                    result = json.loads(subprocess.check_output(cmd + [flag]))
                    attempt = next(iter(result['search'].values()))['attempts'][0]
                    self.assertEqual('events' in attempt, flag == '--show-search')
                    seen.append((result['binary_b32'], attempt['queries'], attempt['solver_units']))
            self.assertEqual(seen[0],seen[1])

    def test_ranges_layout_and_parser(self):
        for target in TARGETS:
            reason = 'need entail\ngs 0 69:1 89:1 46:-1\nobligation instruction prefix pc=7 run=0 boundary=0 46:1'
            report, _ = ode_tool.format_source_diagnostic({}, 7, 'put', reason, target=target)
            self.assertIn('start at or after byte offset v46', report)
            self.assertIn('v69 + v89 >= v46', report)
            self.assertNotIn('off-by-one', report)
            hint = ode_tool._diagnostic_hint('a list written out where a number or a use of a definition is expected', target)
            self.assertNotIn('expects a named', hint)
            self.assertIn('scalar position', hint)
            for src, want in [('fn x()', 'body of `fn x`'), ('for i in 0..4 {}', 'outside a function body'),
                              ('}', 'no matching block')]:
                with self.assertRaisesRegex(ode_unified.UnifiedErr, want):
                    ode_unified.parse_unified(src, '<test>', target=target)


if __name__ == "__main__":
    unittest.main()
