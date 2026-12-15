"""Does the cOder see the same program and proof obligations as the tools?"""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_tool
import ode_audit
import ode_unified
import prove
import refute_conc


TARGETS = ('x86_64', 'arm64')

CALLER = '''fn bump(n: u64<0..32>) -> u64
    ensures result == n + 1
{
    return n + 1
}
extern "C" fn top(n: u64<0..32>) -> u64
    ensures result == n + 2
    stack(128)
{
    let k = bump(n)
    return k + 1
}
'''

PACKED = '''extern "C" fn fill(out: &out [u8; 32], base: u64<0..1000>)
    ensures out == le_bytes(8, [base + k for k in 0..4])
    stack(0)
{
    for i in 0..4
        invariant out[0..i*8] == le_bytes(8, [base + j for j in 0..i])
    {
        out.u64(i*8) := base + i
    }
}
'''


class TestCoderFeedback(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.src = Path(folder.name) / 'sample.ode'

    def source(self, text):
        self.src.write_text(text, encoding='utf-8')
        return str(self.src)

    def pack(self, text, arch):
        result = ode_audit.pack_verified(self.source(text), str(self.src.with_suffix('.o')),
                                         target=arch, c_abi=True, verifier='both')
        self.assertEqual(result['verdict'], 'shown')

    def test_missing_direct_and_tail_callees_prevent_simulation(self):
        for arch, call, tail in [('arm64', '.bl', '.b'), ('x86_64', '.call', '.jmp')]:
            rows = {'top': [(0, 4, call + ' inner')],
                    'inner': [(0, 4, tail + ' 0x8'), (4, 8, tail + ' lib.work')]}
            self.assertEqual(refute_conc._missing_callees(rows, 'top'), ['lib.work'])
            rows['inner'] = [(0, 4, tail + ' top')]
            self.assertEqual(refute_conc._missing_callees(rows, 'top'), [])
            for path in (CALLER, CALLER.replace('let k = bump(n)\n    return k + 1', 'return bump(n)').replace('n + 2', 'n + 1')):
                src = self.source(path)
                checked = ode_tool.run_check(src, ['top'], target=arch)
                self.assertEqual(checked['verdict'], 'shown', checked.get('diagnostic'))
                self.assertEqual(checked['top_symbol'], 'top')
                self.assertEqual(set(checked['functions']), {'top', 'bump'})
                _, probes = ode_tool.run_refute(src, ['top'], target=arch)
                self.assertEqual(list(probes), ['top'])
                self.assertEqual(probes['top']['status'], 'not refuted')
                self.assertGreater(probes['top']['cases_run'], 0)

    def test_real_helper_error_before_proof_search(self):
        # The entry ignores the result. Only probing the helper can find the bug.
        wrong = CALLER.replace('return n + 1', 'return n').replace('return k + 1', 'return n + 2')
        for arch in TARGETS:
            with patch.object(prove, 'prove', side_effect=AssertionError('proof search started before the probe')):
                with self.assertRaises(ode_audit.PackProofError) as err:
                    self.pack(wrong, arch)
            self.assertEqual(err.exception.fn_sym, 'bump')
            self.assertIn('input:', err.exception.extra_note)
            self.assertIn('expected:', err.exception.extra_note)
            self.assertIn('actual:', err.exception.extra_note)

    def test_replay_names_both_sides_of_a_held_call(self):
        body = '''spec fn more(n: nat) -> nat { n + 1 }
spec fn twice(n: nat) -> nat { more(n) + more(n + 1) }
fn bump(n: u64<0..32>) -> u64<0..33>
    ensures result == more(n)
{
    return n + 1
}
extern "C" fn top(n: u64<0..32>) -> u64
    ensures result == twice(n)
    stack(128)
{
    let k = bump(n)
    return k + k + 1
}
'''
        ask = prove.Prover.ask
        for arch in TARGETS:
            reports = []

            def observe(p, proof):
                answer = ask(p, proof)
                if answer.startswith('need held') and not reports:
                    self.assertNotIn('wanted ', answer)  # not on the search path
                    prefix = str(self.src.with_suffix('.partial'))
                    prove.write_records(prefix, p.lines + proof)
                    _, fn, why = prove.locate(p.statement, prefix, only_fn='top')
                    self.assertEqual(fn, 'top')
                    text, _ = ode_tool.format_source_diagnostic({}, None, fn, why, target=arch,
                                                                contract={'args': [('n', 'number')]})
                    reports.append(text)
                return answer

            with patch.object(prove.Prover, 'ask', observe), patch.dict(os.environ, ODE_PROOF_CACHE='0'):
                result = ode_tool.run_check(self.source(body), ['top'], target=arch)
            self.assertEqual(result['verdict'], 'shown', result.get('diagnostic'))
            self.assertTrue(reports)
            self.assertIn('need held: more(n + 1)', reports[0])
            self.assertIn('held 0: more(n) = v', reports[0])
            self.pack(body, arch)

    def test_place_scope_follows_instructions_not_adjacent_lines(self):
        body = '''extern "C" fn walk(n: trace u64<0..10>) -> u64
    ensures result == 0
    stack(0)
{
    var x: u64 := 0
    if n == 0 { return 0 }
    for i in 0..n
        invariant x <= 100
    {
        x := x + 1
        if n > 1 {
            join invariant x <= 101
            x := x + 2
        } else {
            x := x + 3
        }
    }
    return x
}
'''
        for arch in TARGETS:
            _, (info,) = ode_tool.compile_source(self.source(body), ['walk'], target=arch)
            def at(src):
                row = next(r for r in info['line_map'] if r.get('hl_src', '').strip() == src)
                return ode_tool.format_source_diagnostic({'walk': info}, row['pc'], 'walk',
                                                          'need entail\ngs -1', target=arch)[0]
            loop = at('x := x + 1')
            self.assertIn('lowered clauses at for', loop)
            self.assertIn('inherited:', loop)
            self.assertIn('invariant: x <= 100', loop)
            self.assertIn('loop bound:', loop)
            self.assertIn('lowered clauses at join', at('x := x + 2'))
            self.assertNotIn('lowered clauses at join', at('x := x + 3'))
            self.assertNotIn('lowered clauses at', at('return x'))

    def test_absorbed_join_is_not_the_site_after_the_loop(self):
        src = self.source('''extern "C" fn count(n: trace u64<0..100>) -> u64
    ensures result == n
    stack(0)
{
    var i: trace u64 := 0
    join invariant i <= n
    while i < n
        invariant i <= n
        decreases n - i
    {
        i := i + 1
    }
    return i
}
''')
        for arch in TARGETS:
            _, (info,) = ode_tool.compile_source(src, ['count'], target=arch)
            self.assertEqual(info['hl_meta']['joins'], [])
            self.assertIsNone(ode_tool._place_context(info, info['line_map'][-1]))
            self.pack(Path(src).read_text(), arch)

    def test_packed_prefix_uses_element_count_and_captures_let(self):
        saved = (PACKED.replace('for i in 0..4', 'let start = base & 255\n    for i in 0..4')
                 .replace('[base + k', '[base % 256 + k').replace('[base + j', '[start + j')
                 .replace(':= base + i', ':= start + i'))
        for arch in TARGETS:
            self.pack(PACKED, arch)
            self.pack(saved, arch)
            self.pack(PACKED.replace('base', '__i'), arch)
            self.pack(PACKED.replace('0..i])', '0..4])[0..i*8]'), arch)
            for bad in (PACKED.replace('0..i])', '0..i*8])'), PACKED.replace('0..i*8]', '0..i]'),
                        PACKED.replace('0..i])', '1..i])'), PACKED.replace('0..i])', '0..1])[0..i*8]'),
                        PACKED.replace('0..i])', '0..4])[0..]')):
                with self.assertRaises(ode_unified.UnifiedErr):
                    ode_unified.parse_unified(bad, '<bad prefix>', target=arch)

    def test_named_byte_count_uses_the_stated_element_count_in_either_order(self):
        for arch in TARGETS:
            for equalities in ('p == i*8, p == j*8', 'p == j*8, p == i*8'):
                text = (PACKED.replace('for i in 0..4', 'var j: u64 := 0\n    for p in 0..32 step 8')
                        .replace('invariant out[0..i*8]', f'invariant {equalities}, out[0..p]')
                        .replace('base + j for j in 0..i', 'base + k for k in 0..j')
                        .replace('var j:', 'var i: u64 := 0\n    var j:')
                        .replace('out.u64(i*8) := base + i', 'out.u64(p) := base + j\n        i := i + 1\n        j := j + 1'))
                self.pack(text, arch)

    def test_nonzero_load_displacement_does_not_suggest_wrapping(self):
        row = {'hl_src': 'let x = src[p + 1 + (i >> 1)]', 'asm': 'add x12, x11, x12'}
        hint = ode_tool._diagnostic_hint('need entail', 'arm64', info={'hl_meta': {'loops': []}},
                                         row=row, arith={'goals': ['src + p + v98 <= 2^64 - 2']})
        self.assertIn('buffer address', hint)
        self.assertNotIn('+%', hint)

    def test_limit_is_not_a_claim_about_the_selected_fact(self):
        question = 'need compare\nfs -8 79:1\nfs 8 79:-1\ngs -8 79:1\n'
        for arch in TARGETS:
            report, _ = ode_tool.format_source_diagnostic({}, None, 'ladder', question, target=arch,
                                                            search_limited=True)
            self.assertIn('Search limit reached', report)
            self.assertIn('comparison at this step:', report)
            self.assertIn('8..8', report)
            self.assertNotIn('cannot decide', report)
            self.assertNotIn('add the missing', report)

    def test_call_matching_does_not_retry_deep_elimination(self):
        solver = prove.Prover('sample.statement', ['for test'], 'sample.proof')
        solver.ask = lambda proof: 'need same\nfs 0 1:1\ngs -1 1:1\n'
        with patch.object(prove, 'refutation', wraps=prove.refutation) as attempts:
            self.assertEqual(list(solver._iter_held_matches([], [0, 1])), [])
        self.assertEqual([a.kwargs['quick'] for a in attempts.call_args_list], [True, True])


if __name__ == '__main__':
    unittest.main()
