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
from by_hash import by_hash


TARGETS = ('x86_64', 'arm64')

CALLER = '''fn bump(n: u64 in 0..32) -> u64
    ensures result == n + 1
{
    return n + 1
}
extern "C" fn top(n: u64 in 0..32) -> u64
    ensures result == n + 2
    stack(128)
{
    let k = bump(n)
    return k + 1
}
'''

PACKED = '''extern "C" fn fill(out dst: [32]u8, base: u64 in 0..1000)
    ensures dst == le_bytes(8, [base + k for k in 0..4])
    stack(0)
{
    for i in 0..4
        invariant dst[0..i*8] == le_bytes(8, [base + j for j in 0..i])
    {
        dst.u64(i*8) := base + i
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
fn bump(n: u64 in 0..32) -> u64 in 0..33
    ensures result == more(n)
{
    return n + 1
}
extern "C" fn top(n: u64 in 0..32) -> u64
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
                    prefix = str(self.src.with_suffix('.partial'))
                    prove.write_records(prefix, prove.encode_proof_lines(p.lines + proof))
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
        body = '''extern "C" fn walk(n: vartime u64 in 0..10) -> u64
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
        src = self.source('''extern "C" fn count(n: vartime u64 in 0..100) -> u64
    ensures result == n
    stack(0)
{
    var i: vartime u64 := 0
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
                        .replace('invariant dst[0..i*8]', f'invariant {equalities}, dst[0..p]')
                        .replace('base + j for j in 0..i', 'base + k for k in 0..j')
                        .replace('var j:', 'var i: u64 := 0\n    var j:')
                        .replace('dst.u64(i*8) := base + i', 'dst.u64(p) := base + j\n        i := i + 1\n        j := j + 1'))
                self.pack(text, arch)

    def test_nonzero_load_displacement_does_not_suggest_wrapping(self):
        row = {'hl_src': 'let x = src[p + 1 + (i >> 1)]', 'asm': 'add x12, x11, x12'}
        hint = ode_tool._diagnostic_hint('need entail', 'arm64', info={'hl_meta': {'loops': []}},
                                         row=row, arith={'goals': ['src + p + v98 <= 2^64 - 2']})
        self.assertIn('buffer address', hint)
        self.assertNotIn('+%', hint)

    def test_diagnostic_keeps_the_location_and_allows_a_missing_instruction(self):
        hint = ode_tool._diagnostic_hint('need spec\nreached 14 specification definition opens',
                                         'arm64', row={'asm': None})
        self.assertIn('unfolding limit', hint)
        folder = self.src.parent / 'm1__word'
        folder.mkdir()
        module = folder / 'words.ode'
        module.write_text('spec fn word(x: nat) -> nat { x }\n')
        path = folder / 'root.ode'
        text = '''use m = "words.ode"
extern "C" fn top(n: vartime u64) -> u64
    ensures result == n
    stack(0)
{
    for i in 0..n invariant [m.word(n) for k in 0..2] == [0 for k in 0..2] { }
    return n
}
'''
        text = by_hash(folder, text)
        path.write_text(text)
        with self.assertRaises(ode_unified.UnifiedErr) as caught:
            ode_unified.parse_unified(text, str(path), target='arm64')
        self.assertIn(str(path), str(caught.exception))
        self.assertIn('m.word(n)', str(caught.exception))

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

    def test_limit_reports_the_question_without_claiming_a_cause(self):
        questions = ['need below\nfs 0 79:1\ngs -1 79:1', 'need same\ngs -1 79:1',
                     'need spec\no 16\nm goal value step 0', 'need held\nc 0\nwanted step([0 79:1])']
        for question in questions:
            text, _ = ode_tool.format_source_diagnostic({}, None, 'walk', question + '\nobligation loop-entry maintains idx=0',
                                                        search_limited=True)
            self.assertIn('sampled site: loop-entry', text)
            for claim in ('hint:', 'failed on', 'goal to show', 'cannot show:', 'unfolding depth limit'):
                self.assertNotIn(claim, text)
        ordinary, _ = ode_tool.format_source_diagnostic({}, None, 'walk', questions[2])
        self.assertIn('specification goal to show', ordinary)
        self.assertNotIn('unfolding depth limit', ordinary)

    def test_byte_call_names_failed_input_and_extent(self):
        src = '''record Pair { a: u64, b: u64, }
fn copy(out dst: Pair, src: Pair)
    ensures dst.a == src.a, dst.b == src.b
{
    dst.a := src.a
    dst.b := src.b
}
extern "C" fn top(out dst: Pair, x: u64, y: u64)
    ensures dst.a == x, dst.b == y
    stack(256)
{
    var tmp: Pair
    tmp.a := x
    tmp.b := y
    copy(dst, tmp)
}
'''
        for arch in TARGETS:
            with self.assertRaises(ode_audit.PackProofError) as caught:
                self.pack(src, arch)
            exc = caught.exception
            text, _ = ode_tool.format_source_diagnostic({exc.fn_sym: exc.info}, exc.pc, exc.fn_sym,
                                                        exc.reason, target=arch, spec_text=exc.spec_text)
            self.assertIn('argument 2 (`src`) of `copy`: 16 bytes', text)
            self.assertIn('cannot recover every 4-byte word', text)
            self.assertIn('first missing word at byte offset 4', text)
            self.assertNotIn('argument 1', text)
            self.assertNotIn('do NOT establish', text)

            # Both halves of a constant are known, so the gap moves to the
            # high half of the second field. The offset is relative to tmp.
            first = src.replace('tmp.a := x', 'tmp.a := 0').replace('dst.a == x', 'dst.a == 0')
            with self.assertRaises(ode_audit.PackProofError) as caught:
                self.pack(first, arch)
            self.assertIn('first missing word at byte offset 12', caught.exception.reason)

            # Both input cells now pass. The caller has the output words,
            # but the byte proof cannot use them as a range at return.
            both = first.replace('tmp.b := y', 'tmp.b := 0').replace('dst.b == y', 'dst.b == 0')
            with self.assertRaises(ode_audit.PackProofError) as caught:
                self.pack(both, arch)
            reason = caught.exception.reason
            self.assertIn('word terms cover this element', reason)
            self.assertIn('offset 0, width 8, phase ensures-return', reason)
            self.assertNotIn('not known written', reason)
            with self.assertRaises(ode_audit.PackProofError) as caught:
                self.pack(both.replace('    copy(dst, tmp)', ''), arch)
            # Without the copy a concrete execution refutes the output.
            self.assertTrue(caught.exception.reason.startswith('refused with a proof:'))
            self.assertIn('output `dst[0]` disagrees', caught.exception.reason)
            self.assertNotIn('word terms cover', caught.exception.reason)

    def test_suffix_equality_rejected_at_clause_not_at_the_prefix(self):
        bad = PACKED.replace('for j in 0..i])', 'for j in 0..i]),\n            [j for j in i..4] == [base + j for j in i..4]')
        for arch in TARGETS:
            with self.assertRaises(ode_unified.UnifiedErr) as caught:
                ode_unified.parse_unified(bad, '<suffix>', target=arch)
            self.assertIn('line 7: list equality in a scalar invariant', str(caught.exception))
            self.assertIn('remaining suffix', str(caught.exception))
            with self.assertRaisesRegex(ode_unified.UnifiedErr, 'one index range'):
                ode_unified.parse_unified(PACKED.replace('0..4])', '0..4, z in 0..2])'), '<range>', target=arch)

    def test_call_matching_does_not_retry_deep_elimination(self):
        solver = prove.Prover('sample.statement', ['for test'], 'sample.proof')
        solver.ask = lambda proof: 'need same\nfs 0 1:1\ngs -1 1:1\n'
        with patch.object(prove, 'refutation', wraps=prove.refutation) as attempts:
            self.assertEqual(list(solver._iter_held_matches([], [0, 1])), [])
        self.assertEqual([a.kwargs['quick'] for a in attempts.call_args_list], [True, True])


if __name__ == '__main__':
    unittest.main()
