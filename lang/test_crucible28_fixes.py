"""Causal checks of the actual questions displayed in the repair experiment."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_tool
import ode_unified
import ode_audit
import prove
from by_hash import by_hash


class TestRepairReports(unittest.TestCase):
    def test_below_is_a_two_way_question_everywhere(self):
        for arch, reg in [('arm64', 'x0'), ('x86_64', 'rax')]:
            for row, want in [('-8 0:1', f'{reg} < 8 or {reg} >= 8?'),
                              ('0 0:-1', f'{reg} > 0 or {reg} <= 0?'),
                              ('-1', '-1 < 0 or -1 >= 0?')]:
                question = 'need below\ngs ' + row
                text, data = ode_tool.format_source_diagnostic({}, None, 'f', question, target=arch)
                self.assertEqual(data['goals'], [want])
                self.assertIn(want, text)
                self.assertNotIn('cannot show', text)
                also = ode_tool.format_also_proof_failures([dict(fn_sym='f', reason=question)], arch)
                self.assertIn(want, also)
                self.assertNotIn('cannot show', also)
                limited, _ = ode_tool.format_source_diagnostic({}, None, 'f', question +
                    '\nobligation loop-entry maintains idx=7 run=dst offset=0', target=arch, search_limited=True)
                self.assertIn('sampled site: loop-entry maintains idx=7 run=dst offset=0', limited)
                self.assertIn('comparison at this step: ' + want, limited)
                self.assertNotIn('hint:', limited)
                fact, _ = ode_tool.format_source_diagnostic({}, None, 'f', 'need entail\ngs ' + row, target=arch)
                self.assertIn('cannot show:', fact)
                self.assertNotIn('which case:', fact)

    def test_replay_preserves_spec_call_arguments(self):
        src = '''spec fn plus(n: nat) -> nat { n + 1 }
extern "C" fn result_of(n: u64 in 0..32) -> u64
    ensures result == plus(n)
    stack(0)
{
    return n + 1
}
'''
        ask = prove.Prover.ask
        for arch in ('arm64', 'x86_64'):
            with tempfile.TemporaryDirectory() as td:
                path = Path(td) / 'input.ode'
                path.write_text(src)
                seen = []
                def observe(p, proof):
                    reply = ask(p, proof)
                    if not seen and reply.startswith('need spec'):
                        self.assertNotIn('equation ', reply)
                        tmp = str(path.with_suffix('.partial'))
                        prove.write_records(tmp, p.lines + proof)
                        _, name, raw = prove.locate(p.statement, tmp, only_fn='result_of')
                        self.assertEqual(name, 'result_of')
                        spec = ode_tool.parse_spec_need(raw, arch, contract={'args': [('n', 'number')]})
                        seen.append(spec['goal'])
                    return reply
                with patch.dict(os.environ, ODE_PROOF_CACHE='0'), patch.object(prove.Prover, 'ask', observe):
                    result = ode_tool.run_check(str(path), target=arch)
                self.assertEqual(result['verdict'], 'shown', result.get('diagnostic'))
                self.assertTrue(seen)
                self.assertIn('plus(n) == n + 1', seen[0])
                self.assertEqual(ode_audit.pack_verified(str(path), str(path.with_suffix('.o')),
                    target=arch, c_abi=True, verifier='both')['verdict'], 'shown')

    def test_flag_diagnostic_is_at_the_source_clause(self):
        for arch in ('arm64', 'x86_64'):
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                (root/'helper.ode').write_text('spec fn flag(n: nat) -> nat { n }\n')
                src = '''use spec = "helper.ode"
extern "C" fn f(n: vartime u64 in 0..2) -> u64
    ensures result == n
    stack(0)
{
    for i in 0..n
        invariant [spec.flag(n) for k in 0..2] == [0 for k in 0..2]
    { }
    return n
}
'''
                path = root/'input.ode'
                src = by_hash(root, src)
                path.write_text(src)
                with self.assertRaises(ode_unified.UnifiedErr) as err:
                    ode_unified.parse_unified(src, str(path), target=arch)
                self.assertIn('line 7:', str(err.exception))
                self.assertIn('spec.flag(n)', str(err.exception))
                self.assertNotIn('m1__', str(err.exception))

    def test_implication_example_names_the_conditional_fact(self):
        example = '''spec fn agree(p: nat, x: nat, y: nat) -> nat { if p == 1 { x } else { y } }
extern "C" fn flag(p: vartime u64 in 0..2, x: u64) -> u64
    ensures result == x
    stack(0)
{
    var y: u64 := 0
    if p == 1 { y := x }
    join invariant agree(p, x, y) == y
    return x
}
'''
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'flag.ode'
            path.write_text(example)
            for arch in ('x86_64', 'arm64'):
                self.assertEqual(ode_audit.pack_verified(str(path), str(path.with_suffix('.o')),
                    target=arch, c_abi=True, verifier='both')['verdict'], 'shown')
                bad = example.replace('agree(p, x, y) == y', 'p == 1 ==> x == y')
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'invariant agree'):
                    ode_unified.parse_unified(bad, str(path), target=arch)

    def test_input_hint_does_not_prescribe_replacing_the_algorithm(self):
        reason = 'a called function is given a run of bytes that is no part of a run of bytes this function was given'
        hint = ode_tool._diagnostic_hint(reason, 'arm64')
        self.assertIn('producer', hint)
        self.assertNotIn('pass the scalars', hint)


if __name__ == '__main__':
    unittest.main()
