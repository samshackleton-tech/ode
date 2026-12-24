"""The displayed request should say what the verifier asks, not guess an edit."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import delivered
import ode_tool as tool


class TestProofQuestions(unittest.TestCase):
    def test_source_rejections_distinguish_constant_from_relative_bounds(self):
        import ode_unified
        field = '''record Header { block: u64, }
fn header(out dst: Header, s: []u8)
    ensures dst.block == 0, dst.block <= s.len
    stack(0)
{
    dst.block := 0
}
'''
        result = '''fn left_w(x: u64) -> u64
    ensures result == x, result <= x * 2048
    stack(0)
{
    return x
}
'''
        nested = '''fn sym_of(x: u64) -> u64 ensures result == x stack(0) { return x }
fn write(out dst: [1]u8) ensures dst == [0] stack(32) {
    dst[0] := u8(sym_of(0))
}
'''
        for target in ('arm64', 'x86_64'):
            for source, expected in [(field, 'upper bound for `dst.block` must be a compile-time integer'),
                                     (nested, 'let t = sym_of(')]:
                with self.subTest(target=target, expected=expected):
                    with tempfile.TemporaryDirectory() as td:
                        path = Path(td) / 'check.ode'
                        path.write_text(source)
                        with self.assertRaises(ode_unified.UnifiedErr) as caught:
                            tool.compile_source(str(path), target=target)
                    self.assertIn(expected, str(caught.exception))
            ode_unified.parse_unified(field.replace('<= s.len', '<= 255'), '<bounds>', target=target)
            # Two scalars may be related: this one holds for every x, and the other does not.
            for said, shown in (('result <= x * 2048', True), ('result * 2048 <= x', False)):
                with self.subTest(target=target, said=said), tempfile.TemporaryDirectory() as td:
                    path = Path(td) / 'check.ode'
                    path.write_text(result.replace('result <= x * 2048', said))
                    self.assertEqual(tool.run_check(str(path), target=target, verifier='both')['verdict'] == 'shown', shown)

    def test_loop_can_overwrite_a_dropped_local_run(self):
        import ode_audit
        src = '''record Box { a: u64, }
fn set_box(out dst: Box, a: u64)
    ensures dst.a == a
{
    dst.a := a
}
extern "C" fn change(n: vartime u64 in 0..9) -> u64
    ensures result == n
    stack(128)
{
    var b: Box
    set_box(out b,0)
    for i in 0..n
        invariant i <= n
    {
        set_box(out b,i)
    }
    return n
}
'''
        for target in ('arm64', 'x86_64'):
            with tempfile.TemporaryDirectory() as td:
                p = Path(td) / 'change.ode'
                out = str(p.with_suffix('.o'))
                p.write_text(src)
                result = ode_audit.pack_verified(str(p), out, target=target, c_abi=True, verifier='both')
                self.assertEqual(result['verdict'], 'shown')
                self.assertIn(b'drop_slot', delivered.proof_of(out))
                p.write_text(src.replace('return n', 'return b.a'))
                with self.assertRaises(ode_audit.PackProofError) as error:
                    ode_audit.pack_verified(str(p), out, target=target, c_abi=True, verifier='both')
                self.assertTrue(error.exception.reason.startswith('refused with a proof:'))

    def test_choices_are_not_failed_inequalities(self):
        for target, x in [('arm64', 'x0'), ('x86_64', 'rax')]:
            for reason, want in [
                ('need know\ngs -1 0:1\ngs 0 0:-1', ['candidate facts', x + ' >= 1', x + ' <= 0']),
                ('need branch', ['follow the path or prove it impossible']),
                ('need branch_neq\ngs -1 0:1', ['two possible signs', x + ' - 1 != 0']),
                ('need samebyte\ngs 42\ngs -1 0:1', [f'v42 if {x} - 1 == 0']),
                ('need shift\ngs 255 0:-1', ['exact shift', x + ' <= 255']),
            ]:
                with self.subTest(target=target, reason=reason):
                    short = tool.format_also_proof_failures([dict(fn_sym='f', reason=reason)], target)
                    for limited in (False, True):
                        report, parsed = tool.format_source_diagnostic({}, None, 'f', reason, target,
                                                                      search_limited=limited)
                        self.assertEqual('need ' + parsed['kind'], reason.splitlines()[0])
                        for text in (short, report):
                            for phrase in want:
                                self.assertIn(phrase, text)
                            for phrase in ('cannot show', 'not shown', '42 >= 0', 'path explosion', 'hint:'):
                                self.assertNotIn(phrase, text)
            for kind in ('entail', 'same'):
                report, _ = tool.format_source_diagnostic({}, None, 'f', 'need ' + kind + '\ngs 255 0:-1', target)
                self.assertIn('cannot show: ' + x + ' <= 255', report)

    def test_comparison_cases_respect_byte_endpoints(self):
        for target in ('arm64', 'x86_64'):
            for k, cases in [(0, ['==', '>']), (255, ['==', '<']), (17, ['==', '<', '>'])]:
                for row in (f'{-k} 41:1', f'{k} 41:-1'):
                    question = 'need compare\nfs 0 41:1\nfs 255 41:-1\ngs ' + row
                    report, data = tool.format_source_diagnostic({}, None, 'f', question, target)
                    short = tool.format_also_proof_failures([dict(fn_sym='f', reason=question)], target)
                    self.assertEqual(data['comparisons'][0]['cases'], cases)
                    want = ' or '.join(f'v41 (byte 0..255) {op} {k}' for op in cases) + '?'
                    self.assertIn(want, report)
                    self.assertIn(want, short)

    def test_range_cursors_and_equations_do_not_prescribe_a_rewrite(self):
        reason = ('refused: a place: where the written places begin is not known by a number from where '
                  'they began before (run out, prev=0 33:2, now=0 18:2)')
        report, _ = tool.format_source_diagnostic({}, None, 'weights', reason, 'x86_64')
        self.assertIn('previous cursor `2*v33`, current cursor `2*v18`', report)
        for target in ('arm64', 'x86_64'):
            text, _ = tool.format_source_diagnostic({'f': {'hl_meta': {'fn': 'f'}}}, None, 'f',
                'need spec\nequation product([0]) == step([1])', target)
            self.assertIn('product(0) == step(1)', text)
            self.assertNotIn('hint:', text)

    def test_operands_refer_to_entry_values_not_later_register_owners(self):
        for target, k, reg in [('arm64', 31, 'x4'), ('x86_64', 1, 'rcx')]:
            info = {'hl_meta': {'var_map': [('i', 'var', reg, '')]}}
            contract = {'calling': {'in': {'i': 'x0' if target == 'arm64' else 'rdi'}}, 'trace': ['i']}
            reason = f'need compare\nfs 0 {k}:1\ngs 0 {k}:1'
            text, data = tool.format_source_diagnostic({'f': info}, None, 'f', reason, target, contract)
            self.assertNotIn(reg + '(i)', text)
            self.assertIn('never add a machine branch', text)
            self.assertIn(f'{reg} == 0 or {reg} > 0?', text)
            self.assertEqual(data['goals'], [reg + ' versus 0'])
            self.assertEqual(data['comparisons'], [dict(left=reg, right='0', cases=['==', '>'])])
            reason = f'need below\ngs 3 {k}:-1 80:1'
            text, data = tool.format_source_diagnostic({'f': info}, None, 'f', reason, target, contract)
            self.assertEqual(data['goals'], [f'v80 + 3 < {reg} or v80 + 3 >= {reg}?'])
            self.assertIn(data['goals'][0], text)


if __name__ == "__main__":
    unittest.main()
