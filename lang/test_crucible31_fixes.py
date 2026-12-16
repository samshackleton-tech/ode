"""Preflight regressions for simultaneous editing and helper studies."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_audit
import ode_tool
import ode_unified
import prove


class Preflight(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.src = Path(folder.name) / 'example.ode'

    def test_initializer_reads_outer_field(self):
        src = '''struct Pair { first: u64, second: u64, }
extern "C" fn entry(x: u64) -> u64 ensures result == x stack(0) {
    var s: Pair
    s.first := x
    {
        var s: u64 := s.first
        return s
    }
}
'''
        for arch in ('arm64', 'x86_64'):
            with self.subTest(arch=arch):
                outputs = []
                for source in (src, src.replace('var s: u64', 'var t: u64').replace('return s', 'return t')):
                    self.src.write_text(source)
                    result = ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                        fn_name='entry', c_abi=True, verifier='both', target=arch)
                    self.assertEqual(result['verdict'], 'shown')
                    outputs.append(result['binary_b32'])
                self.assertEqual(*outputs)

    def test_inner_type_cannot_justify_its_initializer(self):
        for arch in ('arm64', 'x86_64'):
            for stmt in ('let v: u8 = v', 'var v: u8 := v'):
                src = ('fn entry(x: u64) -> u64 ensures result == x {\n    var v: u64 := x\n'
                       '    {\n        ' + stmt + '\n        return v\n    }\n}\n')
                with self.subTest(stmt=stmt, arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'silently narrow'):
                    ode_unified.parse_unified(src, 'example.ode', target=arch)

    def test_same_private_selection_for_check_assembly_and_probe(self):
        # 9 scalar slots exceed both C limits. A second, independent draft
        # exceeds even the private convention and must not block the first.
        args = ','.join('p%d: u64' % k for k in range(9))
        other = ','.join('p%d: u64' % k for k in range(30))
        self.src.write_text('fn take(' + args + ') -> u64 ensures result == p8 { return p8 }\n'
                            'fn draft(' + other + ') -> u64 ensures result == p0 { return p0 }\n')
        for arch in ('arm64', 'x86_64'):
            for op, extra in [('check', ['--verifier', 'both']), ('advise', ['--asm']), ('refute', [])]:
                args = [sys.executable, '-B', ode_tool.__file__, op, str(self.src), '--fn', 'take',
                        '--target', arch, '--json', '--as-helper', *extra]
                with self.subTest(op=op, arch=arch):
                    r = subprocess.run(args, capture_output=True, text=True)
                    self.assertEqual(r.returncode, 0, r.stderr + r.stdout[:500])
                    row = json.loads(r.stdout)
                    if op == 'advise':
                        self.assertIn('take', row['asm_text'])
                    elif op == 'refute':
                        self.assertEqual(list(row['results']), ['take'])
                    else:
                        self.assertEqual(row['functions'], ['take'])
                        self.assertEqual(row['verdict'], 'shown')

    def test_check_reports_all_verifier_results_and_scope(self):
        self.src.write_text('extern "C" fn entry(x: u64) -> u64 ensures result == x { return x }\n')
        original, discover = subprocess.run, prove.prove
        for arch in ('arm64', 'x86_64'):
            for lean_ok in (True, False):
                ready = False
                def produce(*args, **kw):
                    nonlocal ready
                    numbers = discover(*args, **kw)
                    ready = True
                    return numbers
                def run(argv, **kw):
                    if ready and argv[0] in (prove.EXE, 'twin'):
                        ok = argv[0] == prove.EXE and lean_ok
                        return subprocess.CompletedProcess(argv, 0 if ok else 1,
                            'shown' if ok else 'twin detail' if argv[0] == 'twin' else 'lean detail', '')
                    return original(argv, **kw)
                with self.subTest(arch=arch, lean=lean_ok), patch.object(ode_audit, '_find_verify2', return_value=['twin']), \
                     patch.object(prove, 'prove', side_effect=produce), patch.object(subprocess, 'run', side_effect=run), \
                     patch.object(prove, 'locate', return_value=(None,None,'')):
                    result = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertNotEqual(result['verdict'], 'shown')
                    self.assertEqual(result['stop_cause'], 'verifier_disagreement' if lean_ok else 'evidence_rejected')
                    self.assertEqual(result['verifiers']['odeverify']['ok'], lean_ok)
                    self.assertFalse(result['verifiers']['verify2']['ok'])
                    for key in ('compile_s', 'prove_s', 'verify_s'):
                        self.assertGreaterEqual(result[key], 0)
                    self.assertNotIn('helper proof', result['diagnostic'])
                    if not lean_ok:
                        self.assertIn('lean detail', result['diagnostic'])

    def test_selected_target_is_order_independent(self):
        for arch in ('arm64', 'x86_64'):
            self.src.write_text('fn f(x:u64) -> u64 ensures result == x { return x }\n'
                                'fn g(x:u64) -> u64 ensures result == x { for ' + arch + ' { return x } }\n')
            for names in (['g', 'f'], ['f', 'g']):
                chosen, infos = ode_tool.compile_source(str(self.src), names)
                self.assertEqual(chosen, arch)
                self.assertEqual([v['name'] for v in infos], names)
            with self.assertRaisesRegex(ode_unified.UnifiedErr, 'no implementation'):
                ode_tool.compile_source(str(self.src), ['g'], target='arm64' if arch == 'x86_64' else 'x86_64')

    def test_counts_do_not_build_query_text(self):
        counts = prove.SearchCounts.Attempts()
        session = prove.SearchAttempt(counts)
        # Neither proof nor reply should be inspected in count-only mode.
        session.answer(None, 1, None, 5)
        self.assertIsNone(session.events)
        self.assertEqual(session.queries, 1)

    def test_boundary_is_context_not_a_guess_about_the_goal(self):
        for arch in ('arm64','x86_64'):
            raw = 'need entail\ngs 0 4:1 5:-1\nobligation instruction prefix pc=7 run=0 boundary=0 46:1'
            msg, _ = ode_tool.format_source_diagnostic({}, 7, 'take', raw, target=arch)
            self.assertIn('context: active output prefix', msg)
            self.assertIn('cannot show:', msg)


if __name__ == '__main__':
    unittest.main()
