"""Replay the small registered programs. The proof choices come from the
experiment driver, not the program being tested (the proof view)."""
import contextlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proof_choice import EXPECTED, certificate, compile_object, direct, ode_canon, save, sources, statement
import ode_proof_view as view
from elf_fixture import put_proof
from proof_cases import check
from contract_evidence import pinned_parts, read


def example(folder, fn, arch):
    src = Path(folder) / (fn + '.ode')
    save(src, sources()[fn])
    cid = EXPECTED[fn]
    name = 'ode_' + cid
    obj = compile_object(src, arch, cid, fn)
    canonical = ode_canon.canonicalize_ode(sources()[fn], fn, target=arch)['canonical']
    spec = ode_canon.bind_symbol(canonical, name)
    st = src.with_suffix('.statement')
    save(st, '\n'.join(statement.statement(spec, [(str(obj), name)])) + '\n')
    items, _, _ = direct(st, name, 2 if fn == 'changed' else 1)
    pf = src.with_suffix('.proof')
    records = certificate(name, items)
    with obj.open('rb') as f:
        raw = f.read()
    with obj.open('wb') as f:
        f.write(view.ode_audit.append_elf_section(raw, '.ode.proof', records.encode()))
    # The statement-reader test takes just the raw records from this library.
    with pf.open('wb') as f:
        f.write(view.ode_audit.read_proof(obj))
    return obj, pf, cid


class TestCaseScope(unittest.TestCase):
    def test_experiment_pins_cover_every_byte(self):
        for arch in ('arm64', 'x86_64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                obj, _, cid = example(td, 'adjust', arch)
                data = read(obj)
                original, proof = pinned_parts(data)
                self.assertEqual(proof, view.ode_audit.read_proof(obj))
                unit = compile_object(obj.with_suffix('.ode'), arch, cid, 'adjust')
                self.assertEqual(original, read(unit))
                with self.assertRaises(AssertionError):
                    pinned_parts(data + b'!')

    def test_imported_evidence_requires_assertions(self):
        # A caller importing the lab API does not run its command-line guard.
        programs = {
            'object': 'check(obj, cid=cid)',
            'statement': 'check_records(st, pf, "ode_"+cid, "shown", None)',
        }
        for arch in ('arm64', 'x86_64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                obj, pf, cid = example(td, 'adjust', arch)
                files = [str(obj), str(pf), cid, str(pf.with_suffix('.statement'))]
                for kind, call in programs.items():
                    program = ('from contract_evidence import check, check_records; import sys; '
                               f'obj, pf, cid, st = sys.argv[1:]; {call}; print("accepted")')
                    # Only -E alone enables assertions in this environment.
                    env = dict(os.environ, PYTHONOPTIMIZE='1')
                    for options in ([], ['-E'], ['-E', '-O'], ['-E', '-OO']):
                        with self.subTest(kind=kind, options=options):
                            run = subprocess.run([sys.executable, *options, '-c', program, *files],
                                                 cwd=Path(__file__).parent, env=env, capture_output=True, text=True)
                            if options != ['-E']:
                                self.assertEqual(run.returncode, 1)
                                self.assertIn('requires Python assertions', run.stderr)
                                self.assertNotIn('accepted', run.stdout)
                            else:
                                self.assertEqual(run.returncode, 0, run.stderr)
                                self.assertEqual(run.stdout.strip(), 'accepted')

    def test_four_leaf_paths_and_the_mask_instruction(self):
        for arch, mask in [('arm64', 8), ('x86_64', 6)]:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                obj, pf, cid = example(td, 'changed', arch)
                # One arithmetic group in each leaf; in particular the
                # right half must name the *second* split on the same bit.
                for n, outer, inner, side in [(33, 1, 16, 1), (45, 1, 16, 2),
                                               (72, 2, 68, 1), (97, 2, 68, 2), (103, 2, 68, 2)]:
                    report = view.inspect(obj, expect=cid, line=n)
                    detail = report['detail']
                    self.assertEqual(detail['pc'], detail['prefix_pc'])
                    self.assertEqual([(a['line'], a['side']) for a in detail['case_path']],
                                     [(14, outer), (inner, side)])
                    self.assertFalse(report['functions'][0]['other_splits'])
                    if n == 33:
                        why = [r['reason'] for r in detail['derivation']]
                        self.assertTrue(all(s.startswith(f'after +{mask}  .and') for s in why[:2]), why)
                        self.assertEqual(why[2:5], ['split at line 14, case 1',
                                                    'split at line 16, case 1', 'negated goal'])
                    if n in (97, 103):
                        # The two inequalities proving equality use opposite
                        # input orders on the two machines.
                        source = {97: 14, 103: 68} if arch == 'arm64' else {97: 68, 103: 14}
                        self.assertEqual([r['reason'] for r in detail['derivation'][:3]],
                                         [f'split at line {source[n]}, case 2',
                                          'also an entry fact', 'negated goal'])

    def test_outline_indices_and_split_record_spacing(self):
        with tempfile.TemporaryDirectory() as td:
            obj, pf, cid = example(td, 'adjust', 'arm64')
            st = pf.with_suffix('.statement')
            for focus, error in [('bad', 'expects an item number'), ('9999', 'not an arithmetic item')]:
                run = subprocess.run([view.session.EXE, '--outline', 'ode_'+cid, focus,
                                      statement.table_for(str(st)), str(st), str(pf)],
                                     text=True, capture_output=True)
                self.assertIn(run.returncode, (1, 2))
                self.assertIn(error, run.stdout)
            text = view.ode_audit.read_proof(obj).decode()
            put_proof(obj, text.replace('t split\n', 't   split  \n').encode())
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                check(obj, cid)
            self.assertIn('1 splits, 2 leaves', out.getvalue())

    def test_case_ends_at_its_own_return(self):
        for arch in ('arm64', 'x86_64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                obj, pf, cid = example(td, 'either', arch)
                report = view.inspect(obj, expect=cid, line=63)
                first, second = report['functions'][0]['cases']
                self.assertNotEqual(first['pc'], second['pc'])
                self.assertEqual(first['arms'][1]['last'], 62)
                self.assertFalse(report['detail']['case_path'])
                later = view.inspect(obj, expect=cid, line=105)['detail']
                self.assertEqual([a['line'] for a in later['case_path']], [second['line']])
                self.assertEqual(later['pc'], second['pc'])


if __name__ == "__main__":
    unittest.main()
