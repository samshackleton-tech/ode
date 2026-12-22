"""The report of `ode pack --show-search`: it counts what the prover really asked and changes nothing.

    python3 lang/test_search_view.py
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / 'proof-core')]
import ode_audit
import prove
import session
from ode_tool import format_search

ADJUST = '''spec fn bump(x: nat, c: nat) -> nat {
    if c == 0 { x } else { x + 19 }
}
extern "C" fn adjust(x: u64 in 0..2251799813685248, c: u64 in 0..2) -> u64
    ensures result == bump(x, c)
    stack(0)
{
    return x + c * 19
}
'''
WRONG = ADJUST.replace('return x + c * 19', 'return x')


def pack(folder, search=None, text=ADJUST):
    (folder / 'p.ode').write_text(text)
    return ode_audit.pack_verified(str(folder / 'p.ode'), str(folder / 'p.o'), fn_name='adjust', c_abi=True,
                                   target='arm64', verifier='both', search=search)


def command(folder, *flags, text=ADJUST, **env):
    (folder / 'p.ode').write_text(text)
    run = subprocess.run([sys.executable, str(HERE / 'ode_tool.py'), 'pack', str(folder / 'p.ode'), '--target', 'arm64',
                          '--c-abi', '--verifier', 'both', '--out', str(folder / 'p.o'), '--json', *flags],
                         capture_output=True, text=True, env={**os.environ, 'ODE_PROOF_CACHE': '0', **env})
    return run.returncode, json.loads(run.stdout)


class SearchViewTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def test_the_report_counts_every_question_and_changes_nothing(self):
        ask, asked = session.Session.ask, []

        def counted(q, lines):
            asked.append(tuple(lines))
            return ask(q, lines)

        with patch.dict(os.environ, ODE_PROOF_CACHE='0'), patch.object(session.Session, 'ask', counted):
            pack(self.folder)
            plain, without = (self.folder / 'p.o').read_bytes(), list(asked)
            asked.clear()
            search = {}
            pack(self.folder, search)
        self.assertEqual((self.folder / 'p.o').read_bytes(), plain)
        self.assertEqual(asked, without)
        part, = search.values()
        self.assertEqual((part['function'], part['source']), ('adjust', 'search'))
        self.assertEqual(sum(a['queries'] for a in part['attempts']), len(asked))
        self.assertEqual(sum(len(a['events']) for a in part['attempts']), len(asked))
        self.assertIn('adjust', format_search(search))

    def test_the_verdict_is_the_same_with_and_without_the_report(self):
        for text, env, status, verdict in ((ADJUST, {}, 0, 'shown'), (WRONG, {}, 1, 'refused with a proof'),
                                           (ADJUST, {'ODE_PROVE_MAX_ASKS': '1'}, 1, 'no proof found')):
            with self.subTest(verdict=verdict):
                code, report = command(self.folder, '--show-search', text=text, **env)
                self.assertEqual((code, report['verdict']), (status, verdict))
                # (a program that is wrong is refused before any search)
                self.assertEqual(bool(report.pop('search')), verdict != 'refused with a proof')
                self.assertEqual(command(self.folder, text=text, **env), (status, report))

    def test_a_proof_from_the_cache_is_reported_as_reused(self):
        for source in ('search', 'cache'):
            _, report = command(self.folder, '--show-search', ODE_PROOF_CACHE=str(self.folder / 'cache'))
            part, = report['search'].values()
            self.assertEqual((part['source'], bool(part['attempts'])), (source, source == 'search'))


if __name__ == '__main__':
    unittest.main()
