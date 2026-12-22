"""Compare the discovery report with requests counted at the session boundary."""
from contextlib import nullcontext, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from proof_choice import ROOT, audit, prove, read, save, session, sources
from ode_tool import format_search, format_source_diagnostic


def pack(folder, fn, arch, search=None, src=None):
    src = src or folder / 'p.ode'
    if not src.exists():
        save(src, sources()[fn])
    return audit.pack_verified(str(src), str(folder/'p.o'),
                               fn_name=fn, c_abi=True, target=arch, verifier='both', search=search)


def cli(folder, body, arch, expected_status, *, search=True):
    save(folder/'p.ode', body)
    flags = ['--show-search'] if search else []
    res = subprocess.run([sys.executable, str(ROOT/'lang/ode_tool.py'), 'pack', str(folder/'p.ode'),
                          '--target', arch, '--c-abi', '--verifier', 'both', '--out', str(folder/'p.o'),
                          *flags, '--json'],
                         capture_output=True, text=True)
    if res.returncode != expected_status:
        raise AssertionError((res.returncode, res.stdout[:200], res.stderr[:200]))
    return json.loads(res.stdout)


def missing_case(folder, source, arch):
    """Fault injection: withhold case discovery, not either verifier.

    The two-bit comparison now has a proof. Keep the original diagnostic
    control by making the producer stop at the very same question.
    """
    import ode_tool
    save(folder/'p.ode', source)
    output = io.StringIO()
    with patch.object(prove.Prover, '_try_return_split', return_value=None) as withheld, redirect_stdout(output):
        status = ode_tool.main(['pack', str(folder/'p.ode'), '--target', arch, '--c-abi',
                                '--verifier', 'both', '--out', str(folder/'probe.o'), '--show-search', '--json'])
    assert withheld.called and status == 1 and not (folder/'probe.o').exists()
    return json.loads(output.getvalue())


class TestSearchView(unittest.TestCase):
    def test_observation_preserves_attempts_and_artifacts(self):
        ask = session.Session.ask
        calls = []

        def observe(q, lines):
            answer = ask(q, lines)
            calls.append((tuple(lines), answer, prove.get_solver_work()))
            return answer

        for arch in ('arm64', 'x86_64'):
            for fn, stop in [('adjust', False), ('either', False), ('changed', False), ('changed', True)]:
                control = patch.object(prove.Prover, '_try_return_split', return_value=None) if stop else nullcontext()
                with self.subTest(arch=arch, fn=fn, stop=stop), tempfile.TemporaryDirectory() as td, control, \
                     patch.dict(os.environ, ODE_PROOF_CACHE='0'), patch.object(session.Session, 'ask', observe):
                    folder = Path(td)
                    search = {}
                    for report in (None, search):
                        calls.clear()
                        before = prove.get_solver_work()
                        try:
                            result = pack(folder, fn, arch, report)
                            self.assertFalse(stop)
                            self.assertEqual(result['verdict'], 'shown')
                            obj = read(folder/'p.o')
                            artifact = audit.read_proof(folder/'p.o')
                            if fn == 'changed':
                                self.assertEqual(artifact.count(b't split\n'), 2)
                        except audit.PackProofError as exc:
                            self.assertTrue(stop)
                            self.assertEqual(fn, 'changed')
                            self.assertTrue(exc.reason.startswith('need compare'))
                            self.assertFalse((folder/'p.o').exists())
                            obj, artifact = None, exc.reason
                        sequence = [(ls, ans, w-before) for ls, ans, w in calls]
                        output = (obj, artifact, sequence)
                        if report is None:
                            baseline = output
                        else:
                            self.assertEqual(output, baseline)
                    part, = search.values()
                    self.assertEqual(part['function'], fn)
                    events = [e for t in part['attempts'] for e in t['events']]
                    self.assertEqual(len(events), len(calls))
                    self.assertFalse(any(e['end'] == 't each' for e in events))
                    marks = [w for _, _, w in calls] + [prove.get_solver_work()]
                    self.assertEqual([e['units_after'] for e in events], [b-a for a, b in zip(marks, marks[1:])])
                    self.assertEqual(sum(t['solver_units'] for t in part['attempts']), marks[-1]-before)
                    if stop:
                        self.assertEqual([t['effort'] for t in part['attempts']], ['quick', 'full'])
                        self.assertFalse(any(e['end'] == 't split' for e in events))
                        view = format_search(search)
                        self.assertIn('need compare:', view)
                        self.assertIn('versus 0', view)
                        self.assertNotIn('Prefixes ending at a proof split', view)
                    else:
                        self.assertTrue(any(e['end'] == 't split' for e in events))
                        last = part['attempts'][-1]
                        self.assertGreater(last['trim_queries'], 0)
                        self.assertIn('Prefixes ending at a proof split', format_search(search))
                        self.assertEqual(last['events'][-last['trim_queries']-1]['reply'], 'shown')

    def test_split_fits_at_the_query_limit(self):
        for arch in ('x86_64', 'arm64'):
            for fn, limit in [('adjust', 27), ('either', 60)]:
                with self.subTest(arch=arch, fn=fn), tempfile.TemporaryDirectory() as td, \
                     patch.dict(os.environ, ODE_PROOF_CACHE='0'):
                    path = Path(td)
                    self.assertEqual(pack(path, fn, arch)['verdict'], 'shown')
                    proof = audit.read_proof(path/'p.o')
                    self.assertIn(b't split\n', proof)
                    (path/'p.o').unlink()
                    with patch.dict(os.environ, ODE_PROVE_MAX_ASKS=str(limit)):
                        self.assertEqual(pack(path, fn, arch)['verdict'], 'shown')
                        self.assertEqual(audit.read_proof(path/'p.o'), proof)

    def test_trim_does_not_retry_the_same_deletion(self):
        # Four consecutive opens with three required. Remove one, then
        # removing any of the three remaining lines asks the same question.
        for step in ('t open', 't open 2', 't next'):
            queries = []
            class Attempt:
                def ask(self, body):
                    queries.append(body)
                    return len(body) >= 3
                def finished(self, answer):
                    return answer
            self.assertEqual(prove._minimize_proof(Attempt(), [step]*4), [step]*3)
            self.assertEqual(queries, [[step]*3, [step]*2])

    def test_continue_from_the_accepted_probe(self):
        # On these paths the first request after a probe must differ
        # from it. Check the whole prefix, separately for each session.
        probes = {
            'match_mid': ('t same', '''spec fn identity(t: nat) -> nat { t }
fn copy(t: u64) -> u64 ensures result == identity(t) stack(0) { return t }
extern "C" fn match_mid(x: u64, y: u64, z: u64) -> u64
    requires x == z, z == y
    ensures result == identity(y) stack(32)
{ return copy(x) }
'''),
            'nested': ('t open 1', '''spec fn identity(t: nat) -> nat { t }
spec fn outer(t: nat) -> nat { if t < 20 { identity(t) } else { 20 } }
extern "C" fn nested(x: u64<0..20>) -> u64
    ensures result == outer(x) stack(0)
{ return x }
'''),
            # The pointwise probe itself closes the proof, with no
            # further question. The session returns the line “shown”.
            'order': ('t each', '''fn fill(out: &out [u8; 4])
    ensures out == [i for i in 0..4] stack(0)
{
    out[0] := 0
    out[1] := 1
    out[2] := 2
    out[3] := 3
}
extern "C" fn order(out: &out [u8; 4])
    ensures out == [if i == 0 { 0 } else { i } for i in 0..4] stack(32)
{
    fill(out)
}
'''),
            'bound': ('k ', '''spec fn pick(x: &[u32; 4], a: nat, b: nat) -> [u32; 4] {
    if a + b < 10 { [x[0], x[1], x[2], x[3]] } else { [0, 0, 0, 0] }
}
extern "C" fn bound(x: &mut [u32; 4] ~> [u32; 4], a: u32, b: u32)
    requires a < 5, b < 6
    ensures x == pick(old(x), a, b) stack(0)
{
    let v: u32x4 = x.u32x4(0)
    x.u32x4(0) := v
}
'''),
        }
        # Subtraction needs the wrap immediately. Addition first proves
        # a lower bound and must go back before that proof to use it.
        for fn, op in [('minus', '-%'), ('plus', '+%')]:
            probes[fn] = ('t wrap', f'''extern "C" fn {fn}(x: u64, y: u64) -> u64
    ensures result == x {op} y stack(0)
{{ return x {op} y }}
''')
        ask = session.Session.ask

        def once(q, lines):
            body = tuple(lines)
            self.assertNotEqual(previous.get(q), body, fn)
            previous[q] = body
            return ask(q, lines)

        for arch in ('x86_64', 'arm64'):
            for fn, (marker, source) in probes.items():
                with self.subTest(arch=arch, fn=fn), tempfile.TemporaryDirectory() as td, \
                     patch.dict(os.environ, ODE_PROOF_CACHE='0'), patch.object(session.Session, 'ask', once):
                    previous = {}
                    path = Path(td)
                    save(path/'p.ode', source)
                    self.assertEqual(pack(path, fn, arch)['verdict'], 'shown')
                    self.assertTrue(previous)
                    self.assertTrue(any(line.startswith(marker) for line in audit.read_proof(path/'p.o').decode().splitlines()))

    def test_failure_json_without_search(self):
        changed = sources()['changed']
        for arch in ('x86_64', 'arm64'):
            false = changed.replace('return (a + b) & 1', 'return 0')
            # The fourth request asks about the comparison. Stop before
            # any case, then let the same program complete normally.
            for body, budget, verdict in [(changed, {'ODE_PROVE_MAX_ASKS':'4'}, 'no proof found'),
                                           (changed, {}, 'shown'), (false, {}, 'refused with a proof')]:
                with self.subTest(arch=arch, verdict=verdict), tempfile.TemporaryDirectory() as td, \
                     patch.dict(os.environ, ODE_PROOF_CACHE='0', **budget):
                    path = Path(td)
                    code = int(verdict != 'shown')
                    report = cli(path, body, arch, code)
                    self.assertEqual(report['verdict'], verdict)
                    del report['search']
                    self.assertEqual(cli(path, body, arch, code, search=False), report)

    def test_quick_spec_limit_is_a_question_for_the_full_pass(self):
        from two_roles import TIED
        # The known equalities put the requested result in the interior of
        # the graph. The quick pass skips it. The full pass can use it,
        # whether the answer is a number or forwards to another definition.
        alias = TIED.replace('identity(n: nat) -> nat { n }',
                             'self0(n: nat) -> nat { n }\nspec fn identity(n: nat) -> nat { self0(n) }')
        self.assertNotEqual(alias, TIED)
        for arch in ('x86_64', 'arm64'):
            for source in (TIED, alias):
                with self.subTest(arch=arch, alias=source == alias), tempfile.TemporaryDirectory() as td, \
                     patch.dict(os.environ, ODE_PROOF_CACHE='0'):
                    folder = Path(td)
                    save(folder/'p.ode', source)
                    search = {}
                    result = pack(folder, 'tied', arch, search)
                    self.assertEqual(result['verdict'], 'shown')
                    self.assertEqual({k for k, v in result['verifiers'].items() if v['ok']},
                                     {'odeverify', 'verify2'})
                    quick, full = search[result['symbol']]['attempts']
                    self.assertEqual((quick['effort'], full['effort']), ('quick', 'full'))
                    self.assertEqual(quick['events'][-1]['reply'], 'need spec')
                    self.assertEqual(full['events'][-full['trim_queries']-1]['reply'], 'shown')

    def test_definition_path_is_not_lost_from_selected_goal(self):
        reason = ('need spec\nm goal same start 4 ladder 34\n'
                  'obligation loop-back-edge maintains idx=2 pc=176 unfold=ladder->phase')
        text, _ = format_source_diagnostic({}, 176, 'runladder', reason, target='arm64')
        self.assertIn('Definition path: ladder -> phase', text)
        self.assertIn('start(...) == ladder(...)', text)

    def test_quick_pass_counts_even_when_only_full_succeeds(self):
        # Give only the first pass one query. Compare the existing return
        # value, not just the new display, with the calls actually made.
        solve, original = prove.Prover.solve, prove.prove
        totals = {}
        def first_pass(p, *args, **kw):
            if p.fast_fail:
                p.budget = 1
            return solve(p, *args, **kw)
        def measured(*args, **kw):
            value = original(*args, **kw)
            totals.update(value)
            return value
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, ODE_PROOF_CACHE='0'), \
             patch.object(prove.Prover, 'solve', first_pass), patch.object(prove, 'prove', measured):
            log = {}
            res = pack(Path(td), 'adjust', 'arm64', log)
            self.assertEqual(res['verdict'], 'shown')
            quick, full = log[res['symbol']]['attempts']
            self.assertEqual((quick['queries'], quick['limit'], full['effort']), (1, 'query budget', 'full'))
            self.assertEqual(totals[res['symbol']][0], 1 + full['queries'])
            # A full pass can itself restart at several joins. Count all
            # calls independently, not merely the last session of each pass.
            ask, requests = session.Session.ask, []
            def counted(q, lines):
                requests.append(q.name)
                return ask(q, lines)
            with patch.object(session.Session, 'ask', counted):
                res = pack(Path(td), 'zstd_pow2', 'arm64', log, HERE/'tasks/zstd_bits.ode')
            sessions = log[res['symbol']]['attempts']
            self.assertGreater(sum(t['effort'] == 'full' for t in sessions), 1)
            self.assertEqual(totals[res['symbol']][0], len(requests))
            self.assertEqual(sum(t['queries'] for t in sessions), len(requests))

    def test_revising_a_join_does_not_extend_the_budget(self):
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td, \
                 patch.dict(os.environ, ODE_PROOF_CACHE='0', ODE_PROVE_MAX_ASKS='9'):
                log = {}
                with self.assertRaisesRegex(audit.PackProofError, 'after 9 verifier queries'):
                    pack(Path(td), 'zstd_pow2', arch, log, HERE/'tasks/zstd_bits.ode')
                part, = log.values()
                self.assertEqual([(t['effort'], t['queries']) for t in part['attempts']],
                                 [('quick', 9), ('full', 9)])
                self.assertTrue(all(t['limit'] == 'query budget' for t in part['attempts']))

    def test_ending_before_trimming_keeps_the_complete_proof(self):
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, ODE_PROOF_CACHE='0'):
            path = Path(td)
            result = cli(path, sources()['adjust'], 'arm64', 0)
            search = result['search'][result['symbol']]['attempts'][0]
            queries = search['queries'] - search['trim_queries']
            self.assertGreater(search['trim_queries'], 0)
            with patch.dict(os.environ, ODE_PROVE_MAX_ASKS=str(queries)):
                kept = cli(path, sources()['adjust'], 'arm64', 0)
                attempt, = kept['search'][kept['symbol']]['attempts']
                self.assertEqual(kept['verdict'], 'shown')
                self.assertIsNone(attempt['limit'])
                self.assertEqual(attempt['trim_limit'], 'query budget')
                self.assertEqual(attempt['trim_queries'], 0)
            # Even work spent after the final answer must be charged.
            with patch.dict(os.environ, ODE_PROVE_MAX_ASKS='1'):
                failed = cli(path, sources()['adjust'], 'arm64', 1)
                for attempt in failed['search'][result['symbol']]['attempts']:
                    self.assertEqual(attempt['queries'], 1)
                    self.assertGreater(attempt['solver_units'], 0)
                    self.assertEqual(attempt['events'][0]['units_after'], attempt['solver_units'])

    def test_a_reused_report_does_not_survive_an_early_stop(self):
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, ODE_PROOF_CACHE='0'):
            folder = Path(td)
            report = {}
            pack(folder, 'adjust', 'arm64', report)
            self.assertTrue(report)
            src = folder/'bad.ode'
            save(src, sources()['changed'].replace('return (a + b) & 1', 'return 0'))
            with self.assertRaisesRegex(audit.PackProofError, 'refused with a proof'):
                pack(folder, 'changed', 'arm64', report, src)
            self.assertEqual(report, {})

    def test_cache_and_secondary_probes_are_not_primary_search(self):
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, ODE_PROOF_CACHE=td+'/cache'):
            path = Path(td)
            for source in ('search', 'cache'):
                result = cli(path, sources()['adjust'], 'arm64', 0)
                self.assertEqual(result['verdict'], 'shown')
                part, = result['search'].values()
                self.assertEqual(part['source'], source)
                self.assertEqual(bool(part['attempts']), source == 'search')
            # The caller can satisfy its obligations under the helper's
            # contract, but that does not supply the missing helper proof.
            helper = sources()['changed'].replace('extern "C" fn changed', 'fn changed')
            body = helper + '''extern "C" fn via(a: u64<0..2>, b: u64<0..2>) -> u64
    ensures result == different(a, b) stack(16)
{
    return changed(a, b)
}
'''
            res = missing_case(path, body, 'arm64')
            self.assertEqual(res['verdict'], 'no proof found')
            parts = {f['function']: f for f in res['search'].values()}
            self.assertEqual(parts['changed']['role'], 'primary')
            self.assertEqual(parts['via']['role'], 'diagnostic')
            self.assertEqual(res['selected']['function'], 'changed')
            self.assertEqual(res['selected']['request'], 'need compare')
            self.assertEqual(res['selected']['site']['phase'], 'returns')
            self.assertIn('versus 0', res['selected']['arithmetic']['goals'][0])
            self.assertIn('the prover did not settle', res['diagnostic'])
            self.assertEqual(parts['via']['attempts'][-1]['events'][-1]['reply'], 'shown')
            events = parts['changed']['attempts'][-1]['events']
            self.assertEqual(events[-1]['reply'], res['selected']['request'])
            self.assertFalse(any(e['end'] == 't each' for e in events))
            # With a real written range, pointwise probes remain possible.
            # The retained comparison must still differ from the last guess.
            ranged = sources()['changed'].replace('fn changed(a:', 'fn changed(out: &out [u8; 1], a:')
            ranged = ranged.replace('stack(0)', 'ensures out == [0] stack(0)')
            ranged = ranged.replace('return (a + b)', 'out[0] := 0\n    return (a + b)')
            res = missing_case(path, ranged, 'arm64')
            self.assertEqual(res['selected']['request'], 'need compare')
            entry, = res['search'].values()
            events = entry['attempts'][-1]['events']
            self.assertEqual(events[-1]['end'], 't each')
            self.assertNotEqual(events[-1]['reply'], res['selected']['request'])
            for good in (body, ranged):
                self.assertEqual(cli(path, good, 'arm64', 0)['verdict'], 'shown')
            false = sources()['changed'].replace('return (a + b) & 1', 'return 0')
            refused = cli(path, false, 'arm64', 1)
            self.assertEqual(refused['verdict'], 'refused with a proof')
            self.assertEqual(refused['search'], {})


if __name__ == "__main__":
    unittest.main()
