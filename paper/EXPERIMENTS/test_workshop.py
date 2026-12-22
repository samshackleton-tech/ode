"""Workshop controls: pair construction, editing, budgets, and the actual delivery gate."""
from collections import Counter
import json
from pathlib import Path
import sys
import tempfile
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_suite as suite
import workshop

PRESET = 'crucible30-ode2-workshop-c651'
HELPER = 'fn take(x: u64) -> u64 ensures result == x stack(0) { return x }'
ENTRY = 'extern "C" fn demo(x: u64) -> u64 ensures result == x stack(32) { return take(x) }'


class WorkshopTests(unittest.TestCase):
    def test_pairs(self):
        _, p = suite.load_preset(PRESET)
        # An omitted optimization setting defaults to three performance rounds.
        self.assertEqual([p[key] for key in ('max_rounds', 'opt_rounds', 'max_truncations', 'hedge_after')],
                         [0, 0, 0, 0])
        self.assertEqual(p['workshop'], {'window_s': 720})
        tasks = [json.loads((suite.TASKS_DIR / (k + '.json')).read_text()) for k in p['tasks']]
        jobs = workshop.jobs(tasks, p['models'], p['targets'], p['workshop'])
        self.assertEqual(len(jobs), 72)
        self.assertEqual(Counter(a for *_, a in jobs[::2]), {f'{x}_{n}': 9 for x in workshop.WORKFLOWS
                                                              for n in ('prompt', 'selfload')})
        for (t, m, arch, arm), (u, m2, b, other) in zip(jobs[::2], jobs[1::2]):
            self.assertEqual((t['id'], m, arch), (u['id'], m2, b))
            self.assertEqual(t['trial']['experience'], u['trial']['experience'])
            self.assertEqual(t['trial']['window_s'], u['trial']['window_s'])
            self.assertNotEqual(arm, other)
            self.assertEqual(suite.expected_contract_id_for(t, arch), suite.expected_contract_id_for(u, b))
            batch, desk = sorted([t, u], key=lambda x: x['trial']['workflow'])
            a, b = [suite.initial_messages(task, arch, 'same notes') for task in [batch, desk]]
            self.assertIn('PROVE name', b[0]['content'])
            self.assertNotIn('PROVE name', a[0]['content'])
            self.assertEqual(a[1]['content'].replace('Return a single complete',
                'Your eventual SUBMIT must be a single complete', 1), b[1]['content'])

    def test_transaction(self):
        def apply(text):
            return workshop.apply_action('a\nb\nc\nd\n', text, 'demo')
        rewrite = 'EDIT 1 2\n```ode\nv\n```\nEDIT 4 4\n```ode\nx\ny\n```\nPROVE take'
        self.assertEqual(apply(rewrite)[:3], ('v\nc\nx\ny\n', 'PROVE', 'take'))
        self.assertEqual(apply('```ode\n' + HELPER + '\n```')[:2], (HELPER + '\n', 'SUBMIT'))
        self.assertEqual(apply('EDIT 2 3\n```ode\n```\nSUBMIT')[0], 'a\nd\n')
        for bad in (rewrite.replace('4 4', '2 3'), rewrite.replace('1 2', '0 1'),
                    rewrite.replace('4 4', '4 5'), 'WRITE\n```ode\npartial', 'PROVE demo',
                    'PROVE --fn', 'ASM take\nSUBMIT', 'SHOW ../other', 'PROBE a;other', 'EDIT 3 1'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                apply(bad)

    def test_rejected_transactions_name_the_conflict(self):
        edit = 'EDIT 1 2\n```ode\nnew\n```\n'
        append = 'APPEND\n```ode\nlast\n```\n'
        for reply, message in [('ASM f\nASM g', 'after the final action'),
                               ('PROVE f\n'+edit+'SUBMIT', 'after the final action'),
                               ('LOAD notes.md\nPROVE f', 'LOAD by itself'),
                               (append+edit+'SHOW', 'APPEND must come last'),
                               (edit+edit+'SHOW', 'overlapping EDIT ranges.*1.*2')]:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                workshop.apply_action('a\nb\nc\n', reply, 'demo', workflow='forecast')

    def test_terminal_operation_and_atomic_append(self):
        update = 'EDIT 2 2\n```ode\nnew\n```\nAPPEND\n```ode\nend\n```\nPROVE f'
        row = workshop.apply_action('a\nb\n', update, 'entry')
        self.assertEqual(row[:3], ('a\nnew\nend\n','PROVE','f'))
        no_op = update.replace('end\n```','```')
        self.assertEqual(workshop.apply_action('a\nb\n', no_op, 'entry')[0], 'a\nnew\n')
        self.assertEqual(workshop.apply_action('a\nb\n', 'EDIT 2 1\n```ode\ni\n```\nSHOW', 'entry')[0], 'a\ni\nb\n')
        for extra in ('Done.', 'time left?', 'fin de semana.'):
            self.assertEqual(workshop.apply_action('a\nb\n', update+'\n'+extra, 'entry'), row)
        for extra in ('\nSUBMIT','\nSTOP','\nWRITE','\n```ode\ncode\n```','\nLOAD notes.md','\nEDIT 3 3',
                      '\nPROVE f','\nAPPEND','\nASM f','\nSHOW','\nPROBE f'):
            with self.assertRaises(ValueError):
                workshop.apply_action('a\nb\n', update+extra, 'entry')
        for invalid in (update.replace('EDIT 2 2', 'WRITE'), update.replace('EDIT 2 2','APPEND'),
                        update.replace('2 2','2 0'), 'EDIT 2 1\n```ode\nzero\n```\n'+update.replace('2 2','2 1')):
            with self.assertRaises(ValueError):
                workshop.apply_action('a\nb\n', invalid,'entry')

    def exercise(self, folder, answers, *, flow='workshop', window=720, api_ns=1, tool_ns=1, native_ns=1, native='pass'):
        trial = dict(workflow=flow, window_s=window, experience='exp_selfload')
        now = [0]
        task = dict(id='demo', entry_fn='demo', spec_file='std/xxh64.ode', spec_basename='spec.ode',
                    expected_contract_id='a'*52, task_summary='Demo', contract_header=ENTRY,
                    native_harness='demo.c', trial=trial)
        args = SimpleNamespace(run_id='demo', max_rounds=5, opt_rounds=0, max_truncations=2,
                               cell_timeout=0, max_tokens=4096, effort='medium', api_timeout=None,
                               temperature=0.2, max_usd=10, x86_exec_script='', history_mode='latest')
        prompts, tools = [], []
        def chat(model, messages, *a, **kw):
            now[0] += api_ns
            prompts.append([msg['content'] for msg in messages])
            if isinstance(answers[len(prompts)-1], Exception):
                raise answers[len(prompts)-1]
            return answers[len(prompts)-1], {'cost': 0.1, 'finish_reason': 'stop',
                                           'prompt_tokens': 51, 'completion_tokens': 1}, 0.35
        def tool(cmd, work, extra_env=None):
            self.assertEqual(work.parent, folder, 'the run owns the working file and persistent proof fragments')
            now[0] += tool_ns
            tools.append(cmd)
            if 'pack' in cmd or 'check' in cmd:
                self.assertEqual(extra_env, {'ODE_PROOF_CACHE': str(work / 'proof-cache')})
                data = Path(cmd[3]).read_text()
                if 'wrong' in data:
                    return 1, 'refused: need below', 0.3
                if 'bad_shape' in data:
                    return 2, 'ode: invalid argument count', 0.3
                if 'pack' in cmd:
                    output = Path(cmd[cmd.index('--out') + 1]); output.write_bytes(b'object')
                else:
                    self.assertIn('--as-helper', cmd)
                    self.assertNotIn('--out', cmd)
                return 0, json.dumps(dict(verdict='shown', verifiers={v:{'ok':True} for v in ('odeverify', 'verify2')})), 0.3
            self.assertIn('--expect-contract', cmd)
            self.assertIn(task['expected_contract_id'], cmd)
            return 0, 'PROOF: 3 B in .ode.proof\nVERDICT:           shown\n', 0.1
        def run_native(*a, **kw):
            now[0] += native_ns
            return native, 'test'
        with (patch.object(workshop, 'time', SimpleNamespace(monotonic_ns=lambda: now[0])),
              patch.object(suite, 'call_openrouter_hedged', chat), patch.object(suite, 'run_tool', tool),
              patch.object(suite, 'run_verify2_on_bundle', return_value=(True, 'shown', 0.01)),
              patch.object(suite, 'run_native_test', side_effect=run_native) as runner):
            result = suite.run_cell(task, 'm', 'arm64', args, 'k', suite.BudgetGuard(10.0), folder,
                threading.BoundedSemaphore(2), arm=flow+'_selfload', experience_mode='self-load',
                experience_text='Optional notes', experience_files={'notes.md': 'Remember me'})
        self.assertEqual(len(prompts), len(answers))
        return result, prompts, tools, runner.call_count

    def test_provider_refusal_records_elapsed_time_but_no_tool_or_tokens(self):
        with tempfile.TemporaryDirectory() as td:
            err = RuntimeError('Invalid prompt: flagged as potentially violating our usage policy.')
            cell, _, calls, _ = self.exercise(Path(td), [err], api_ns=7*workshop.NS)
            self.assertFalse(calls)
            self.assertEqual(cell['total_api_s'], 7)
            self.assertEqual(cell['wait_ns'], 720*workshop.NS)
            self.assertEqual(cell['rounds'][0]['provider_error'], 'policy')
            self.assertEqual(cell['rounds'][0]['api_s'], 7)
            self.assertEqual(cell['rounds'][0]['after_action'],0)
            self.assertNotIn('prompt_tokens',cell['rounds'][0])
            self.assertNotIn('tool_s',cell['rounds'][0])

    def test_reports_count_submissions_separately_from_service_stops(self):
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)
            cell, _, _, _ = self.exercise(folder, ['not an action',RuntimeError('provider stopped')])
            self.assertEqual(cell['rounds'][0]['after_action'],1)
            batch=self.exercise(folder, ['```ode\n'+ENTRY+'\n```'],flow='batch')[0]
            batch['final_metrics'].update(code_bytes=72,proof_bytes=45)
            with patch.object(suite,'EXP_DIR',folder):
                js,md=suite.write_results('demo','rev',[{'id':'demo'}],['m'],['arm64'],[batch,cell],None)
            score=json.loads(js.read_text())
            self.assertEqual((score['total_rounds'],score['submissions'],score['service_stops']),(2,1,1))
            self.assertEqual([row['submissions'] for row in score['cells']],[1,0])
            text=md.read_text()
            self.assertNotIn('`cyc/B`',text)
            self.assertIn('72 B | 45 B',text)
            self.assertIn('MISS (api_error) | 0 |',text)

    def test_rejected_edit_has_a_report_and_no_new_source(self):
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)
            cell, prompts, _, _ = self.exercise(folder,['not an action','STOP'])
            tag=cell['cell_id']+'.w1'
            report=(folder/(tag+'.diag.txt')).read_text()
            self.assertIn('No changes.',report)
            self.assertIn(report,prompts[1][-1])
            self.assertFalse((folder/(tag+'.ode')).exists())

    def test_progress_and_delivery(self):
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            answers = ['LOAD notes.md', 'WRITE\n```ode\n'+HELPER+'\n```\nPROVE take',
                       'EDIT 1 5\n```ode\nbad\n```\nSHOW',
                       'APPEND\n```ode\nwrong\n```\nSUBMIT', 'EDIT 2 2\n```ode\n'+ENTRY+'\n```\nSUBMIT']
            cell, prompts, tools, calls = self.exercise(folder, answers)
            self.assertIn('Remember me', '\n'.join(prompts[-1]))
            self.assertIn('1: '+HELPER, prompts[-1][-1]); self.assertIn('2: wrong', prompts[-1][-1])
            self.assertNotIn('bad\n', prompts[-1][-1])
            self.assertEqual(cell['rounds_to_pass'], 2)
            self.assertEqual([r['category'] for r in cell['rounds']], ['arith_need_below', 'passed'])
            for name in ('lean_queue_s','rust_queue_s'):
                self.assertGreaterEqual(cell['rounds'][-1][name], 0)
            self.assertTrue(cell['strict_pass']); self.assertEqual(calls, 1)
            self.assertIn('both', tools[0]); self.assertIn('--c-abi', tools[1])
            self.assertEqual((folder / (cell['cell_id']+'.ode')).read_text(), HELPER+'\n'+ENTRY+'\n')
            self.assertEqual(workshop.summary(cell)['helper_passes'], 1)
            self.assertEqual(workshop.summary(cell)['edits'], 1)
            self.assertEqual(cell['total_cost_usd'], 0.5)
            batch, _, _, calls = self.exercise(folder, ['```ode\n'+ENTRY+'\n```'], flow='batch', native='fail')
            self.assertFalse(batch['strict_pass']); self.assertEqual(calls, 1)
            self.assertEqual(workshop.measure([batch, cell])['pairs'], {'workshop': 1})
            for bad in ([cell], [cell, cell], [cell, dict(batch, expected_contract_id='different')],
                        [dict(cell, verify2_pass=False), batch]):
                with self.assertRaises(ValueError):
                    workshop.measure(bad)

    def test_tool_storage_is_not_a_source_error_or_a_repeatable_stop(self):
        diagnostic = "Traceback (most recent call last):\nOSError: [Errno 28] No space left on device: 't.head'"
        self.assertEqual(suite.classify_failure('pack',diagnostic,1),'workspace_storage')
        for call in ('call', 'tail call'):
            msg = f'refused: a {call} of f, which is not a function shown before this one'
            self.assertEqual(suite.classify_failure('pack',msg,1),'call_target_not_shown')
        with tempfile.TemporaryDirectory() as td:
            root=Path(td); src=root/'a.ode';src.write_text(HELPER+'\n')
            task=dict(entry_fn='entry',trial=dict(workflow='headers'))
            cell=dict(actions=[],rounds=[],cell_id='cell',total_cost_usd=0,total_tool_s=0)
            prior=workshop.LastStop()
            for diag,rc in ((diagnostic,1),('ode: workspace storage exhausted: no file slots',2)):
                with patch.object(suite,'run_tool',return_value=(rc,diag,0.2)) as tool:
                    for _ in range(2):
                        _,report=suite._workshop_turn('PROVE take',{},0,0,task,'arm64',src,root,cell,
                            threading.BoundedSemaphore(1),None,prior)
                        self.assertEqual(cell['actions'][-1]['stop_cause'],'workspace_storage')
                        self.assertIn('storage',report.lower())
                        self.assertNotIn('Traceback',report)
                    self.assertEqual(tool.call_count,2)

    def test_clock_not_submission_count(self):
        second = workshop.NS
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            for flow in workshop.WORKFLOWS:
                src = '```ode\n'+ENTRY+'\n```'
                wrong = src.replace('take(x)', 'wrong(x)')
                won, _, _, _ = self.exercise(folder, [wrong]*6+[src], flow=flow, window=1)
                self.assertTrue(won['strict_pass'])
                self.assertEqual(won['rounds_to_pass'], 7)
                self.assertLess(won['wait_ns'], second)
                for late in (0, 1):
                    cell, _, _, _ = self.exercise(folder, [src], flow=flow, window=1,
                                                   native_ns=second-3+late)
                    self.assertEqual(cell['strict_pass'], not late)
                    self.assertEqual(cell['late_pass'], bool(late))
                    self.assertEqual(cell['delivery_ns'], second + late)
                    self.assertEqual(cell['wait_ns'], second)
                cell, _, cmds, _ = self.exercise(folder, [src], flow=flow, window=1, api_ns=second+1)
                self.assertEqual(cell['stopped_reason'], 'window_closed')
                self.assertEqual(cell['total_cost_usd'], 0.1)
                self.assertFalse(cmds)
            for reply in ('LOAD notes.md', 'not a command', 'WRITE\n```ode\n'+HELPER+'\n```\nPROVE take'):
                cell, _, _, calls = self.exercise(folder, [reply, reply], window=1, api_ns=second//2)
                self.assertEqual(cell['stopped_reason'], 'window_closed')
                self.assertEqual(cell['rounds'], []); self.assertFalse(cell['strict_pass'])
                self.assertEqual(calls, 0)

    def test_equal_time_saved_for_thinking_or_proving(self):
        s = workshop.NS
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            replies = ['```ode\n'+ENTRY+'\n```']
            batch = self.exercise(folder, replies, flow='batch', api_ns=120*s, tool_ns=60*s, native_ns=5*s)[0]
            fast_model = self.exercise(folder, replies, api_ns=60*s, tool_ns=60*s, native_ns=5*s)[0]
            fast_ode = self.exercise(folder, replies, api_ns=120*s, tool_ns=30*s, native_ns=5*s)[0]
            for desk in (fast_model, fast_ode):
                measured = workshop.measure([batch, desk])
                self.assertEqual(measured['mean_seconds_saved'], 60)
                self.assertEqual(measured['pairs'], {'both': 1})
                self.assertEqual(measured['workshop']['by_second'], {'120':0, '300':1, '600':1, '720':1})
            self.assertEqual(workshop.measure([batch, fast_model]), workshop.measure([batch, fast_ode]))

    def test_reports_separate_late_and_timely_deliveries(self):
        import crucible_postmortem as pm
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            reply = ['```ode\n' + ENTRY + '\n```']
            batch = self.exercise(folder, reply, flow='batch', window=720, native_ns=720*workshop.NS)[0]
            desk = self.exercise(folder, reply, window=720, native_ns=60*workshop.NS)[0]
            with patch.object(suite, 'EXP_DIR', folder):
                js, md = suite.write_results('demo', 'rev', [{'id':'demo'}], ['m'], ['arm64'],
                                             [batch, desk], None, expected_total=2)
            data = json.loads(js.read_text())
            self.assertEqual(data['strict_passes'], 1)
            self.assertEqual(data['native_passes'], 2)
            self.assertEqual(data['paired_outcomes']['pairs'], {'workshop': 1})
            self.assertEqual(data['paired_outcomes']['batch']['late'], 1)
            self.assertAlmostEqual(data['paired_outcomes']['mean_seconds_saved'], 660)
            self.assertEqual(data['paired_outcomes'], workshop.measure(data['cells']))
            self.assertIn('LATE', md.read_text())
            self.assertNotIn('FAIL (passed)', md.read_text())
            result = pm.extract_selfload_audit([(js, batch), (md, desk)])
            self.assertIn('Workshop only 1', pm.format_selfload_audit_markdown(result))

    def test_repeat_is_not_a_new_proof_or_a_free_reply(self):
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            replies = ['WRITE\n```ode\n' + ENTRY.replace('take(x)', 'bad_shape(x)') + '\n```\nSUBMIT',
                       'SUBMIT', 'STOP']
            cell, prompts, cmds, calls = self.exercise(folder, replies)
            self.assertEqual(len(cmds), 1)
            self.assertIn('Same source and operation as R1', prompts[-1][-1])
            self.assertEqual(cell['rounds'][-1]['stage'], 'repeat')
            self.assertNotIn('proof_search', cell['rounds'][-1])
            self.assertEqual(cell['total_cost_usd'], 0.3)
            self.assertEqual(cell['wait_ns'], 720*workshop.NS)
            self.assertEqual(cell['stopped_reason'], 'voluntary_stop')
            self.assertFalse(cell['strict_pass']); self.assertEqual(calls, 0)
            self.assertEqual(cell['stop_reply']['completion_tokens'], 1)
            self.assertEqual(cell['stop_reply']['prompt_tokens'], 51)
            self.assertEqual(cell['stop_reply']['finish_reason'], 'stop')
            a = workshop.LastStop()
            for code, cause in ((0, None), (1, 'search_limit'), (1, None), (124, None)):
                a.remember(['pack'], 'x', 'R1', code, 'full report', cause)
                self.assertIsNone(a.recall(['pack'], 'x'))
            a.remember(['pack'], 'x', 'R1', 1, 'report', 'proof_stop')
            self.assertTrue(a.recall(['pack'], 'x'))
            self.assertIsNone(a.recall(['check'], 'x'))
            self.assertIsNone(a.recall(['pack'], 'x'))

    def test_evidence_profile_counts_submit_once_and_keeps_local_costs(self):
        import crucible_postmortem as pm
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            reply = '```ode\n' + ENTRY + '\n```'
            self.exercise(folder, [reply], flow='batch')
            self.exercise(folder, ['LOAD notes.md', 'not a command', reply])
            dossier = pm.extract_postmortem_dossier(folder)
            turns = {(v['flow'], v['kind']): v for v in dossier['meta_profile']['turns']}
            self.assertEqual(turns['workshop', 'action']['invalid'], 1)
            self.assertEqual(turns['workshop', 'note']['count'], 1)
            self.assertEqual(turns['workshop', 'submission']['count'], 1)
            self.assertEqual(turns['batch', 'submission']['count'], 1)
            self.assertAlmostEqual(sum(v['api_s'] for v in turns.values()), 1.4)
            self.assertIn('Local actions exclude SUBMIT', pm.format_dossier_markdown(dossier))
        for message, category in [('what is written does not reach from where the place says', 'place_error'),
                                  ('list length or width disagrees with the written range', 'spec_fact_form')]:
            self.assertEqual(suite.classify_failure('pack', 'refused: ' + message, 1), category)

    def test_inspect_and_probe_use_the_same_private_convention_as_prove(self):
        for op in ('ASM', 'PROBE', 'PROVE'):
            cmd = workshop.tool_command('py', 'cli', 'std', 'src', 'arm64', op, 'f', entry='entry')
            self.assertIn('--as-helper', cmd)
            if op != 'PROVE':
                cmd = workshop.tool_command('py', 'cli', 'std', 'src', 'arm64', op, 'entry', entry='entry')
                self.assertNotIn('--as-helper', cmd)

    def test_real_private_helper_and_its_caller(self):
        import ode_audit
        source = HELPER + '\n' + ENTRY + '\n'
        for target in ('arm64', 'x86_64'):
            with tempfile.TemporaryDirectory() as td:
                folder = Path(td); cand = folder/'demo.ode'
                cell = dict(actions=[], cell_id='private', total_cost_usd=0, total_tool_s=0)
                _, report = suite._workshop_turn('WRITE\n```ode\n'+source+'```\nPROVE take',
                    {}, 0, 0, dict(entry_fn='demo'), target, cand, folder, cell, threading.BoundedSemaphore(1),
                    {'ODE_PROOF_CACHE': '0'})
                self.assertIn('shown by both', report)
                self.assertEqual(cell['actions'][0]['result'], 'shown')
                self.assertFalse((folder/'helper.o').exists())
                # A private helper still cannot be exported as a C library using that convention.
                with self.assertRaisesRegex(ValueError, 'cannot declare custom'):
                    ode_audit.pack_verified(str(cand), str(folder/'private.o'), fn_name='take',
                                             target=target, verifier='both')
                actual = ode_audit.pack_verified(str(cand), str(folder/'entry.o'), fn_name='demo',
                                                 c_abi=True, target=target, verifier='both')
                self.assertEqual(actual['verdict'], 'shown')
                self.assertEqual(actual['coverage']['functions'], 2)

    def test_real_helper_commands_on_both_targets(self):
        for target in ('x86_64', 'arm64'):
            with tempfile.TemporaryDirectory() as td:
                folder = Path(td); cand = folder/'demo.ode';cell = dict(actions=[], cell_id='tiny', total_cost_usd=0, total_tool_s=0)
                env = dict(ODE_PROOF_CACHE=str(folder/'proof-cache'))
                # An identity needs no proof items, hence nothing to cache.
                # This branch has real proof records the next turn can reuse.
                branch = ('fn take(x: trace u64) -> trace u64 ensures result == x stack(0) '
                          '{ if x == 1 { return 1 }\n return x }')
                for op, program in [('PROVE', HELPER), ('PROVE', branch), ('PROVE', branch),
                                    ('PROBE', branch), ('ASM', branch)]:
                    source, report = suite._workshop_turn('WRITE\n```ode\n'+program+'\n```\n'+op+' take',
                        {}, 0, 0, dict(entry_fn='demo'), target, cand, folder, cell, threading.BoundedSemaphore(1), env)
                    self.assertEqual(source, program+'\n')
                    self.assertEqual(cell['actions'][-1]['rc'], 0, report[:400])
                    self.assertTrue(report)
                self.assertEqual(cell['actions'][0]['result'], 'shown')
                self.assertEqual(cell['actions'][1]['result'], 'shown')
                self.assertEqual([a['op'] for a in cell['actions']], ['PROVE','PROVE','PROVE','PROBE','ASM'])
                self.assertEqual([next(iter(a['proof_search'].values()))['source'] for a in cell['actions'][:3]],
                                 ['search', 'search', 'cache'])


if __name__ == "__main__":
    unittest.main()
