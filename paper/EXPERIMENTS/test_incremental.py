"""Functional controls for the three workflows, the clock and the fresh tasks."""
from collections import Counter, defaultdict
from itertools import permutations
import json
from pathlib import Path
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import incremental
import run_suite as suite
import workshop

RUN = 'crucible31-ode2-incremental-c652'


def matrix():
    _, cfg = suite.load_preset(RUN)
    tasks = [json.loads((suite.TASKS_DIR / (k + '.json')).read_text()) for k in cfg['tasks']]
    packs = suite.load_experience_packs(suite.ROOT / cfg['experience_dir'], cfg['models'], tasks,
                                        omit=cfg['omit_warmups'])
    return cfg, tasks, packs, workshop.jobs(tasks, cfg['models'], cfg['targets'], cfg['workshop'])


class Incremental(unittest.TestCase):
    def test_registered_triplets(self):
        cfg,tasks,packs,jobs = matrix()
        self.assertEqual((cfg['max_rounds'],cfg['opt_rounds'],cfg['max_truncations'],cfg['hedge_after']), (0,0,0,0))
        self.assertEqual((cfg['experience_mode'], cfg['workshop']['window_s']), ('self-load', 720))
        self.assertEqual(len(jobs), 144)
        self.assertEqual(len(set((t['id'],m,a,arm) for t,m,a,arm in jobs)),len(jobs))
        self.assertEqual(jobs,workshop.jobs(tasks,cfg['models'],cfg['targets'],cfg['workshop']))
        seen = defaultdict(list)
        for i in range(0,len(jobs),3):
            group = jobs[i:i+3]
            self.assertEqual(len({(t['id'],m,a,t['trial']['wave']) for t,m,a,_ in group}),1)
            self.assertEqual([t['trial']['seat'] for t,_,_,_ in group], [1,2,3])
            order = tuple(t['trial']['workflow'] for t,_,_,_ in group)
            self.assertEqual(set(order),set(workshop.INCREMENTAL))
            views = {}
            for t,m,a,arm in group:
                trial = t['trial']
                self.assertEqual(trial['wave'],1 if i<72 else 2)
                self.assertEqual(arm,trial['workflow']+'_w'+str(trial['wave']))
                self.assertEqual(trial['experience'],'exp_selfload')
                _,idx,files = suite.build_target_experience_views(packs[m],a)
                for forbidden in ('utf8_valid', 'utf8_to_utf16', 'base64_decode', 'png_chunk'):
                    self.assertNotIn(forbidden, idx + str(files))
                init = suite.initial_messages(t,a,idx)
                self.assertIn('720 seconds', init[0]['content'])
                self.assertIn('No limit on submissions', init[0]['content'])
                self.assertIn('PROBE name',init[0]['content'])
                self.assertIn(suite.expected_contract_id_for(t,a),init[1]['content'])
                self.assertNotIn('3 load turns',init[1]['content'])
                views[trial['workflow']] = init
            seen[(m,a,trial['wave'])].append(order)
            self.assertEqual(views['shared'],views['split'])
            self.assertEqual(views['shared'][1:],views['editor'][1:])
            instructions = views['shared'][0]['content'].splitlines()
            self.assertEqual(len([r for r in instructions if 'PROVE name' in r]), 1)
            self.assertEqual([r for r in instructions if 'PROVE name' not in r],views['editor'][0]['content'].splitlines())
        self.assertEqual(len(seen),8)
        for orders in seen.values():
            self.assertEqual(Counter(orders),Counter(permutations(workshop.INCREMENTAL)))

    def test_control_cannot_request_helper_proof_or_apply_its_edits(self):
        with tempfile.TemporaryDirectory() as td, patch.object(suite, 'run_tool') as tool:
            folder=Path(td); source=folder/'work.ode';source.write_text('first\n')
            cell = dict(actions=[], cell_id='editor', total_cost_usd=0, total_tool_s=0)
            text, feedback = suite._workshop_turn('EDIT 1 1\n```ode\noops\n```\nPROVE take',{},0,0,
                dict(entry_fn='demo',trial=dict(workflow='editor')), 'arm64',source,folder,cell,
                threading.BoundedSemaphore(1),{})
            tool.assert_not_called()
            self.assertEqual(text,source.read_text())
            self.assertEqual(text,'first\n')
            self.assertIn('No changes', feedback)
            self.assertNotIn('PROVE',feedback)

    def test_actual_reuse_across_and_within_operations(self):
        helper = '''fn take(x: trace u64) -> trace u64 ensures result == x stack(0) {
    if x == 1 { return 1 }
    return x
}
'''
        entry = '''extern "C" fn entry(x: trace u64) -> trace u64 ensures result == x stack(32) {
    return take(x)
}
'''
        for target in ('x86_64','arm64'):
            binaries=set()
            for flow in workshop.INCREMENTAL:
                with self.subTest(target=target,flow=flow), tempfile.TemporaryDirectory() as td:
                    root=Path(td); source=root/'take.ode';out=root/'out.o'
                    trial = dict(workflow=flow)
                    task = dict(entry_fn='entry',trial=trial)
                    cell = dict(actions=[],cell_id='cell',total_cost_usd=0,total_tool_s=0)
                    if flow!='editor':
                        for step in ('WRITE\n```ode\n'+helper+'```\nPROVE take','PROVE take'):
                            _,report=suite._workshop_turn(step,{},0,0,task,target,source,root,cell,
                                threading.BoundedSemaphore(1),None)
                            self.assertIn('shown by both',report)
                        first,again = [next(iter(a['proof_search'].values())) for a in cell['actions']]
                        self.assertTrue(first['saved'])
                        self.assertEqual(first['source'],'search')
                        self.assertEqual(again['source'],'cache')
                        self.assertEqual(first['cache_key'],again['cache_key'])
                    source.write_text(helper+entry)
                    pack = [suite.ODE_PYTHON, str(suite.ODE_TOOL), 'pack', str(source), '--c-abi',
                            '--fn','entry','--target',target,'--json','--search-summary','--out',str(out),
                            '--verifier','both']
                    for n in range(2):
                        rc,body,_=suite.run_tool(pack,root,extra_env=workshop.cache_env(root,trial,'SUBMIT'))
                        self.assertEqual(rc,0,body[:500]); j=json.loads(body)
                        self.assertEqual(j['verdict'],'shown')
                        binaries.add(j['binary_b32'])
                        local, = [row for row in j['search'].values() if row['function']=='take']
                        self.assertEqual(local['source'], 'cache' if n or flow=='shared' else 'search')
                        if flow!='editor':
                            self.assertEqual(first['cache_key'],local['cache_key'])
            self.assertEqual(len(binaries),1)

    def test_triplet_clocks_missing_and_duplicate_records(self):
        _,_,_,jobs=matrix()
        cells=[]
        for task,m,a,arm in jobs:
            t=task['trial']; n={'editor':720*workshop.NS+1,'split':720*workshop.NS,'shared':40*workshop.NS}[t['workflow']]
            cells.append(dict(task=task['id'],model=m,target=a,arm=arm,trial=t,experience_mode='self-load',
                         expected_contract_id=task['expected_contract_id'], strict_pass=n<=720*workshop.NS,
                         delivery_ns=n, wait_ns=min(720*workshop.NS,n), late_pass=n>720*workshop.NS,
                         dual_verified=True, verify2_pass=True, native_status='pass', rounds_to_pass=1))
        score=workshop.measure(cells)
        self.assertEqual(score['triplets'], {'split+shared':48})
        self.assertEqual(score['editor']['late'],48)
        self.assertEqual(score['seconds_saved'],dict(shared_over_editor=680,split_over_editor=0,shared_over_split=680))
        self.assertIn('shared over editor: +680.00 s',workshop.format_score(score))
        cfg,_,_,_=matrix()
        for c in cells:
            c.update(stopped_reason='late_pass' if c['late_pass'] else 'passed', round_categories=['passed'])
        results=dict(status='complete', total_cells=144, cells=cells, paired_outcomes=score,
                     tasks=cfg['tasks'], models=cfg['models'], targets=cfg['targets'])
        ac, ab, bc = incremental.comparison(results)
        self.assertEqual(ac['seconds'],680)
        self.assertEqual(ac['swaps'],24)
        self.assertEqual(ac['tail'],2/2**24)
        self.assertEqual(ab['tail'],1)
        self.assertEqual(bc['tail'],ac['tail'])
        self.assertEqual(set(ac['leave_one_out'].values()),{680})
        self.assertEqual(incremental.sign_tail([2,3,-4]),1.0)
        self.assertEqual(incremental.sign_tail([1,2,0]),0.5)
        with self.assertRaisesRegex(ValueError,'missing or extra group'):
            incremental.comparison(dict(results,cells=cells[3:],total_cells=141,paired_outcomes=workshop.measure(cells[3:])))
        for corrupt in (cells[:-1],cells+[cells[0]], [dict(cells[0],native_status='fail'),*cells[1:]],
                        [dict(cells[0],wait_ns=1),*cells[1:]], [dict(cells[0],expected_contract_id='other'),*cells[1:]]):
            with self.assertRaises(ValueError):
                workshop.measure(corrupt)

    def test_early_progress_counts_real_reuse_and_not_a_probe(self):
        write = dict(role='primary', source='search', order=0, saved=True, cache_key='key')
        hit = dict(role='primary', source='cache', order=0, cache_key='key')
        helper = dict(op='PROVE', result='shown', cache='proof-cache', proof_search={'f':write}, elapsed_ns=11)
        submit = dict(op='SUBMIT', entry_present=True, reply_ns=21, elapsed_ns=22, round=1)
        pack = dict(cache='proof-cache',proof_search={'f':hit, 'g':dict(hit,role='diagnostic')})
        row=workshop.milestones(dict(actions=[helper,submit],rounds=[pack]))
        self.assertEqual(row['first_entry_reply_ns'],21)
        self.assertEqual(row['first_submit_ns'],22)
        self.assertEqual(row['first_helper_shown_ns'],11)
        self.assertEqual(row['pre_entry_requests'],1)
        self.assertEqual(row['primary_reuse'],{'PROVE_to_SUBMIT':1})
        helper['cache']='helper-cache'
        row=workshop.milestones(dict(actions=[helper,submit],rounds=[pack]))
        self.assertEqual(row['primary_reuse'],{'unknown_to_SUBMIT':1})

    def test_primary_diagnostic_categories(self):
        examples = [('an output field bound (`outbelow`) was not shown at return','output_field_bound'),
                    ('a `let`: not here yet','unsupported_spec_or_hl'),
                    ('a condition that is not true or false (while unfolding f)','spec_condition_not_decided')]
        for reason, category in examples:
            diag = 'refused in f:\n  refused: '+reason+'\nalso, in fn g: prover resource limit reached'
            self.assertEqual(suite.classify_failure('pack',diag,1),category)
        self.assertEqual(suite.classify_failure('pack','a condition that is not true or false',1,
                                                {'request':'need held'}),'spec_need_open')

    def test_fresh_contract_ids_from_the_prompt_not_the_supplied_object(self):
        import ode_canon
        _,tasks,_,_=matrix()
        for task in tasks[-3:]:
            for arch in ('x86_64','arm64'):
                chosen = ode_canon.canonicalize_ode(task['contract_header']+'{ return 0 }\n',
                    fn_name=task['entry_fn'],src=str(suite.TASKS_DIR/'prompt.ode'),target=arch,
                    stores=[str(suite.TASKS_DIR)])
                self.assertEqual(chosen['contract_id'],task['expected_contract_id'])
            fixture=(suite.ROOT/task['native_harness']).read_text()
            self.assertIn('ode_'+task['expected_contract_id'],fixture)
            self.assertIn(task['contract_header'].split('\n\n')[1],(suite.ROOT/task['reference_solution']).read_text())


if __name__ == '__main__':
    unittest.main()
