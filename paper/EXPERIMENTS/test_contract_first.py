"""A proof about a draft can save work but cannot deliver a library."""
import json
import os
from pathlib import Path
import subprocess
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
import draft
import workshop_pairs as cf

STEP = 'extern "C" fn step(x:u8) -> u64 ensures result == x + 1 stack(0)'
TOP = 'extern "C" fn top(x:u8) -> u64 ensures result == x + 1 stack(64) { return step(x) }'
GAP = '⟦body needed: step⟧'
SOURCE = f'{STEP}\n{GAP}\n{TOP}\n'
TARGETS = ('arm64', 'x86_64')


class Rehearsal(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root/'candidate.ode'
        self.cache = str(self.root/'cache')

    def check(self, source, target, op='PROVE', name='top'):
        self.source.write_text(source)
        r = subprocess.run([suite.ODE_PYTHON, str(HERE/'draft.py'), self.source, target, op, name, 'top'],
                           env=dict(os.environ, ODE_PROOF_CACHE=self.cache), text=True, capture_output=True)
        self.assertFalse(r.stderr, r.stderr)
        return r.returncode, json.loads(r.stdout)

    def pack(self, text, target, cache):
        self.source.write_text(text)
        lib = self.root/'complete.o'
        rc, body, _ = suite.run_tool([suite.ODE_PYTHON, str(suite.ODE_TOOL), 'pack', str(self.source),
            '--c-abi', '--fn', 'top', '--target', target, '--json', '--search-summary', '--out', str(lib),
            '--verifier', 'both'], self.root, extra_env={'ODE_PROOF_CACHE':cache})
        data = lib.read_bytes() if lib.exists() else None
        lib.unlink(missing_ok=True)
        if rc:
            self.assertIsNone(data)
            return None, body
        self.assertIsNotNone(data)
        return data, json.loads(body)

    def test_two_suppliers_and_an_independent_reading_of_the_order(self):
        target = self.root/'tar'
        run = subprocess.run([sys.executable, '-B', HERE/'tar_delivery.py', target],
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for arch in TARGETS:
            self.assertIn(f'STOP {arch}-other meaning', run.stdout)
            for tag in ('scan', 'empty'):
                self.assertIn(f'CLOSED {arch}-{tag}', run.stdout)
                self.assertTrue((target/f'{tag}-{arch}.o').is_file())
        self.assertEqual(len(list(target.glob('*.ocl'))), 1)
        self.assertEqual(len(list(target.iterdir())), 5)

    def test_tail_call_retains_even_a_section_with_no_extra_records(self):
        for arch in TARGETS:
            with self.subTest(arch=arch):
                for expected in ('search', 'cache'):
                    rc, first = self.check(SOURCE, arch)
                    self.assertEqual(rc, 0, first)
                    self.assertIsNone(first['verdict'])
                    self.assertEqual(first['draft']['calls'], {'step':[{'caller':'top', 'lines':[3]}]})
                    self.assertEqual(first['search']['top']['source'], expected)
                self.assertIsNotNone(first['draft']['local']['top'])
                self.assertEqual(first['search']['top']['record_count'],0)
                self.assertIsNone(self.pack(SOURCE, arch, self.cache)[0])
                self.assertIsNone(self.pack(SOURCE.replace(GAP, '{ return x }'), arch, self.cache)[0])
                for body in ('{ return x + 1 }', '{ return 1 + x }'):
                    src = SOURCE.replace(GAP, body)
                    warm, details = self.pack(src, arch, self.cache)
                    self.assertIsNotNone(warm, details)
                    row, = [v for v in details['search'].values() if v['function'] == 'top']
                    self.assertEqual(row['source'], 'cache')
                    self.assertEqual(row['cache_key'], first['search']['top']['cache_key'])
                    self.assertEqual(warm, self.pack(src, arch, '0')[0])

    def test_scope_and_constraints(self):
        import ode_canon
        mod = 'fn call(x:u8) -> u64 ensures result == x + 1 stack(32) { return step(x) }\n'
        key = ode_canon.blake3_b32(mod.encode())
        (self.root/'mod.ode').write_text(mod)
        source = f'use m = "{key}"\n' + SOURCE.replace('return step(x)', 'return m.call(x)')
        for arch in TARGETS:
            with self.subTest(arch=arch):
                for program, why in ((source, 'another file'), (SOURCE.replace('stack(0)', 'stack(80)'), 'stack'),
                                     (SOURCE.replace('return step', 'return typo'), 'typo'),
                                     (SOURCE.replace('x + 1', 'x + 2', 1), 'top')):
                    rc, result = self.check(program, arch)
                    self.assertNotEqual(rc, 0, program)
                    self.assertIn(why, result['diagnostic'])
                self.assertNotEqual(self.check(SOURCE, arch, 'PROBE')[0], 0)
                self.assertEqual(self.check(SOURCE, arch, 'ASM')[0], 0)
                # A well-formed premise can be impossible to supply. For x=8,
                # x+1 does not fit in 1..9. Only the conditional proof may pass.
                narrow = SOURCE.replace('-> u64', '-> u64<1..9>', 1)
                rc, conditional = self.check(narrow, arch)
                self.assertEqual(rc, 0, conditional)
                self.assertIsNone(conditional['verdict'])
                self.assertNotEqual(conditional['draft']['required'], self.check(SOURCE, arch)[1]['draft']['required'])
                self.assertIsNone(self.pack(narrow.replace(GAP, '{ return x + 1 }'), arch, self.cache)[0])
                self.assertNotEqual(self.check(narrow.replace('1..9', '9..9'), arch)[0], 0)
                other = SOURCE + 'fn aux(x:u8) -> u64 ensures result == x stack(0) { return x }\n'
                self.assertEqual(self.check(other, arch, 'PROVE', 'aux')[1]['verdict'], 'shown')
                self.assertEqual(self.check(other, arch, 'PROBE', 'aux')[0], 0)

    def test_conditional_and_ordinary_readers(self):
        # Exercise the actual draft jobs, including a change to just one premise.
        import ode_canon
        module = 'spec fn inc(x:nat) -> nat { x + 1 }\n'
        key = ode_canon.blake3_b32(module.encode())
        (self.root/'math.ode').write_text(module)
        first = STEP.replace('x + 1', 'm.inc(x)')
        second = STEP.replace('step','other')
        program = (f'use m = "{key}"\n{first}\n{GAP}\n{second}\n⟦body needed: other⟧\n' +
            '''extern "C" fn top(x:u8) -> u64 ensures result == m.inc(x) + x + 1 stack(128) {
  let a = step(x)
  let b = other(x)
  return a + b
}''')
        # The first promise names a value but gives the caller no narrow
        # bound for addition. A separate upper bound is an extra obligation.
        self.source.write_text(program.replace('-> u64 ', '-> u64<0..257> ', 1))
        replay = draft.replay
        def verify(st, pf, needs):
            self.assertEqual(needs, ['step', 'other'])
            checks = replay(st, pf, needs)
            def refuse(names):
                v = replay(st, pf, names)
                self.assertEqual([r['ok'] for r in v.values()], [False, False], v)
            refuse([])
            refuse(needs[:1])
            refuse(needs[1:])
            original = st.read_text()
            for old, new in (('stack 0', 'stack 129'), ('below x 256', 'below x 255')):
                self.assertIn(old, original)
                st.write_text(original.replace(old, new, 1))
                refuse(needs)
            st.write_text(original)
            pf.write_bytes(b'')
            refuse(needs)
            return checks
        with patch.object(draft, 'replay', verify), patch.dict(os.environ, ODE_PROOF_CACHE='0'):
            for arch in TARGETS:
                with self.subTest(arch=arch):
                    bounded = self.source.read_text()
                    rc, stop = self.check(program, arch)
                    self.assertEqual(rc, 1, stop)
                    self.assertIn('<= 2^64 - 1', stop['diagnostic'])
                    self.source.write_text(bounded)
                    v,msg = draft.inspect(self.source, arch, 'PROVE', 'top', 'top', {})
                    self.assertIsNone(v, msg)
                    self.assertIn('both readers', msg)

    def test_actions_preserve_one_document_and_ordinary_delivery(self):
        add = f'WRITE\n```ode\n{TOP}\n```\nHEADER\n```ode\n{STEP}\n```\nPROVE top'
        for arch in TARGETS:
            for flow in workshop.CONTRACT_FIRST:
                with self.subTest(arch=arch, flow=flow):
                    cell = dict(actions=[], rounds=[], cell_id='t', total_cost_usd=0, total_tool_s=0)
                    task = dict(entry_fn='top', trial=dict(workflow=flow))
                    self.source.write_text('// before\n')
                    def turn(reply):
                        text, msg = suite._workshop_turn(reply, {}, 0, 0, task, arch, self.source,
                            self.root, cell, threading.BoundedSemaphore(1), None)
                        self.assertEqual(text, self.source.read_text())
                        return cell['actions'][-1], msg
                    event, msg = turn(add)
                    if flow == 'current':
                        self.assertEqual(event['op'], 'INVALID')
                        self.assertEqual(self.source.read_text(), '// before\n')
                        event, msg = turn(f'WRITE\n```ode\n{TOP}\n{STEP}\n{{ return x + 1 }}\n```\nPROVE step')
                    else:
                        self.assertEqual(event['result'], 'conditional', msg)
                        self.assertIn('stack 0 B', msg)
                        self.assertEqual(event['pending'], ['step'])
                        self.assertIn('needs body', msg)
                        self.assertIn('top', event['proof_search'])
                        self.assertTrue(all(event['verifiers'][v]['ok'] for v in ('odeverify','verify2')))
                        self.assertEqual(turn('PROBE top')[0]['result'], 'stopped')
                        self.assertEqual(turn('SUBMIT')[0]['op'], 'BLOCKED')
                        self.assertFalse(cell['rounds'])
                        original = self.source.read_text()
                        for bad in (f'HEADER\n```ode\n{STEP}\n```\nSHOW',
                                    f'APPEND\n```ode\n{GAP}\n```\nSHOW',
                                    'EDIT 2 2\n```ode\nextern "C" fn step(\n```\nPROVE top',
                                    'EDIT 2 1\n```ode\n/*\n```\nAPPEND\n```ode\n*/\n```\nSHOW',
                                    'SHOW\nHEADER', 'APPEND\n```ode\n// hi\n```\nHEADER\n```ode\nfn f(x:u8)\n```\nSHOW'):
                            self.assertEqual(turn(bad)[0]['op'], 'INVALID', bad)
                            self.assertEqual(self.source.read_text(), original)
                        event, msg = turn('EDIT 3 3\n```ode\n{ return x + 1 }\n```\nPROVE step')
                    self.assertEqual(event['result'], 'shown', msg)
                    self.assertFalse(event['pending'])
                    event, msg = turn('PROVE top')
                    self.assertEqual(event['result'], 'shown', msg)
                    self.assertTrue(event['is_entry'])
                    event, msg = turn('SUBMIT')
                    self.assertEqual(event['round'], 1)
                    self.assertIsNone(msg)
                    self.assertIsNotNone(self.pack(self.source.read_text(), arch, '0')[0])

    def test_header_is_not_a_repair_for_malformed_functions(self):
        for text in (STEP+' {}', STEP+' {', STEP.replace('extern "C" ',''), STEP.replace('stack(0)',''),
                     STEP+' needs(sha3)', STEP+' calling { preserves_all }', STEP+'\n'+TOP,
                     STEP+' decreases x', STEP.replace('stack(0)','stack(x)'),
                     'extern "C" fn step(x:u8) -> u64 stack(8)'):
            with self.subTest(text=text), self.assertRaises(ValueError):
                draft.header(text)
        a = f'HEADER\n```ode\n{STEP}\n```\n'
        doc, *_ = workshop.apply_action('', a+a.replace('step','second')+'SHOW','top',workflow='headers')
        self.assertEqual(draft.snapshot(doc), (['step','second'], {}))
        with_comments = doc.replace('stack(0)', '/* outer\nextern /*inner*/ */ stack(0)')
        self.assertEqual(draft.snapshot(with_comments), (['step','second'], {}))
        self.assertEqual(draft.snapshot(TOP[:-1]),([],None))
        with self.assertRaises(ValueError):
            draft.snapshot(doc+TOP.replace('top','second'))

    def test_measure_and_prompts(self):
        task = dict(id='a',native_harness='a.c')
        jobs = workshop.jobs([task], ['sol'], ['arm64'],
                             dict(window_s=720,contrast='contract-first',waves=2,seed='test'))
        self.assertEqual(len(jobs),4)
        cells = []
        views = {}
        for i,(t,m,target,arm) in enumerate(jobs):
            trial = t['trial']
            flow = trial['workflow']
            self.assertEqual(trial['seat'], 1+i%2)
            self.assertEqual(trial['wave'], 1+i//2)
            self.assertEqual(trial['experience'], 'exp_selfload')
            prompt, _ = workshop.prompts(suite.SYSTEM_PROMPT,'',trial)
            self.assertEqual('HEADER' in prompt, flow=='headers')
            self.assertIn('PROVE name', prompt)
            views[flow] = prompt
            delay = (20 if flow=='headers' else 40)*workshop.NS
            cells.append(dict(trial=trial,task=t['id'],arm=arm,model=m,target=target,strict_pass=True,
                              experience_mode='self-load',expected_contract_id='x',dual_verified=True,
                              verify2_pass=True,native_status='pass',rounds_to_pass=1,delivery_ns=delay,
                              late_pass=False,wait_ns=delay))
        start = views['headers'].index('\n- Optional: to try')
        end = views['headers'].index('\n- A reply of just STOP')
        self.assertEqual(views['headers'][:start]+views['headers'][end:], views['current'])
        outcome = workshop.measure(cells)
        self.assertEqual(outcome['mean_seconds_saved'],20)
        self.assertIn('headers',workshop.format_score(outcome))
        with self.assertRaises(ValueError):
            workshop.measure(cells[:2])
        cells[2]['trial']['seat'], cells[3]['trial']['seat'] = 2, 1
        with self.assertRaises(ValueError):
            workshop.measure(cells)


def matrix():
    _, cfg = suite.load_preset(cf.RUN)
    tasks = [json.loads((suite.TASKS_DIR/(name+'.json')).read_text()) for name in cfg['tasks']]
    jobs = workshop.jobs(tasks,cfg['models'],cfg['targets'],cfg['workshop'])
    return cfg,tasks,jobs


class Study(unittest.TestCase):
    def test_fresh_orders_without_any_code(self):
        import ode_canon, ode_unified
        cfg,tasks,_ = matrix()
        for task in tasks[3:]:
            use, header = task['contract_header'].split('\n\n')
            key = task['expected_contract_id']
            self.assertIn(ode_canon.blake3_b32((suite.ROOT/task['spec_file']).read_bytes()), use)
            self.assertIn('ode_'+key, (suite.ROOT/task['native_harness']).read_text())
            self.assertIn(header,(suite.ROOT/task['reference_solution']).read_text())
            for arch in cfg['targets']:
                with self.subTest(task=task['id'],arch=arch):
                    name = task['entry_fn']
                    doc = ode_unified.parse_unified(use+'\n',src=str(suite.TASKS_DIR/'order.ode'),
                        stores=[str(suite.TASKS_DIR)],target=arch,c_abi_fn=name,verifier='both',
                        declarations=[draft.header(header)])
                    self.assertEqual(doc['fns_by_name'][name]['impls'],{})
                    text, sym = ode_unified.extract_spec(doc,target_key=arch,fn_name=name)
                    self.assertEqual(ode_canon.canonicalize(text,sym)['contract_id'],key)

    def test_complete_matrix_and_exposure(self):
        cfg,tasks,jobs = matrix()
        self.assertEqual(len(jobs),96)
        self.assertEqual((cfg['max_rounds'],cfg['opt_rounds'],cfg['max_truncations'],cfg['hedge_after']),(0,0,0,0))
        packs = suite.load_experience_packs(suite.ROOT / cfg['experience_dir'],cfg['models'],tasks,
                                           omit=cfg['omit_warmups'])
        cells = []
        for i,(task,model,target,arm) in enumerate(jobs):
            trial = task['trial']
            self.assertEqual(trial['seat'],1+i%2)
            self.assertEqual(trial['wave'],1+i//48)
            _,index,files = suite.build_target_experience_views(packs[model],target)
            system, user = suite.initial_messages(task,target,index)
            self.assertNotIn('defined before `'+task['entry_fn']+'`',user['content'])
            self.assertNotIn('up to 3 load turns',user['content'])
            self.assertIn('720 seconds',system['content'])
            self.assertIn('PROVE name',system['content'])
            self.assertEqual('HEADER' in system['content'],trial['workflow']==cf.NEW)
            self.assertNotIn('_reference.ode',user['content']+str(files))
            for t in tasks:
                self.assertNotIn(t['entry_fn'],index+str(files))
            view = (model,target,task['id'],user,files)
            if i%2:
                self.assertEqual(view,prev)
            prev = view
            key = task['expected_contract_id']
            when = (721 if arm.startswith('current') else 300)*workshop.NS
            cells.append(dict(trial=trial, task=task['id'],model=model,target=target,arm=arm,
                experience_mode='self-load',expected_contract_id=key,final_metrics={'contract_id':key},
                strict_pass=when<=720*workshop.NS,late_pass=when>720*workshop.NS,delivery_ns=when,
                wait_ns=min(when,720*workshop.NS), rounds_to_pass=1,stopped_reason='passed',
                dual_verified=True,verify2_pass=True,native_status='pass',round_categories=['passed'],
                total_api_s=40,total_tool_s=12,total_cost_usd=0.42,primary_queries=2,design={'mode':'neither'}))
        results = dict(status='complete',run_id=cf.RUN,tasks=cfg['tasks'],models=cfg['models'],targets=cfg['targets'],
                       cells=cells,total_cells=len(cells),paired_outcomes=workshop.measure(cells))
        c = cf.comparison(results)
        self.assertEqual((c['blocks'],c['tail']),(24,2/2**24))
        self.assertEqual(c['all']['mean_saved_s'],420)
        self.assertEqual(c[cf.NEW]['to_percent_ns'][70],300*workshop.NS)
        self.assertEqual(c[cf.BASE]['late'],48)
        self.assertIsNone(c[cf.BASE]['to_percent_ns'][25])
        self.assertEqual(c['strata']['level: new composite']['n'],16)
        cells[0]['round_categories'] = ['api_error']
        self.assertEqual(cf.comparison(results)['clean']['n'],47)
        drop = {k:cells[0][k] for k in ('task','model','target')}
        less = [c for c in cells if any(c[k]!=v for k,v in drop.items())]
        with self.assertRaisesRegex(ValueError,'missing assignments'):
            cf.comparison(dict(results,cells=less,total_cells=len(less),paired_outcomes=workshop.measure(less)))
        for c in cells:
            if all(c[k]==v for k,v in drop.items()):
                c['trial']['seat'] = 3-c['trial']['seat']
        with self.assertRaisesRegex(ValueError,'seat'):
            cf.comparison(results)

    def test_real_timed_session_from_interface_error_to_native_receipt(self):
        # Only the replies are scripted. The compiler, proof, audits, cache,
        # clock, and execution on this machine all use the study path.
        import ode_audit, ode_canon
        arch = {('Linux','x86_64'):'x86_64',('Darwin','arm64'):'arm64'}.get(
            (suite.platform.system(),suite.platform.machine()))
        if arch is None:
            self.skipTest('needs a native runner')
        cfg,_,jobs = matrix()
        task, model, _, arm = next(j for j in jobs if j[2]==arch and j[0]['id']=='zlib_stored' and j[3]=='headers_w1')
        source = (suite.ROOT/task['reference_solution']).read_text()
        use = source.split('\n',1)[0]
        residue = source[source.index('fn residue('):source.index('fn checksum(')]
        visitor = source[source.index('extern "C" fn zlib_stored'):]
        def write(text): return 'WRITE\n```ode\n'+text.rstrip()+'\n```\n'
        prompts = []
        new = write(use+'\n'+visitor)
        headers = {}
        for fn,cap in [('checked',512),('payload',192)]:
            h = source[source.index('fn '+fn+'('):].split('{',1)[0]
            headers[fn] = 'extern "C" '+h+f'    stack({cap})\n'
            source = source.replace(h, headers[fn])
            new += 'HEADER\n```ode\n'+headers[fn]+'```\n'
        new += 'PROVE zlib_stored'
        steps = [write(use+'\n'+residue)+'PROVE residue',new.replace('0..247>','0..248>')
                 .replace('0..248>','0..247>',1),new,'SUBMIT',write(source)+'SUBMIT']
        def chat(model,messages,*a,**kw):
            prompts.append(messages)
            return steps[len(prompts)-1],{'cost':0.1,'finish_reason':'stop'},0
        args = SimpleNamespace(**cfg, run_id=cf.RUN, cell_timeout=0, temperature=0.2,x86_exec_script='')
        with tempfile.TemporaryDirectory() as td, patch.object(suite,'call_openrouter_hedged',chat):
            folder = Path(td)
            cell = suite.run_cell(task,model,arch,args,'',suite.BudgetGuard(10.0),folder,
                threading.BoundedSemaphore(4),arm=arm,experience_mode='self-load',
                experience_text='Optional notes',experience_files={'notes.md':'Example'})
            self.assertTrue(cell['strict_pass'],[(r['category'],r.get('diagnostic_head')) for r in cell['rounds']])
            self.assertEqual(len(prompts),len(steps))
            self.assertIn('No delivery',prompts[-2][-1]['content'])
            self.assertIn('Not submitted',prompts[-1][-1]['content'])
            self.assertEqual(cell['rounds_to_pass'],1)
            self.assertEqual(cell['native_detail'],'NATIVE_PASS 6519/6519')
            self.assertGreater(cell['delivery_ns'],cell['rounds'][0]['pack_finished_ns'])
            stats = workshop.summary(cell)['design']
            self.assertEqual(stats['mode'],'mixed')
            for k in ('top_stops','conditional_entry','chosen_entry','chosen_entry_delivered',
                      'isolated_changes','blocked','bottom_shown'):
                self.assertEqual(stats.get(k),1,(k,stats))
            obj = folder/(cell['cell_id']+'.o')
            self.assertEqual(ode_canon.blake3_b32(obj.read_bytes()),cell['final_metrics']['binary_id'])
            self.assertFalse(suite.run_verify2_on_bundle(obj,arch,'a'*52)[0])
            raw = ode_audit.split_proof_bundle(ode_audit.read_proof(obj))[2]
            self.assertEqual(cf.receipt_records(raw,cell['rounds'][0]),cell['final_metrics']['functions'])
            with self.assertRaisesRegex(ValueError,'records differ'):
                cf.receipt_records(raw+b'changed\n',cell['rounds'][0])
            # A fresh discovery instead of a hit must never earn survival.
            cell['rounds'][0]['proof_search']['ode_'+cell['expected_contract_id']]['source']='search'
            self.assertNotIn('chosen_entry_delivered',cf.history(cell))


if __name__ == '__main__':
    unittest.main()
