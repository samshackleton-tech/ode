"""Controls for the forecast comparison. No model calls or clock readings."""
import json
from pathlib import Path
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_suite as suite
import forecast
import forecast_receipt as receipt
import forecast_score as score
import workshop


class ForecastTests(unittest.TestCase):
    def setUp(self):
        _, self.config = suite.load_preset('crucible33-ode2-forecast')
        self.tasks = [json.loads((suite.TASKS_DIR/(t + '.json')).read_text()) for t in self.config['tasks']]

    def test_matched_prompts_and_order(self):
        config = self.config
        seen = {}
        for task in self.tasks:
            task['practice'] = {a: 'TEST CYCLE ESTIMATE' for a in config['targets']}
        jobs = workshop.jobs(self.tasks,config['models'],config['targets'],config['workshop'])
        self.assertEqual(len(jobs),96)
        cells = []
        for t, model, arch, arm in jobs:
            trial = t['trial']
            key = t['id'],model,arch,trial['wave']
            prompt = suite.initial_messages(t,arch,'NOTE INDEX')
            system, user = [m['content'] for m in prompt]
            self.assertNotIn('empty file',system)
            self.assertNotIn('NEVER seen',system)
            self.assertIn('360 seconds', system)
            self.assertIn('NOTE INDEX',user)
            self.assertEqual('TEST CYCLE ESTIMATE' in user,trial['workflow']=='forecast')
            self.assertIn('1: ',user)
            self.assertNotIn('raw assembly inside',system.lower())
            seen.setdefault(key,{})[trial['workflow']] = (trial['seat'],system,user.split('## Pipeline estimates')[0].strip())
            cells.append(dict(task=t['id'],model=model,target=arch,arm=arm,trial=trial,
                              experience_mode='self-load',delivery_ns=None,native_status='not_run',
                              strict_pass=False,late_pass=False,wait_ns=360*workshop.NS,
                              expected_contract_id=suite.expected_contract_id_for(t,arch)))
        for (t,m,a,w), pair in seen.items():
            self.assertEqual(pair['listing'][1:],pair['forecast'][1:])
            self.assertNotEqual(pair['listing'][0],seen[t,m,a,3-w]['listing'][0])
        result = workshop.measure(cells)
        self.assertEqual(result['pairs'],{'neither':48})
        self.assertEqual(workshop.workflows(result),('listing','forecast'))
        with self.assertRaises(ValueError):
            workshop.measure(cells[:-1])

    def test_three_distinct_questions(self):
        # Repeated identical images share a vote. Missing predictions and
        # machines without cycle readings are not zero-error predictions.
        result = score.accuracy({'one':[(20,10),(20,30)], 'two':[(None,60)], 'three':[(10,None)]})
        self.assertEqual((result['images'],result['measured'],result['median']),(3,1,0))
        result = score.rank([(1.5,1.2,1),(.5,.6,3),(.98,2,.1),(.2,None,None)])
        self.assertEqual((result['small'],result['missing'],result['compared']),(1,1,2))
        self.assertEqual((result['sim_fraction'],result['steps_fraction']),(1,.25))
        result = score.randomization({'x':{1:-1,2:-1}, 'y':{1:-1,2:-1}})
        self.assertEqual((result['orders'],result['extreme'],result['p']),(4,2,.5))
        self.assertLess(result['ratio'],1)
        with self.assertRaisesRegex(ValueError,'wave'):
            score.randomization({'x':{1:1}})

    def test_inputs_and_oracles(self):
        for task in self.tasks:
            key = task['id']
            samples = [forecast.samples(key,practice=p) for p in (True,False)]
            self.assertTrue(set(samples[0]).isdisjoint(samples[1]))
            for group in samples:
                self.assertEqual(len(group),8)
                for i,s in enumerate(group):
                    want = forecast.expected(key,s)
                    for arch in forecast.TARGET:
                        regs,mem,p,q = forecast.inputs(s,i,arch,isinstance(want,bytes))
                        self.assertEqual(bytes(mem[p+j] for j in range(len(s))),s)
                        self.assertGreater(q,p+len(s))
                        self.assertEqual(len(regs),5 if key=='blake3_block' else 2)
        self.assertEqual(forecast.expected('cancel_pair', bytes([125,130,129,127])),1)
        self.assertEqual(forecast.expected('cancel_pair', bytes([125,130,0,0])),0)
        self.assertEqual(forecast.expected('decimal_word', b'0004294967296'),1<<32)
        self.assertEqual(forecast.expected('hex_chunk', b'+1'),1<<32)
        self.assertEqual(forecast.expected('contract_spelling',b'a'*51+b'7'),0)

    def test_listing_does_not_reveal_estimates(self):
        for arch in ('x86_64','arm64'):
            for flow in ('listing','forecast'):
                with self.subTest(target=arch,flow=flow), tempfile.TemporaryDirectory() as root:
                    d = Path(root)
                    task = dict(self.tasks[0],trial={'workflow':flow})
                    src = (suite.ROOT/task['reference_solution']).read_text()
                    (d/task['spec_basename']).write_text((suite.ROOT/task['spec_file']).read_text())
                    cand = d/'candidate.ode'
                    cand.write_text(src)
                    cell = dict(actions=[],rounds=[],cell_id='line',total_tool_s=0,total_cost_usd=0)
                    def act(reply):
                        return suite._workshop_turn(reply,{},0,0,task,arch,cand,d,cell,threading.BoundedSemaphore(),{})
                    _, asm = act('ASM line_end')
                    self.assertIn('ret',asm)
                    self.assertNotIn('pipeline',asm)
                    self.assertNotIn('cyc/',asm)
                    _, proof = act('PROVE line_end')
                    self.assertIn('shown',proof)
                    self.assertEqual('cycles/call' in proof,flow=='forecast')
                    self.assertEqual(cell['actions'][-1]['forecast']['arch'],forecast.TARGET[arch])
                    samples = cell['actions'][-1]['forecast']['samples']
                    self.assertEqual(len(samples),8)
                    total = sum(s['conditional'] for s in samples)
                    taken = sum(s['taken'] for s in samples)
                    self.assertTrue(0 < taken < total)
                    self.assertEqual(f'conditional branches taken: {taken} of {total}' in proof,flow=='forecast')
                    self.assertNotIn('conditional branches taken',asm)
                    self.assertEqual(cell['rounds'],[])
                    _, diag = act('WRITE\n```ode\nextern "C" fn line_end() -> u64 ensures result == 0 { for x86_64 asm {\n ret\n} }\n```\nSUBMIT')
                    self.assertIn('High-Level',diag)
                    self.assertEqual(cand.read_text(),src)

    def test_command_shows_a_listing_not_an_estimate(self):
        import draft, estimate, ode_tool
        source=suite.ROOT/self.tasks[0]['reference_solution']
        for arch in ('x86_64','arm64'):
            normal=ode_tool.run_advise(str(source),'line_end',target=arch,show_asm=True)
            with patch.object(estimate,'static_analyze',side_effect=AssertionError('unused simulation')):
                verdict,text=draft.inspect(source,arch,'ASM','line_end','line_end',{})
                self.assertEqual((verdict,text),('run',normal['asm_text']))

    def test_revisit_report_and_pages_without_authorizing_a_delivery(self):
        # An intervening edit cannot change an earlier report. Returning to
        # exactly the same source and question needs no new local invocation.
        src=suite.ROOT/self.tasks[0]['reference_solution']
        entry='line_end'
        with tempfile.TemporaryDirectory() as td:
            d=Path(td)
            (d/'records.ode').write_bytes((src.parent/'records.ode').read_bytes())
            file=d/'a.ode';data=src.read_text();file.write_text(data)
            task=dict(self.tasks[0],trial=dict(workflow='forecast'))
            cell=dict(actions=[],rounds=[],cell_id='sample',total_tool_s=0,total_cost_usd=0)
            def act(text):
                return suite._workshop_turn(text,{},0,0,task,'arm64',file,d,cell,threading.BoundedSemaphore(),{})[1]
            with patch.object(suite,'run_tool',wraps=suite.run_tool) as invoked:
                listing=act('ASM line_end')
                proof=act('PROVE line_end')
                changed='APPEND\n```ode\n// revision\n```\nASM line_end'
                self.assertEqual(act(changed),listing)
                self.assertEqual(invoked.call_count,3)
                self.assertIn('No changes',act('SUBMIT W1'))
                self.assertIn('No changes',act('SUBMIT W99'))
                self.assertIn('No changes',act('SUBMIT W2\nSHOW'))
                self.assertIn('No changes',act('SHOW W1 0'))
                report=act('WRITE\n```ode\n'+data+'```\nPROVE line_end')
                self.assertEqual(invoked.call_count,3)
                self.assertIn('W2',report);self.assertIn(proof,report)
                self.assertEqual(cell['actions'][-1]['result'],'repeat')
                self.assertNotIn('forecast',cell['actions'][-1])
                self.assertIn(listing,act('ASM line_end'))
                self.assertEqual(invoked.call_count,3)
                self.assertEqual(cell['rounds'],[])
            s='left'+'a'*5800+'middle'+'b'*5800+'right'
            with patch.object(suite,'run_tool',return_value=(0,json.dumps({'diagnostic':s}),.1)):
                act('APPEND\n```ode\n// test\n```\nASM line_end')
            k=len(cell['actions'])
            self.assertIn(f'SHOW W{k} 2',workshop.excerpt(s,k))
            self.assertIn('middle',act(f'SHOW W{k} 2'))
            saved=file.read_text()
            self.assertIn('No changes',act(f'SHOW W{k} 99'))
            self.assertEqual(file.read_text(),saved)
            self.assertIn('No changes',act('SUBMIT W1'))
            (d/'sample.w2.ode').write_text('changed')
            with self.assertRaisesRegex(ValueError,'snapshot'):
                act('SUBMIT W2')

    def test_earlier_choice_still_requires_submission_and_native_receipt(self):
        arch = {('Linux','x86_64'):'x86_64', ('Darwin','arm64'):'arm64'}.get(
            (suite.platform.system(),suite.platform.machine()))
        if not arch:
            self.skipTest('needs matching native execution')
        t=self.tasks[0]
        t['practice']={arch:'seed'}
        args=SimpleNamespace(**self.config,run_id=self.config['name'],cell_timeout=0,temperature=.2,x86_exec_script='')
        seed=(suite.ROOT/t['reference_solution']).read_bytes()
        for task,model,target,arm in workshop.jobs([t],['fake'],[arch],self.config['workshop'])[:2]:
            turns=iter(['PROVE line_end','WRITE\n```ode\nfn bad\n```\nSHOW','SUBMIT W1'])
            prompts=[]
            def chat(model,messages,*args,**kwargs):
                prompts.append(messages[-1]['content'])
                return next(turns),{'finish_reason':'stop','cost':0},0
            with tempfile.TemporaryDirectory() as td, patch.object(suite,'call_openrouter_hedged',chat), \
                    patch.object(suite,'run_tool',wraps=suite.run_tool) as calls:
                root=Path(td)
                cell=suite.run_cell(task,model,target,args,'',suite.BudgetGuard(1),root,
                    threading.BoundedSemaphore(2),arm=arm)
                self.assertIn('SUBMIT W1',prompts[-1])
                self.assertTrue(cell['strict_pass'])
                self.assertEqual(cell['native_status'],'pass')
                self.assertTrue(cell['verify2_pass'])
                self.assertEqual((root/(cell['cell_id']+'.ode')).read_bytes(),seed)
                self.assertEqual(sum('pack' in c.args[0] for c in calls.call_args_list),2)
                self.assertEqual(cell['actions'][-1]['chosen'],'W1')

    def test_seed_edit_proof_and_native_delivery(self):
        # Only the model replies are scripted. No live credit.
        arch = {('Linux','x86_64'):'x86_64', ('Darwin','arm64'):'arm64'}.get(
            (suite.platform.system(),suite.platform.machine()))
        if not arch:
            self.skipTest('needs matching native execution')
        cfg = self.config
        t = self.tasks[0]
        name = t['entry_fn']
        seed = forecast.starting(t,arch,t['expected_contract_id'])
        t['practice'] = {arch:seed}
        args = SimpleNamespace(**cfg, run_id=cfg['name'], cell_timeout=0, temperature=0.2, x86_exec_script='')
        first = next(i for i,s in enumerate((suite.ROOT/t['reference_solution']).read_text().splitlines(),1)
                     if 'for p in' in s)
        edit = f'EDIT {first} {first-1}\n```ode\n    if s.len == 0 {{ return 0 }}\n```\n'
        for task,model,target,arm in workshop.jobs([t],['fake'],[arch],cfg['workshop'])[:2]:
            turns = ['LOAD notes.md','ASM '+name,edit+'PROVE '+name,'SUBMIT']
            prompts = []
            def send(model, messages, *a, **kw):
                prompts.append(messages[-1]['content'])
                return turns[len(prompts)-1], {'finish_reason':'stop','cost':0}, 0
            with self.subTest(arm=arm), tempfile.TemporaryDirectory() as tmp, patch.object(suite,'call_openrouter_hedged',send):
                folder = Path(tmp)
                result = suite.run_cell(task,model,target,args,'',suite.BudgetGuard(10),folder,
                    threading.BoundedSemaphore(4),arm=arm,experience_mode='self-load',
                    experience_text='LOAD notes.md',experience_files={'notes.md':'A practice note.'})
                self.assertTrue(result['strict_pass'], [r.get('diagnostic_head') for r in result['rounds']])
                self.assertEqual(len(prompts),4)
                self.assertIn('A practice note.',prompts[1])
                self.assertIn('ret',prompts[2])
                self.assertNotIn('cyc/',prompts[2])
                self.assertIn('No delivery',prompts[3])
                for i in (0,3):
                    self.assertEqual('cycles/call' in prompts[i],arm=='forecast_w1')
                self.assertEqual(workshop.summary(result)['forecasts'],1)
                self.assertEqual(result['rounds_to_pass'],1)
                image = folder/(result['cell_id']+'.o')
                report = forecast.predict(image,t['id'],target,t['expected_contract_id'],practice=True)
                self.assertEqual(report,result['actions'][-2]['forecast'])
                self.assertNotEqual(forecast.feedback(report),seed)
                source = image.with_suffix('.ode')
                record = receipt.seal(t,target,folder/'accepted.o',source,image,result,result)
                self.assertEqual(record['sha256'],report['sha256'])
                self.assertEqual(set(record['estimates']),{k for k,v in receipt.TARGETS.items() if v==target})
                image.write_bytes(image.read_bytes()+b'x')
                with self.assertRaisesRegex(ValueError,'reproduction differs'):
                    receipt.seal(t,target,folder/'changed.o',source,image,result,result)

    def test_no_cache_does_not_hash_for_cache(self):
        with patch.object(suite, '_ref_cache_key', side_effect=AssertionError('computing unused key')):
            with patch.object(suite, 'run_tool',return_value=(1,'expected stop',0)):
                with self.assertRaisesRegex(SystemExit, 'expected stop'):
                    suite.check_references(self.tasks[:1],['x86_64'],None,use_cache=False)


if __name__ == '__main__':
    unittest.main()
