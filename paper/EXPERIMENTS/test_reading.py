"""Check six independently selected orders and use them to read their own evidence.

    python3 -B paper/EXPERIMENTS/test_reading.py

Build SoundTop, the producer and both verifier binaries first. Native tests
need Linux x86-64 with AVX or Apple Silicon. No model calls, timing or scoring.
"""
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parents[1]/'examples'/'reading'
sys.path[:0] = [str(HERE),str(EXAMPLE)]
import forecast_use as use
import receive


class ReadingTests(unittest.TestCase):
    def test_dependency_control(self):
        lines = [f"'{line.split()[-1]}' depends on axioms: [propext]"
                 for line in (EXAMPLE/'Reading.lean').read_text().splitlines()
                 if line.startswith('#print axioms ')]
        receive.check_dependencies(lines)
        with self.assertRaisesRegex(ValueError,'incomplete'):
            receive.check_dependencies(lines[:-1])
        lines[0] = lines[0].replace('[propext]', '[propext, extra]')
        with self.assertRaisesRegex(ValueError,'additional assumption'):
            receive.check_dependencies(lines)

    def test_six_orders(self):
        _, tasks, _ = use.receipt.matrix()
        registration, sources = use.study_inputs(tasks)
        self.assertEqual(len(sources),14)
        self.assertEqual(set(receive.ORDERS),{t['id'] for t in tasks})
        local = use.platform_target()
        receive.build()
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            entries, images = {}, {}
            for arch in ('x86_64','arm64'):
                objects = []
                for task in tasks:
                    name = task['id']
                    src = (use.suite.ROOT/task['reference_solution'] if name=='blake3_block'
                           else EXAMPLE/'blocks.ode')
                    obj = base/(name+'-'+arch+'.o')
                    made = use.ode_audit.pack_verified(str(src),str(obj),fn_name=task['entry_fn'],
                        target=arch,c_abi=True,verifier='both',stores=[str(use.suite.ROOT/'std')])
                    self.assertEqual(made['verdict'],'shown')
                    self.assertEqual(made['contract_b32'],use.suite.expected_contract_id_for(task,arch))
                    objects.append((name,obj))
                accepted, stopped = receive.receive(arch,objects,base,test=True)
                self.assertEqual(len(accepted),6)
                self.assertEqual(stopped,26)
                if arch!=local:
                    continue
                for task,(name,obj) in zip(tasks,objects,strict=True):
                    folder = base/name
                    folder.mkdir()
                    raw = obj.read_bytes()
                    entries[name] = use.load(folder,task,arch,raw)
                    images[name] = raw
                    status, detail = use.suite.run_native_test(obj,task,arch,None,None)
                    self.assertEqual(status,'pass',detail)
            probe = use.Reader(entries)
            probe.pins(registration,sources)
            for task in tasks:
                probe.inspect(images[task['id']],use.suite.expected_contract_id_for(task,local))
            self.assertEqual(probe.calls['pins'],len(sources))
            self.assertEqual(probe.calls['objects'],len(tasks))
            self.assertGreater(probe.calls['eligible_ends'],0)
            for name in receive.ORDERS:
                self.assertGreater(probe.calls[name],0)
            bad = base/'bad'
            bad.mkdir()
            pair = next(t for t in tasks if t['id']=='cancel_pair')
            use.controls(entries,bad,pair,local,images['cancel_pair'],registration,sources)
            print(local,'reader calls:',dict(sorted(probe.calls.items())))


if __name__=='__main__':
    unittest.main()
