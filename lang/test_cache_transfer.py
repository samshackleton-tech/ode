"""Retain the proof of a private helper when packing renames specification binders."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import delivered
import ode_tool, ode_audit, proof_cache, prove
from elf_fixture import changed as with_section


HELPER = '''spec fn bump(word: nat) -> nat { (word+7) % 256 }
spec fn total(word: nat, count: nat) -> nat decreases count {
    if count == 0 { 0 } else { total(word,count-1) + bump((word+count-1)%256) }
}
fn sum(x: u8, n: vartime u64 in 0..17) -> u64 in 0..10000
    ensures result == total(x,n)
{
    var acc: u64 := 0
    for i in 0..n invariant acc == total(x,i), acc <= i*255 {
        acc := acc + ((x+i+7)&255)
    }
    return acc
}
'''
ENTRY = '''extern "C" fn entry(x: u8, n: vartime u64 in 0..17) -> u64 in 0..10000
    ensures result == total(x,n) stack(128)
{ return sum(x,n) }
'''


class Transfer(unittest.TestCase):
    def test_parameter_names_cannot_relabel_the_output_or_loop_proof(self):
        program = '''spec fn single(x: nat, i: nat) -> nat { x }
spec fn repeat(x: nat) -> [8]u8 { [single(x,i) for i in 0..8] }
extern "C" fn fill(out DEST: [8]u8, BYTE: vartime u64 in 0..256) -> vartime u64
    ensures DEST == repeat(BYTE), result == BYTE
    stack(0)
{
    for i in 0..8 invariant DEST[0..i] == repeat(BYTE)[0..i] {
        DEST[i] := BYTE
    }
    return BYTE
}
'''
        for target in ('arm64', 'x86_64'):
            baseline = None
            for dest, byte in [('dst', 'v'), ('buf', 'v'), ('arg', 'number'),
                               ('dst', 'name'), ('dst', 'call'), ('dst', 'bin'),
                               ('dst', 'place'), ('buf', 'fact'), ('buf', 'wrote'),
                               ('dst', 'wrote_pre'), ('dst', 'repeat'), ('repeat', 'n'),
                               ('dst', 'fill'), ('dst', 'x8'), ('dst', 'r9')]:
                with self.subTest(target=target, dest=dest, byte=byte), tempfile.TemporaryDirectory() as td:
                    path, lib = Path(td)/'fill.ode', Path(td)/'fill.o'
                    path.write_text(program.replace('DEST', dest).replace('BYTE', byte))
                    def pack(search=None):
                        r = ode_audit.pack_verified(str(path), str(lib), target=target,
                                                    verifier='both', search=search)
                        self.assertEqual(r['verdict'], 'shown')
                        return lib.read_bytes()

                    check, hits = prove.SearchCounts(), prove.SearchCounts()
                    with patch.dict(os.environ, ODE_PROOF_CACHE=td):
                        r = ode_tool.run_check(str(path), ['fill'], target=target, verifier='both', search=check)
                        self.assertEqual(r['verdict'], 'shown')
                        self.assertTrue(check['fill']['saved'])
                        obj = pack(hits)
                    hit, = hits.values()
                    self.assertEqual(hit['cache_key'], check['fill']['cache_key'])
                    self.assertEqual(hit['source'], 'cache')
                    self.assertEqual(hit['attempts'], [])
                    with patch.dict(os.environ, ODE_PROOF_CACHE='0'):
                        self.assertEqual(pack(), obj)

                    # If a proof names the register like an argument, only
                    # the fresh spelling of that proof binder may differ.
                    if byte == ('x8' if target == 'arm64' else 'r9'):
                        proof = delivered.proof_of(lib)
                        self.assertIn(f'name _{byte} {byte}\n'.encode(), proof)
                        obj = with_section(obj, body=proof.replace(('_' + byte).encode(), byte.encode()))
                    if baseline is None:
                        baseline = obj
                    self.assertEqual(obj, baseline)

    def test_append_then_pack_reuses_the_actual_helper_proof(self):
        for target in ('arm64','x86_64'):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as td, patch.dict(os.environ, ODE_PROOF_CACHE=td):
                src=Path(td)/'in.ode';obj=Path(td)/'out.o'
                src.write_text(HELPER)
                helper=prove.SearchCounts()
                verdict=ode_tool.run_check(str(src),['sum'],target=target,as_helper=True,verifier='both',search=helper)
                self.assertEqual(verdict['verdict'],'shown',verdict.get('diagnostic'))
                self.assertTrue(helper['sum']['saved'])
                def pack(text):
                    src.write_text(text+ENTRY)
                    search=prove.SearchCounts()
                    result=ode_audit.pack_verified(str(src),str(obj),fn_name='entry',target=target,
                                                   c_abi=True,verifier='both',search=search)
                    self.assertEqual(result['verdict'],'shown')
                    row, = [r for r in search.values() if r['function']=='sum']
                    return row, obj.read_bytes()
                hit, hot=pack(HELPER)
                self.assertEqual(hit['cache_key'],helper['sum']['cache_key'])
                self.assertEqual(hit['source'],'cache')
                self.assertEqual(hit['attempts'],[])
                renamed,_=pack(HELPER.replace('word','scalar').replace('count','limit'))
                self.assertEqual(renamed['source'],'cache')
                changed,_=pack(HELPER.replace('+7','+8'))
                self.assertEqual(changed['source'],'search')
                self.assertNotEqual(changed['cache_key'],hit['cache_key'])
                with patch.dict(os.environ, ODE_PROOF_CACHE='0'):
                    fresh, cold=pack(HELPER)
                    self.assertEqual(fresh['source'],'search')
                    self.assertEqual(hot,cold)


if __name__=='__main__':
    unittest.main()
