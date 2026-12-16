"""Retain the proof of a private helper when packing renames specification binders."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode_tool, ode_audit, proof_cache, prove


HELPER = '''spec fn bump(word: nat) -> nat { (word+7) % 256 }
spec fn total(word: nat, count: nat) -> nat decreases count {
    if count == 0 { 0 } else { total(word,count-1) + bump((word+count-1)%256) }
}
fn sum(x: u8, n: trace u64<0..17>) -> u64<0..10000>
    ensures result == total(x,n)
{
    var acc: u64 := 0
    for i in 0..n invariant acc == total(x,i), acc <= i*255 {
        acc := acc + ((x+i+7)&255)
    }
    return acc
}
'''
ENTRY = '''extern "C" fn entry(x: u8, n: trace u64<0..17>) -> u64<0..10000>
    ensures result == total(x,n) stack(128)
{ return sum(x,n) }
'''


class Transfer(unittest.TestCase):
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
