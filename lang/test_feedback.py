"""The reason for a stop, the sampled question and a concrete run are distinct."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ode_tool as tool
import ode_unified
import prove
import refute_conc
from by_hash import by_hash


TARGETS = ('x86_64', 'arm64')
DIGIT = '''spec fn digit(c: nat) -> nat {
    if c < 48 { 0 } else if c <= 57 { 1 } else { 0 }
}
extern "C" fn classify(c: vartime u64 in 0..256) -> vartime u64 in 0..2
    ensures result == digit(c)
    stack(0)
{
    let n = select(c -% 48 < 10, 1, 0)
    return n
}
'''


class StopReports(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.src = Path(folder.name)/'sample.ode'

    def invoke(self, command, arch, source, limit):
        self.src.write_text(source)
        extra = ['--out', str(self.src.with_suffix('.o'))] if command == 'pack' else []
        env = dict(os.environ, ODE_PROOF_CACHE='0')
        if limit is not None:
            env['ODE_PROVE_MAX_ASKS'] = str(limit)
        result = subprocess.run([sys.executable, '-B', str(HERE/'ode_tool.py'), command,
                                 str(self.src), '--target', arch, '--json', '--verifier', 'both',
                                 '--search-summary', *extra], capture_output=True, text=True,
                                env=env)
        self.assertEqual(result.returncode, 1, result.stdout[:500]+result.stderr[-500:])
        return json.loads(result.stdout)

    def test_both_commands_put_search_counts_before_the_sample(self):
        for arch in TARGETS:
            for command in ('check', 'pack'):
                with self.subTest(arch=arch, command=command):
                    data = self.invoke(command, arch, DIGIT, 1)
                    self.assertEqual(data['verdict'], 'no proof found')
                    self.assertEqual(data['stop_cause'], 'search_limit')
                    lines = data['diagnostic'].splitlines()
                    self.assertIn('Search limit reached', lines[0])
                    self.assertIn('1 verifier', lines[1])
                    self.assertIn('sampled step', lines[2])
                    self.assertFalse(any(line.strip().startswith('need ') for line in lines))
                    self.assertNotIn('to raise', data['diagnostic'])
                    selected = data['selected']
                    self.assertTrue(selected['search_limited'])
                    self.assertTrue(selected['request'].startswith('need '))
                    self.assertTrue(data['search'])

    def test_counterexample_has_priority_over_a_search_sample(self):
        bad = DIGIT.replace('result == digit(c)', 'result == 1')
        for arch in TARGETS:
            with self.subTest(arch=arch):
                result = self.invoke('check', arch, bad, 1)
                self.assertEqual(result['stop_cause'], 'counterexample')
                self.assertEqual(result['verdict'], 'refused with a proof')
                self.assertTrue(result['selected']['search_limited'])
                text = result['diagnostic']
                self.assertTrue(text.startswith('refused with a proof'), text)
                self.assertLess(text.index('expected:'), text.index('sampled step'))
                self.assertIn('actual:', text)
                self.assertNotIn('no proof found', text)

    def test_selection_distinguishes_a_template_from_a_missing_definition(self):
        import ode_audit, odec
        self.src.write_text('inline fn first(c: u64) -> u64 { return c }\n'+DIGIT)
        for target in TARGETS:
            for fn, expected in [('first', 'inline fn first.*template.*caller'),
                                 ('fir', 'no function fir.*classify')]:
                for act in (lambda: tool.compile_source(str(self.src), [fn], target=target),
                            lambda: odec.compile_info(str(self.src), fn, target=target),
                            lambda: ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                                                           fn_name=fn, target=target, verifier='both')):
                    with self.subTest(arch=target, fn=fn), self.assertRaisesRegex(ValueError, expected):
                        act()

    def test_report_the_construct_in_the_source(self):
        part = '''extern "C" fn end(s: []vartime u8) -> vartime u64
    ensures result == s.len
    stack(0)
{ let part = s[1..s.len] return s.len }
'''
        for text, why in [(part, r's\[1\.\.s\.len\].*offset'),
                          ('const T: [8]u8 = [i for i in 0..8]\n'+DIGIT, 'const T.*table'),
                          ('const T: [8]u8 = [1 if i == 0 else 0 for i in 0..8]\n'+DIGIT,
                           'conditional value starts with `if`'),
                          (DIGIT.replace('return n', 'return 10 ** n'), r'\*\*.*power'),
                          (DIGIT.replace('vartime u64 in 0..2', 'void'), 'void.*omit')]:
            for target in TARGETS:
                with self.subTest(arch=target, why=why), self.assertRaisesRegex(ode_unified.UnifiedErr, why):
                    ode_unified.parse_unified(text, str(self.src), target=target)

    def test_lexical_context_does_not_swamp_a_return_or_hide_the_clause(self):
        facts = [('inherited', f'm1__read(a,{i}) == old{i}') for i in range(51)]
        facts.append(('maintains', 'n == m1__read(a,51)'))
        place = dict(line=8, instruction=44, place_facts=facts, writes=[])
        meta = dict(joins=[place], place_at={44:('joins',0)}, pretty_names={'m1__read':'spec.read'})
        row = dict(line=12, lowered_index=44, pc=88, file='sample.ode', asm='ret', hl_src='return n')
        info = dict(hl_meta=meta, frame=None, line_map=[row])
        reason = 'need below\nfs 0 101:1\nfs 255 101:-1\ngs -97 101:1\n'
        sample, arith = tool.format_source_diagnostic({'f':info}, 88, 'f', reason+'obligation returns',
                                                       search_limited=True)
        self.assertIn('sampled comparison', sample)
        self.assertNotIn('need below', sample)
        self.assertNotIn('lowered clauses', sample)
        self.assertEqual(arith['kind'], 'below')
        self.assertIn('97', sample)
        for limited in (False, True):
            with self.subTest(limited=limited):
                text, _ = tool.format_source_diagnostic({'f':info}, 88, 'f', reason+
                    'obligation join-merge maintains idx=51 pc=88', search_limited=limited)
                self.assertIn('n == spec.read(a,51)', text)
                self.assertIn('lexical context', text)
                self.assertIn('more', text)
                self.assertNotIn('m1__', text)
                self.assertNotIn('old25', text)
                self.assertEqual(len(tool._place_context(info, row)['facts']), 52)
                self.assertEqual(len(facts), 52)

    def test_repeated_join_is_identified_by_instruction_not_source_line(self):
        self.src.write_text('''extern "C" fn count(n: u64 in 0..10) -> u64
    ensures result == n*3
    stack(0)
{
    var x: u64 := 0
    unroll i in 0..3 {
        x := x + n
        join invariant x == (i+1)*n
    }
    return x
}
''')
        for arch in TARGETS:
            with self.subTest(arch=arch):
                _, (info,) = tool.compile_source(str(self.src), ['count'], target=arch)
                joins = info['hl_meta']['joins']
                self.assertEqual(len(joins), 3)
                pcs = [int(s,16) for s in re.findall(r'place \+0x([0-9a-f]+)',info['places'][info['symbol']])]
                self.assertEqual(len(set(pcs)), 3)
                first = joins[0]['place_facts'][0][1]
                idx, second = next((i,s) for i,(kind,s) in enumerate(joins[1]['place_facts'])
                                   if kind == 'maintains')
                self.assertNotEqual(first,second)
                reason = f'need entail\ngs -1\nobligation join-merge maintains idx={idx} pc={pcs[1]}'
                report, _ = tool.format_source_diagnostic({info['symbol']:info}, pcs[1], info['symbol'],
                                                          reason,target=arch)
                site = next(line for line in report.splitlines() if 'obligation site' in line)
                self.assertIn(second, site)
                sample, _ = tool.format_source_diagnostic({info['symbol']:info},pcs[1],info['symbol'],
                                                          reason,target=arch,search_limited=True)
                self.assertIn('sampled clause: '+second, sample)

    def test_two_joins_report_both_sets_of_clauses(self):
        for arch in TARGETS:
            for second, want in [('n == c', 'only in the second'), ('n <= c', 'same clauses')]:
                src = DIGIT.replace('return n',f'join invariant n <= c\n    join invariant {second}\n    return n')
                with self.subTest(arch=arch, second=second):
                    self.src.write_text(src)
                    with self.assertRaises(ode_unified.UnifiedErr) as caught:
                        tool.compile_source(str(self.src), ['classify'], target=arch)
                    msg = str(caught.exception)
                    self.assertIn('same instruction', msg)
                    self.assertIn(want, msg)
                    self.assertIn('one `join invariant`', msg)
                    self.assertNotIn('loop invariant', msg)
                    if second == 'n == c':
                        self.assertIn('only in the first', msg)
                        self.assertIn(second, msg)

    def test_loop_boundary_is_not_a_second_join(self):
        body = '''use score = "ops.ode"
extern "C" fn count(n: vartime u64 in 0..10) -> vartime u64
    ensures result == n
    stack(0)
{
    var p: u64 := 0
    join invariant score.weight(n) == p
    while p < n invariant p <= n decreases n-p { p := p+1 }
    return p
}
'''
        (self.src.parent/'ops.ode').write_text('spec fn weight(n:nat) -> nat { 0 }\n')
        body = by_hash(self.src.parent, body)
        self.src.write_text(body)
        for arch in TARGETS:
            with self.subTest(arch=arch), self.assertRaises(ode_unified.UnifiedErr) as caught:
                tool.compile_source(str(self.src), ['count'], target=arch)
            text = str(caught.exception)
            self.assertIn('same instruction', text)
            self.assertIn('loop invariant', text)
            self.assertIn('score.weight', text)
            self.assertNotIn('m1__', text)

    def test_statement_level_choices(self):
        for draft, want in [('const m: u64 = 48', ('file scope', '`let')),
                            ('assert c < 256', ('`assert`', '`join invariant')),
                            ('check c < 256', ('`check`', '`join invariant'))]:
            for arch in TARGETS:
                with self.subTest(arch=arch, draft=draft):
                    with self.assertRaises(ode_unified.UnifiedErr) as caught:
                        ode_unified.parse_unified(DIGIT.replace('let n',draft+'\n    let n'), 'digit.ode', target=arch)
                    for phrase in want:
                        self.assertIn(phrase,str(caught.exception))

    def test_join_cannot_borrow_a_later_return_case(self):
        joined = DIGIT.replace('return n', 'join invariant n == digit(c), n < 2\n    return n')
        for arch in TARGETS:
            with self.subTest(arch=arch):
                result = self.invoke('pack', arch, joined, None)
                self.assertEqual(result['stop_cause'], 'proof_stop')
                self.assertEqual(result['selected']['site']['phase'], 'join-merge')
                message = result['diagnostic']
                for part in ('later arrival', 'n == digit(c)', '(c) < 48', 'at the return',
                             'not at a join', 'one answer', 'helper'):
                    self.assertIn(part, message)
                self.assertNotIn('missing fact', message)
                # The check of the shared continuation on the first visit
                # can stop before any other path arrives.
                bare = self.invoke('pack', arch, joined.replace(', n < 2', ''), None)
                self.assertEqual(bare['selected']['site']['kind'], 'ceiling')
                self.assertIn('upper bound on the return value', bare['diagnostic'])
                self.assertNotIn('later arrival', bare['diagnostic'])

    def test_assuming_a_join_is_not_an_arrival(self):
        place = dict(line=6, instruction=3, place_facts=[('maintains', 'n == digit(c)')])
        info = dict(frame=None, line_map=[dict(line=7, file='a.ode', pc=12, lowered_index=3,
                                              hl_src='return n', asm='ret')], hl_meta={'joins': [place]})
        why = 'need below\ngs -48 7:1\nobligation join-entry assume idx=0 pc=12'
        text, _ = tool.format_source_diagnostic({'f':info}, 12, 'f', why)
        self.assertIn('shared continuation', text)
        self.assertNotIn('arriving path', text)

    def test_join_changes_the_obligation_not_the_order_or_instructions(self):
        import delivered, ode_audit, ode_canon, odec
        # Put the equation before an addition, not just before a return.
        addition = DIGIT.split('extern')[0]+'''spec fn count(c: nat, d: nat) -> nat { digit(c) + d }
extern "C" fn classify(c: vartime u64 in 0..256, d: vartime u64 in 0..256) -> vartime u64 in 0..257
    ensures result == count(c,d)
    stack(0)
{
    let n = select(c -% 48 < 10, 1, 0)
    return n + d
}
'''
        equations = (HERE.parent/'examples/reading/records.ode').read_text()
        hexdigit = equations[equations.index('spec fn nibble'):equations.index('spec fn digits')]+'''extern "C" fn classify(c: vartime u64 in 0..256) -> vartime u64 in 0..17
    ensures result == nibble(c)
    stack(0)
{
    let folded = select(c >= 97, c -% 32, c)
    let a = folded -% 65
    let d = c -% 48
    let letter = select(a < 6, folded -% 55, 16)
    let n = select(d < 10, d, letter)
    return n
}
'''
        obj = self.src.with_suffix('.o')
        for arch in TARGETS:
            def compile_text(source):
                self.src.write_text(source)
                order = ode_canon.canonicalize_ode(source, 'classify', target=arch)
                meta = odec.compile_info(str(self.src), 'classify', target=arch)
                code = delivered.parse_elf64(meta['elf'])['by_name']['.text'][0]['body']
                return order['contract_id'], code

            def deliver(cid):
                r = ode_audit.pack_verified(str(self.src), str(obj), target=arch,
                                            fn_name='classify', verifier='both')
                self.assertEqual(r['contract_b32'], cid)
                self.assertEqual(r['verdict'], 'shown')
                for name in ('odeverify', 'verify2'):
                    self.assertTrue(r['verifiers'][name]['ok'])

            for label, plain in [('digit', DIGIT), ('sum', addition), ('hex', hexdigit)]:
                with self.subTest(arch=arch, task=label):
                    cid, code = compile_text(plain)
                    deliver(cid)
                    data = obj.read_bytes()
                    self.assertEqual(data.count(code), 1)
                    # At c=58 the changed sequence counts a colon as a digit.
                    again, changed = compile_text(plain.replace(' < 10,', ' < 11,'))
                    self.assertEqual(again, cid)
                    self.assertNotEqual(code, changed)
                    self.assertEqual(len(code), len(changed))
                    obj.write_bytes(data.replace(code, changed))
                    bad = ode_audit.audit_binary(str(obj), contract=cid, verifier='both')
                    for name in ('odeverify', 'verify2'):
                        self.assertFalse(bad['verifiers'][name]['ok'])

                    clause = 'n == nibble(c), n < 17' if label == 'hex' else 'n == digit(c), n < 2'
                    joined = plain.replace('return n', f'join invariant {clause}\n    return n')
                    self.assertEqual(compile_text(joined), (cid, code))
                    if label == 'hex':
                        continue
                    explicit = joined.replace('let n = select(c -% 48 < 10, 1, 0)',
                                              'let small = select(c <= 57, 1, 0)\n    let n = select(c >= 48, small, 0)')
                    other, longer = compile_text(explicit)
                    self.assertEqual(other, cid)
                    self.assertNotEqual(longer, code)
                    deliver(cid)

    def test_limit_reports_the_counter_it_charged(self):
        # A different question at the same item depth does not reset it.
        p = prove.Prover('s', ['for f'], 'p', max_churn=1)
        with patch.object(prove.session, 'Session') as talk:
            talk.return_value.ask.return_value = 'need below\ngs 1\n'
            p.ask(['t ge'])
            with self.assertRaises(prove.GaveUp) as stop:
                p.ask(['t lt'])
        self.assertIn('without a new proof-depth maximum', str(stop.exception))
        text = prove.stopped_text('f','need below\ngs 1',p.runs,str(stop.exception))
        self.assertNotIn('to raise', text)
        self.assertNotIn('one goal', text)
        hint = tool._diagnostic_hint('refused: prover resource limit reached', 'arm64')
        self.assertNotIn('MAX_FACTS=0',hint)
        self.assertIn('invariant',hint)

    def test_probe_respects_an_offset_and_its_read_width(self):
        # The natural edge patterns start with a length of three. Pick
        # a compatible length AND offset before allocating the input.
        src = '''spec fn first(s: []u8, p: nat) -> nat
{
    if s[p] == 48 { 48 } else { s[p] }
}
extern "C" fn peek(s: []vartime u8, p: vartime u64) -> vartime u64
    requires p + 4 <= s.len
    ensures result == first(s,p)
    stack(0)
{
    return s[p]
}
'''
        for arch in TARGETS:
            for cond in ('p + 4 <= s.len', 's.len >= 4 + p', 'p + 3 < s.len'):
                with self.subTest(arch=arch, cond=cond):
                    def probe(impl):
                        self.src.write_text(impl.replace('p + 4 <= s.len', cond))
                        return tool.run_refute(str(self.src), ['peek'], cases=8, target=arch)[1]['peek']
                    good = probe(src)
                    self.assertEqual(good['status'], 'not refuted')
                    self.assertEqual(good['cases_run'], 8)
                    bad = probe(src.replace('return s[p]', 'return s[p+3]'))
                    self.assertEqual(bad['status'], 'FALSE')
                    self.assertLessEqual(bad['numbers']['p']+4, bad['numbers']['s_len'])
                    impossible = probe(src.replace('    ensures', '    requires s.len < 4\n    ensures'))
                    self.assertEqual(impossible['cases_run'], 0)
                    self.assertIn('no test result',refute_conc.format_refutation(impossible,'peek'))

    def test_probe_counts_and_status(self):
        def result(count, status='not refuted', **more):
            return refute_conc.format_refutation(dict(status=status,cases_run=count,**more), 'digit')
        self.assertIn('No admissible concrete cases ran; no test result.', result(0))
        self.assertIn('No mismatch in 1 concrete case; not a proof.', result(1))
        self.assertIn('No mismatch in 2 concrete cases; not a proof.', result(2))
        self.assertIn('inconclusive',result(3,'inconclusive',reason='interpreter limit'))
        self.assertNotIn('mismatch',result(3,'inconclusive',reason='interpreter limit'))
        failure = result(1,'FALSE',reason='different answer',input='c=58',expected=0,actual=1)
        self.assertIn('c=58',failure)
        self.assertIn('refused with a proof',failure)
        self.assertNotIn('No mismatch',failure)

    def test_register_pressure_names_full_frame_spill_set_and_stack_need(self):
        vec_src = '''extern "C" fn vec_press(a: [256]u8, out dst: [256]u8)
    ensures dst == a
    needs(x86_64: avx)
    stack(256)
{
    let v0: u32x4 = a.u32x4(0)
    let v1: u32x4 = a.u32x4(16)
    let v2: u32x4 = a.u32x4(32)
    let v3: u32x4 = a.u32x4(48)
    let v4: u32x4 = a.u32x4(64)
    let v5: u32x4 = a.u32x4(80)
    let v6: u32x4 = a.u32x4(96)
    let v7: u32x4 = a.u32x4(112)
    let v8: u32x4 = a.u32x4(128)
    let v9: u32x4 = a.u32x4(144)
    let v10: u32x4 = a.u32x4(160)
    let v11: u32x4 = a.u32x4(176)
    let v12: u32x4 = a.u32x4(192)
    let v13: u32x4 = a.u32x4(208)
    let v14: u32x4 = a.u32x4(224)
    let v15: u32x4 = a.u32x4(240)
    let v16: u32x4 = v0 ^ v1
    let v17: u32x4 = v2 ^ v3
    dst.u32x4(0) := v0 ^ v16
    dst.u32x4(16) := v1 ^ v17
    dst.u32x4(32) := v2
    dst.u32x4(48) := v3
    dst.u32x4(64) := v4
    dst.u32x4(80) := v5
    dst.u32x4(96) := v6
    dst.u32x4(112) := v7
    dst.u32x4(128) := v8
    dst.u32x4(144) := v9
    dst.u32x4(160) := v10
    dst.u32x4(176) := v11
    dst.u32x4(192) := v12
    dst.u32x4(208) := v13
    dst.u32x4(224) := v14
    dst.u32x4(240) := v15
}
'''
        parsed_x86 = ode_unified.parse_unified(vec_src, src='vec.ode', target='x86_64')
        parsed_arm = ode_unified.parse_unified(vec_src, src='vec.ode', target='arm64')
        # Zero spills on 32-register arm64; complete 4-declaration frame(x86_64) set on 16-register x86_64.
        self.assertNotIn('hl_err', parsed_arm['fns'][0]['impls']['arm64'])
        self.assertEqual(parsed_arm['fns'][0]['impls']['arm64']['hl_meta']['spills'], 0)
        err = parsed_x86['fns'][0]['impls']['x86_64']['hl_err']
        self.assertIn('4 declarations on the stack make every variable of fn `vec_press` fit', err)
        suggested = re.findall(r'line (\d+): `frame\(x86_64\) (let|var) (\w+)`', err)
        self.assertEqual(len(suggested), 4, err)
        # Applying the exact suggested `frame(x86_64)` set makes x86_64 fit in one shot.
        patched = vec_src
        for _, role, nm in suggested:
            patched = patched.replace(f'    {role} {nm}:', f'    frame(x86_64) {role} {nm}:', 1)
        ok_x86 = ode_unified.parse_unified(patched, src='vec.ode', target='x86_64')
        ok_arm = ode_unified.parse_unified(patched, src='vec.ode', target='arm64')
        self.assertNotIn('hl_err', ok_x86['fns'][0]['impls']['x86_64'])
        self.assertEqual(ok_arm['fns'][0]['impls']['arm64']['hl_meta']['spills'], 0)
        # Tight stack budget reports exact byte need vs contract `stack(16)`.
        tight = ode_unified.parse_unified(vec_src.replace('stack(256)', 'stack(16)'), src='vec.ode', target='x86_64')
        terr = tight['fns'][0]['impls']['x86_64']['hl_err']
        self.assertIn('no room for that many', terr)
        self.assertIn('contract says `stack(16)`', terr)


if __name__ == '__main__':
    unittest.main()
