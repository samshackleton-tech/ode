"""A source assertion must reach the proof at the instruction where it holds."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main, mock

ROOT = Path(__file__).resolve().parents[1]
for folder in ('lang', 'proof-core'):
    sys.path.insert(0, str(ROOT/folder))

import hl_alloc
import hl_ast
import odec
import ode_audit
from elf_fixture import changed
import ode_unified
import prove

ARCHES = ('x86_64', 'arm64')
SCALAR = '''extern "C" fn same(x: vartime u64) -> vartime u64
    ensures result == x
    stack(0)
{
    BODY
}
'''
OUTPUT = '''spec fn wish(k: nat) -> [2]u8 { [k for i in 0..2] }
extern "C" fn same(out dst: [2]u8)
    ensures dst == wish(1)
    stack(0)
{
    BODY
}
'''


def raw(arch, instructions):
    return 'for '+arch+' asm {\n        '+'\n        '.join(instructions)+'\n    }'


def copy(arch):
    return 'mov rax, rdi' if arch == 'x86_64' else 'mov x0, x0'


class TestSites(TestCase):
    def compile(self, arch, body):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/'same.ode'
            with path.open('w') as f:
                f.write(SCALAR.replace('BODY', body))
            return odec.compile_info(str(path), 'same', target=arch)

    def pack(self, arch, body, source=SCALAR, *, fail=None, cache="0", expect_search=None):
        with TemporaryDirectory() as tmp:
            path, obj, pf = [Path(tmp)/('same.'+s) for s in ('ode', 'o', 'proof')]
            with path.open('w') as f:
                f.write(source.replace('BODY', body))
            proc = subprocess.run([sys.executable, '-B', str(ROOT/'lang/ode_tool.py'),
                                   'pack', str(path), '--fn', 'same', '--c-abi', '--target', arch,
                                   '--out', str(obj), '--verifier', 'both', '--json', '--show-search'],
                                  capture_output=True, text=True, env=dict(os.environ, ODE_PROOF_CACHE=cache))
            self.assertEqual(proc.returncode, int(fail is not None), proc.stdout+proc.stderr)
            data = json.loads(proc.stdout)
            if fail is not None:
                self.assertEqual(data['verdict'], 'no proof found', data)
                why = data['selected']
                self.assertEqual((why['pc'], why['site']['phase'], why['request']), (*fail, 'need entail'))
                self.assertFalse(obj.exists())
                self.assertFalse(pf.exists())
                return
            self.assertEqual(data['verdict'], 'shown')
            if expect_search:
                self.assertEqual(data['search'][data['symbol']]['source'], expect_search)
            self.assertEqual(set(data['verifiers']), {'odeverify', 'verify2'})
            self.assertTrue(all(v['ok'] for v in data['verifiers'].values()))
            self.assertFalse(pf.exists())
            with obj.open('rb') as f:
                blob = f.read()
            proof = ode_audit.embedded_proof(ode_audit.parse_elf64(blob))
            return blob, proof.decode().splitlines()

    def test_source_is_explicit(self):
        tool = str(ROOT/'lang/odec.py')
        proc = subprocess.run([sys.executable, '-B', tool], capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn('SOURCE.ode NAME --map', proc.stderr)
        for spelling in ('data NAME', 'fn NAME as', '--from'):
            self.assertNotIn(spelling, proc.stderr)
        with self.assertRaises(ode_unified.UnifiedErr):
            ode_unified.parse_unified('data names = 0, 1\n', src='bad.ode')

    def test_place_with_a_count_cannot_lose_its_body(self):
        for a in ARCHES:
            with self.subTest(a=a), self.assertRaisesRegex(SystemExit, 'place.*takes no label'):
                self.compile(a, raw(a, [copy(a), 'place n {', 'fact x == x + 1', '}', 'ret']))

    def test_needs_an_instruction(self):
        for a in ARCHES:
            for tag in ('place', 'check'):
                with self.subTest(a=a, tag=tag), self.assertRaisesRegex(SystemExit, 'no instruction'):
                    self.compile(a, raw(a, [copy(a), 'ret', tag+' {', 'fact x == x + 1', '}']))

    def test_same_declarations_in_both_compiler_views(self):
        for a in ARCHES:
            body = raw(a, ['check {', 'fact x == x', '}', copy(a), 'place {', 'fact x == x', '}', 'ret'])
            with self.subTest(a=a), TemporaryDirectory() as tmp:
                p = Path(tmp)/'same.ode'
                with p.open('w') as f:
                    f.write(SCALAR.replace('BODY', body))
                with mock.patch.object(odec, 'read_source', wraps=odec.read_source) as fetch:
                    info = odec.compile_info(str(p), 'same', target=a)
                    fetch.assert_called_once_with(str(p))
                sites = odec.places(str(p), 'same', target=a)
                self.assertEqual(info['places'][info['symbol']], sites)
                self.assertIn('check +0x0', sites)
                self.assertIn('place +0x'+('3' if a == 'x86_64' else '4'), sites)
                obj = p.with_suffix('.o')
                result = ode_audit.pack_verified(str(p), str(obj), fn_name='same', target=a, verifier='both')
                self.assertEqual(result['verdict'], 'shown', result)
                with obj.open('rb') as f:
                    packed = ode_audit.parse_elf64(f.read())
                original = ode_audit.parse_elf64(info['elf'])
                self.assertEqual(packed['by_name']['.text'][0]['body'], original['by_name']['.text'][0]['body'])
                for args in (('same', str(obj)), ('--all', tmp)):
                    with self.assertRaisesRegex(SystemExit, 'ode_tool.py pack'):
                        with mock.patch.object(sys, 'argv', ['odec', str(p), *args]):
                            odec.main()

    def test_entry_is_not_a_successor(self):
        for a in ARCHES:
            with self.subTest(a=a):
                plain, _ = self.pack(a, 'return x')
                for form in ('join invariant x == x\n    return x',
                             raw(a, ['place {', 'fact x == x', '}', copy(a), 'ret'])):
                    obj, proof = self.pack(a, form)
                    self.assertIn('check 0', proof)
                    self.assertIn('fact (bin == (name a0) (name a0))', proof[proof.index('check 0')+1:])
                    if form.startswith('join'):
                        self.assertNotEqual(obj, plain)
                        self.assertEqual(changed(obj, body=b''), changed(plain, body=b''))
                    self.pack(a, form.replace('x == x', 'x == x + 1'), fail=(0, 'check'))
                self.pack(a, raw(a, [copy(a), 'place {', 'fact x == x + 1', '}', 'ret']),
                          fail=(3 if a == 'x86_64' else 4, 'join-entry'))

    def test_first_visit_to_a_loop(self):
        body = 'while x == 1 invariant x == x decreases x { break }\n    return x'
        for a in ARCHES:
            with self.subTest(a=a):
                _, pf = self.pack(a, body)
                self.assertIn('check 0', pf)
                self.assertIn('place 0', pf)
                self.assertIn('decreases (name a0)', pf)
                self.pack(a, body.replace('x == x', 'x == 7'), fail=(0, 'check'))

    def test_join_keeps_the_authors_output_assertion(self):
        body = 'dst[0] := 1\n    join invariant dst[0..1] == wish(1)[0..1]\n    dst[1] := 1'
        for a in ARCHES:
            with self.subTest(a=a):
                _, pf = self.pack(a, body, OUTPUT)
                self.assertIn('wrote_pre a0 (index (call f0 (num 1)) (num 1))', pf)
                self.pack(a, body.replace('wish(1)', 'wish(7)'), OUTPUT,
                          fail=(10 if a == 'x86_64' else 8, 'join-entry'))

    def test_order_of_range_and_measure(self):
        lines = {'x86_64': ['mov r10, 1', 'mov byte ptr [rdi], r10b', 'mov byte ptr [rdi + 1], r10b'],
                 'arm64': ['mov x12, 1', 'strb w12, [x0, 0]', 'strb w12, [x0, 1]']}
        fields = ['wrote dst[.. 1] = wish(1)', 'decreases 1']
        for a, (load, first, second) in lines.items():
            with self.subTest(a=a):
                def form(items):
                    return raw(a, [load, first, 'place {', *items, '}', load, second, 'ret'])
                left = self.pack(a, form(fields), OUTPUT)
                right = self.pack(a, form(reversed(fields)), OUTPUT)
                self.assertEqual(left, right)
                self.assertIn('wrote_pre a0 (index (call f0 (num 1)) (num 1))', left[1])
                self.pack(a, form(reversed(fields)).replace('wish(1)', 'wish(7)'), OUTPUT,
                          fail=(10 if a == 'x86_64' else 8, 'loop-entry'))

    def test_only_supported_fields_reach_a_check(self):
        for line in ('wrote dst[.. 1] = wish(7)', 'keep rax', 'keep_slot 0', 'keep_vec xmm0', 'decreases 1'):
            with self.subTest(line=line), self.assertRaisesRegex(SystemExit, 'check'):
                prove.places('check +0x8 {\n    '+line+'\n}')
        for line in ('decreases 1', 'wrote dst[.. 1] = wish(7)'):
            with self.subTest(line=line), self.assertRaisesRegex(SystemExit, 'one|twice'):
                prove.places('place +0x8 {\n'+line+'\n'+line+'\n}')
        with self.assertRaisesRegex(SystemExit, 'entry'):
            prove.places('place +0x0 {\nwrote dst[.. 1] = wish(7)\n}')

    def test_whole_blocks(self):
        for text in ('fact x == 0', 'check +0x0 {\nfact x == 0', 'place +0x2 {\ncheck +0x4 {\n}', '}'):
            with self.subTest(text=text), self.assertRaisesRegex(SystemExit, 'place|check'):
                prove.places(text)

    def test_no_instruction_inserted_to_separate_proofs(self):
        body = 'let a = x\n    join invariant a == x\n    join invariant a <= x\n    return a'
        for a in ARCHES:
            with self.subTest(a=a):
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'same instruction'):
                    self.compile(a, body)
                one = self.compile(a, body.replace('\n    join invariant a <=', ', a <='))
                plain = self.compile(a, 'let a = x\n    return a')
                self.assertEqual(plain['elf'], one['elf'])

    def test_cached_contract_cannot_replace_the_requested_claims(self):
        body = 'join invariant x == x\n    return x'
        for a in ARCHES:
            with self.subTest(a=a), TemporaryDirectory() as cache:
                first = self.pack(a, body, cache=cache, expect_search='search')
                self.assertEqual(self.pack(a, body, cache=cache, expect_search='cache'), first)
                entry, = Path(cache).glob('*.proof')
                with entry.open('rb') as f:
                    whole = f.read()
                # This still proves the return value. Only the entry test is gone.
                with entry.open('wb') as f:
                    f.write(whole[whole.index(b'join 0'):])
                self.assertEqual(self.pack(a, body, cache=cache, expect_search='search'), first)
                with entry.open('rb') as f:
                    self.assertEqual(f.read(), whole)

    def test_measure_and_output_have_a_single_destination(self):
        loop = 'while x == 1 decreases x decreases x + 1 { break }\n    return x'
        with self.assertRaisesRegex(ode_unified.UnifiedErr, 'one .*measure'):
            self.compile('arm64', loop)
        inv = 'dst[0..1] == wish(1)[0..1]'
        for first, expected in ((inv+', '+inv, 'one output range'), (inv.replace('dst', 'tmp'), 'not an output')):
            body = f'var tmp: [2]u8\n    dst[0] := 1\n    join invariant {first}\n    dst[1] := 1'
            with self.subTest(first=first), self.assertRaisesRegex(ode_unified.UnifiedErr, expected):
                ode_unified.parse_unified(OUTPUT.replace('BODY', body), src='ranges.ode')

    def test_prefix_after_substitution(self):
        body = ('let hi = 1\n    dst[0] := 1\n    unroll i in 1..2 {\n'
                '        join invariant dst[0..hi] == wish(i)[0..hi]\n'
                '        dst[i] := 1\n    }')
        for a in ARCHES:
            with self.subTest(a=a):
                _, pf = self.pack(a, body, OUTPUT)
                self.assertIn('wrote_pre a0 (index (call f0 (num 1)) (num 1))', pf)

    def test_prefix_tracks_local_names(self):
        # The index and the value occur only in the assertion, not in later instructions.
        writes = [('dst', 'prefix', 'limit', 'wish(want)')]
        stmts = [hl_ast.LetStmt('keep', 'u64', hl_ast.Num(0, 1), False, 1), hl_ast.JoinStmt([], writes, 2)]
        seen = {}
        hl_alloc._backward_liveness(stmts, spec_tracked={'limit', 'want'}, on_def=seen.__setitem__)
        self.assertTrue({'limit', 'want'} <= seen['keep'])
        body = ('let hi = 0\n    dst[0] := 1\n    {\n        let hi = 1\n'
                '        join invariant dst[0..hi] == wish(hi)[0..hi]\n    }\n    dst[1] := 1')
        for a in ARCHES:
            with self.subTest(a=a):
                _, pf = self.pack(a, body, OUTPUT)
                self.assertIn('wrote_pre a0 (index (call f0 (num 1)) (num 1))', pf)

    def test_actual_back_edge_to_zero(self):
        code = {'x86_64': ('rdi', ['cmp rdi, 0', 'je @stop', 'sub rdi, 1', 'jmp @again', '@stop:', 'mov rax, rdi']),
                'arm64': ('x0', ['cmp x0, 0', 'b.eq @stop', 'sub x0, x0, 1', 'b @again', '@stop:'])}
        signature = SCALAR.replace('x: vartime u64', 'x: vartime u64 in 0..4').replace('result == x', 'result == 0')
        for a, (arg, lines) in code.items():
            with self.subTest(a=a):
                body = raw(a, ['@again:', 'place {', f'name n = {arg}', 'fact n <= 3', 'decreases n', '}', *lines, 'ret'])
                _, pf = self.pack(a, body, signature)
                self.assertIn('check 0', pf)
                self.assertIn('place 0', pf)
                self.assertIn('fact (bin >= (name n) (num 0))', pf)
                self.pack(a, body.replace('n <= 3', 'n <= 2'), signature, fail=(0, 'check'))
                self.pack(a, body.replace('decreases n', 'decreases n - 5'), signature, fail=(0, 'check'))

    def test_ill_placed_source(self):
        for a in ARCHES:
            with self.subTest(a=a), self.assertRaisesRegex(ode_unified.UnifiedErr, 'no path to this join'):
                self.compile(a, 'return x\n    join invariant x == 0')
        with self.assertRaisesRegex(SystemExit, 'names file data'):
            self.compile('x86_64', raw('x86_64', ['lea rax, [rip + #words]', 'ret']))


if __name__ == '__main__':
    main()
