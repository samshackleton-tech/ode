"""The received statement and certificate must be the files actually replayed."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase, main, mock

CORE = Path(__file__).resolve().parent
ROOT = CORE.parent
sys.path.insert(0, str(ROOT/'lang'))
import ode_audit as audit
from elf_fixture import changed
import ode_canon
import ode_lib
import ode_proof_view
import proof_cache
import prove
import session
import statement

SOURCE = '''extern "C" fn twice(x: u64 in 0..8) -> u64 in 0..15
    ensures result == x + x
    stack(0)
{
    return x + x
}
'''
ENGINES = ('odeverify', 'verify2')


def read(path):
    with path.open('rb') as f:
        return f.read()


def put(path, data):
    with path.open('wb') as f:
        f.write(data)
    return str(path)


def run(cmd, data=b''):
    reply = subprocess.run(cmd, input=data, capture_output=True)
    if b'PANIC' in reply.stderr:
        raise AssertionError(reply.stderr[:200])
    return reply.returncode, reply.stdout + reply.stderr


def sample(arch, d):
    src = put(d/'twice.ode', SOURCE.encode())
    obj = d/'twice.o'
    r = audit.pack_verified(src, str(obj), target=arch, c_abi=True, verifier='both')
    if r['verdict'] != 'shown':
        raise AssertionError(r['errors'])
    cid = 'je3hblo3rjjgmzb7b6hsfg2y3xpxda3hmlrz6h5dfkpkz43r2wmq'
    name = 'accord_'+cid
    if r['symbol'] != name:
        raise AssertionError(r['symbol'])
    spec = ode_canon.bind_symbol(r['canonical_ocl'], name)
    st = ('\n'.join(statement.statement(spec, [(str(obj), name)]))+'\n').encode()
    proof = audit.read_proof(obj)
    head, body = proof.split(b'\n', 1)
    if not (head == ('for '+name).encode() and body.startswith(b'd ') and body.splitlines()[-1].startswith(b'q ')):
        raise AssertionError(proof)
    return SimpleNamespace(st=st, proof=proof, head=head+b'\n', body=body, obj=obj, name=name,
                           cid=cid, canonical=r['canonical_ocl'], arch=arch,
                           table=statement.TABLES[r['target']])


def files(x, folder, st, pf):
    args = [x.table, put(folder/'job.statement', st), put(folder/'job.proof', pf)]
    return [run(cmd+args) for cmd in ([audit._find_odeverify(None)], audit._find_verify2(),
               [session.EXE, '--locate'], [session.EXE, '--locate', '--only', x.name],
               [session.EXE, '--outline', x.name, '-'])]


class Records:
    @classmethod
    def setUpClass(cls):
        folder = TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.x = sample(cls.arch, Path(folder.name))

    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.d = Path(folder.name)

    def test_complete_files(self):
        x = self.x
        control = files(x, self.d, x.st, x.proof)
        self.assertTrue(all(rc == 0 and out.startswith((b'shown', b'items ')) for rc, out in control), control)
        for end in (b'\n', b'\r\n'):
            def pad(data):
                return end + b'  ' + data[:-1].replace(b' ', b'   ').replace(b'\n', b'  '+end+end+b' ')+b'  '
            for final in (b'', end):
                self.assertEqual(files(x, self.d, pad(x.st)+final, pad(x.proof)+final), control)
                self.assertEqual(statement.table_for(self.d/'job.statement'), x.table)
        # The argument and both references to it use letters beyond ASCII.
        for name in ('δ数'.encode(), b'a\xef\xbf\xbd'):
            self.assertEqual(files(x, self.d, x.st.replace(b'a0', name), x.proof), control)
        for rc, out in files(x, self.d, x.st.replace(b'a0', b'a\xff'), x.proof):
            self.assertNotEqual(rc, 0, out)
        bad = files(x, self.d, x.st, x.proof.replace(b'd 7 ', b'd 6 ', 1))
        self.assertTrue(all(rc == 1 and b'arithmetic' in out for rc, out in bad), bad)

    def test_piece_needs_pairs_of_hex_digits(self):
        x = self.x
        for raw, ok in ((b'0aFf', True), (b'00', True), (b'', False), (b'0', False),
                        (b'+1', False), (b'00+A', False), (b'0g', False)):
            with self.subTest(field=raw):
                st = b'piece 16 ' + raw + b'\n' + x.st
                replies = files(x, self.d, st, x.proof)
                self.assertEqual([rc == 0 for rc, _ in replies], [ok] * len(replies), replies)

    def test_record_characters(self):
        x = self.x

        def stop(st, proof):
            for rc, out in files(x, self.d, st, proof):
                self.assertTrue(rc and b'ASCII space' in out, (rc, out[:120]))
        for c in (b'\r', b'\t', b'\v', b'\f', b'\x00', b'\x7f', b'\xc2\x85', b'\xc2\xa0',
                  b'\xe2\x80\xa8', b'\xe2\x80\xa9', b'\xe3\x80\x80'):
            stop(x.st, c+x.proof)
            stop(x.st, x.proof[:-1]+c)
            stop(x.st, x.proof.replace(b'q 0 ', b'q'+c+b'0 ', 1))
            stop(x.st.replace(b'(name ', b'(name'+c, 1), x.proof)
        stop(x.st.replace(b'fn ', b'f\rn ', 1), x.proof)
        stop(x.st, x.proof.replace(b'd 7 ', b'd 0\r7 ', 1))
        stop(x.st, x.proof.replace(b'\n', b'\r\r\n', 1))

    def test_controls_cannot_form_names(self):
        # A matching spelling on both sides must not make a control part
        # of a name. This differs from a well-formed Unicode name.
        x = self.x
        for middle in (b'\r', b'\t', b'\0', b'\xe2\x80\xa8'):
            bad = b'a'+middle+b'b'
            st, pf = (raw.replace(x.name.encode(), bad) for raw in (x.st, x.proof))
            for rc, out in files(x, self.d, st, pf):
                self.assertTrue(rc and b'ASCII space' in out, (rc, out[:120]))

    def test_separator_set(self):
        x = self.x
        bad = [*range(32), *range(127, 161), 0x1680, *range(0x2000, 0x200b),
               0x2028, 0x2029, 0x202f, 0x205f, 0x3000]
        for n in bad:
            with self.assertRaisesRegex(ValueError, 'ASCII space'):
                statement.record_text(['q'+chr(n)])
            if n == 10:  # In a file this would start a new record.
                continue
            args = [x.table, put(self.d/'in.statement', x.st),
                    put(self.d/'in.proof', x.proof[:-1]+chr(n).encode())]
            for engine in ([audit._find_odeverify(None)], audit._find_verify2()):
                rc, out = run(engine+args)
                self.assertTrue(rc and b'ASCII space' in out, (n, rc, out[:120]))

    def test_step_closes_declaration(self):
        x = self.x
        # A complete step closes its declaration block. A later field must
        # not reach back across the step to the preceding place or check.
        for decl, late in ((b'place 1\n', b'keep\n'), (b'check 1\n', b'fact (num 0)\n')):
            raw = x.head+decl+x.body
            self.assertTrue(all(rc == 0 for rc, _ in files(x, self.d, x.st, raw)))
            for rc, out in files(x, self.d, x.st, raw+late):
                self.assertTrue(rc and b'outside' in out, (rc, out[:120]))

    def question(self, raw, fields, steps, pc):
        x = self.x
        st = put(self.d/'q.statement', raw)
        head = ['for '+x.name, *fields]
        pf = put(self.d/'q.proof', statement.record_text(head+steps).encode())
        where, name, why = prove.locate(st, pf, only_fn=x.name)
        self.assertEqual((where, name), (pc, x.name), why)
        self.assertTrue(why.startswith('need entail\n'), why)
        answers = []
        for flag in (False, True):
            q = session.Session(st, head, x.name, only=True, with_pc=flag)
            try:
                answers.append(q.ask(steps))
            finally:
                q.close()
        plain, tagged = answers
        self.assertTrue(plain.startswith('need entail\n'), plain)
        self.assertEqual(prove.parse_reply(plain).at_pc, -1)
        self.assertEqual(prove.parse_reply(tagged).at_pc, pc)
        self.assertEqual(tagged.replace(f'at {pc}\n', '', 1), plain)

    def test_result_interval_records(self):
        x = self.x
        # The original 2*x proof ends after checking the upper bound.
        # A positive floor is false at x=0. It must be a new obligation,
        # in the same place in verification and in diagnostic replay.
        upper = b'retbelow 15'
        both = upper + b'\nretfrom 1'
        self.assertIn(upper, x.st)
        stronger = files(x, self.d, x.st.replace(upper, both), x.proof)
        for rc, out in stronger:
            self.assertEqual(rc, 1, out)
        for _, out in stronger[2:4]:
            self.assertIn(b'obligation returns floor', out)
        # A malformed record cannot instead be an ignored or overwritten
        # constraint. Check the parser, not just refusal of the proof.
        for records in (b'retfrom 0', b'retfrom 01', b'retfrom -1', b'retfrom 0x1',
                        b'retfrom 18446744073709551616', b'retbelow 015',
                        both + b'\nretfrom 2', upper + b'\n' + upper,
                        b'retfrom 1\n' + upper, upper + b'\nretfrom 15',
                        upper + b'\nretfrom 16', upper + b'\nreturns (num 1)',
                        upper + b'\nresult v'):
            with self.subTest(records=records):
                lean, rust, *_ = files(x, self.d, x.st.replace(upper, records), x.proof)
                self.assertEqual(lean[0], 2, lean)
                self.assertTrue(rust[0] and b'proof ended' not in rust[1], rust)
        for st, pf in ((x.st.replace(b'returns ', b'retfrom 1\nreturns '), x.proof),
                       (x.st, x.head + b'retfrom 1\n' + x.body)):
            for rc, out in files(x, self.d, st, pf):
                self.assertNotEqual(rc, 0, out)

    def replay(self, statement_text, proof_body, expected):
        x = self.x
        st = ('fn '+x.name+'\n'+('machine arm64\n' if x.arch == 'arm64' else '')+statement_text).encode()
        for i, (rc, out) in enumerate(files(x, self.d, st, x.head+proof_body.encode())):
            with self.subTest(reader=i):
                self.assertNotIn(b'panicked', out)
                self.assertIn(rc, (0,) if expected else (1, 2), out[:200])

    def test_place_equation_uses_values_not_spelling(self):
        # Keep the result only by the clause, not by saving its register.
        # Both calls on the right evaluate to a number in this state.
        arm = self.arch == 'arm64'
        regs = prove.REGISTERS_ARM if arm else prove.REGISTERS
        code, pc = (('i 0 4 .movi .x0 4\ni 4 8 .ret\n', 4) if arm else
                    ('i 0 7 .mov 64 (.reg .rax) (.imm 4)\ni 7 8 .ret\n', 7))
        st = code+'arg s bytes 4\nreturns (num 4)\nstack 0\ndef four = (num 4)\n'
        for kind in ('join', 'place'):
            head = f'{kind} {pc}\nkeep '+' '.join(regs[1:])+f'\nname n {regs[0]}\n'
            for val in ('(num 4)', '(call len (name s))', '(call four)'):
                with self.subTest(kind=kind, value=val):
                    body = head+f'fact (bin == (name n) {val})\n'
                    self.replay(st, body, True)
                    self.replay(st.replace('returns (num 4)', 'returns (num 5)'), body, False)
                    self.replay(st, body.replace('==', '<'), False)

    def test_place_facts_compare_numbers_in_the_local_scope(self):
        arm = self.arch == 'arm64'
        code = 'i 0 4 .ret\n' if arm else 'i 0 1 .ret\n'
        head = 'check 0\n'
        shadow = head+'name s '+('x0' if arm else 'rax')+'\n'
        st = code+'arg s bytes 4\nstack 0\n'
        for clause in ('== (call len (name s)) (num 4)', '< (index (name s) (num 0)) (num 256)'):
            with self.subTest(clause=clause):
                fact = f'fact (bin {clause})\n'
                self.replay(st, head+fact, True)
                self.replay(st, shadow+fact, False)
        for arg in ('bytes 4', 'fixed 4', 'out 4', 'inout 4'):
            with self.subTest(arg=arg):
                job = st.replace('bytes 4', arg)
                fact = 'fact (bin == (name s) (name s))\n'
                self.replay(job, shadow+fact, True)
                self.replay(job, head+fact, False)
        self.replay(st+'def word = (num 4)\n', head+'fact (bin == (call word) (num 4))\n', False)

    def test_statement_names_its_entry_assumptions(self):
        code = 'i 0 4 .ret\n' if self.arch == 'arm64' else 'i 0 1 .ret\n'
        st = code+'arg x number\nstack 0\n'
        self.replay(st+'linpre 0 x 1\n', '', True)
        self.replay(st+'linpre 0 absent 1\n', '', False)
        # Source requires clauses travel as bounds and linear rows.
        self.replay(st+'requires (bin >= (name x) (num 0))\n', '', False)

    def test_argument_and_register_names(self):
        arm = self.arch == 'arm64'
        st = ('i 0 4 .ret\n' if arm else 'i 0 1 .ret\n')+'stack 0\n'
        v, reg = ('v31', 'x0') if arm else ('zmm31', 'rax')
        self.replay(st+'arg s fixed 4\nlinpre 0 s 1\n', '', True)
        mov = 'i 0 4 .movi .x0 4\ni 4 8 .ret\n' if arm else 'i 0 7 .mov 64 (.reg .rax) (.imm 4)\ni 7 8 .ret\n'
        self.replay(mov+'result y\nstack 0\n', '', True)
        self.replay(mov+f'result y\nretreg {reg}\nstack 0\n', '', False)
        for extra, ok in [(f'keepsvec {v}', True), (f'keeps_vec {v}', False),
                          ('arg s bytes n\narg n number', True),
                          ('arg s bytes n', False), ('arg s bytes n\narg n fixed 4', False),
                          ('arg s number\narg s number', False),
                          ('arg x number\narg y number\nhidden x\nhidden y', True),
                          ('arg x number\narg y number\nhidden x y', False),
                          ('\n'.join(f'arg n{i} number' for i in range(9)), False)]:
            with self.subTest(extra=extra):
                self.replay(st+extra+'\n', '', ok)

    def test_lines_that_no_source_program_gives(self):
        # Ode has no arrays described by an expression, no tables of addresses, no bounds on numbers
        # in memory and no conditional needs. Each verifier must refuse such a line, not skip it.
        arm = self.arch == 'arm64'
        st = ('i 0 4 .ret\n' if arm else 'i 0 1 .ret\n')+'arg n number\narg t fixed 8\nstack 0\n'
        self.replay(st, '', True)
        for line in ('arg v valarray n 1 4', 'valspec t i (num 0)', 'lanes t n', 'mbelow t 0 5',
                     'needsif sha2 n 1' if arm else 'needsif avx n 1'):
            with self.subTest(line=line):
                self.replay(st+line+'\n', '', False)

    def test_driver_checks_entry_and_result_before_reporting_success(self):
        mov = ('i 0 4 .mov .x0 .x1\ni 4 8 .ret\n' if self.arch == 'arm64' else
               'i 0 3 .mov 64 (.reg .rax) (.reg .rsi)\ni 3 4 .ret\n')
        args = 'arg a number\narg b number\nhidden a\nstack 0\n'
        for extra, ok in [('result r\nresultdep a', True), ('result r\nresultdep b', False),
                          ('resultdep a', False), ('fndecreases a', False), ('stackbits 4 a 0 1', False)]:
            with self.subTest(extra=extra):
                st = mov+args+extra+'\n'
                self.replay(st, '', ok)
                x = self.x
                cmd = [session.EXE, '--only', x.table, str(self.d/'job.statement'),
                       str(self.d/'job.proof'), x.name]
                rc, answer = run(cmd)
                self.assertEqual(rc, 0, answer)
                self.assertEqual(answer.startswith(b'shown\n'), ok, answer)
        source = ('.x1', '.x0') if self.arch == 'arm64' else ('.rsi', '.rdi')
        self.replay(mov.replace(*source)+args+'result r\nresultdep a\n', '', False)

    def test_vector_place_consumes_no_arithmetic(self):
        arm = self.arch == 'arm64'
        regs = prove.REGISTERS_ARM if arm else prove.REGISTERS
        code = (('i 0 4 .movi .x0 4\ni 4 8 .ret\n' if arm else
                 'i 0 6 needs=avx512 .zpxord 0 0 0\ni 6 7 .ret\nneeds avx512\n')+
                'stack 0\ndef empty i = (list)\ndef zero i = (list (call word (num 0)))\n')
        if not arm:
            with_change = code.replace('.zpxord 0', '.zpxord 31')
            self.replay(with_change, '', True)
            self.replay(with_change+'keepsvec zmm31\n', '', False)
        self.replay(code, 'join 1\ncell -1 i (call word (num 0))\n', False)
        for kind in ('join', 'place'):
            with self.subTest(kind=kind):
                head = f'{kind} {4 if arm else 6}\nkeep '+' '.join(regs)+'\n'
                self.replay(code, head, True)
                self.replay(code, head+'lane j = (call empty (name j))\n', False)
                if not arm:  # The sixteen-lane clause needs a ZMM register.
                    lane = head+'lane j zmm0 = (call zero (name j))\n'
                    self.replay(code, lane, True)
                    self.replay(code, lane+'k 0\n', False)
                    self.replay(code, lane+'t next\n', False)

    def test_return_question_site(self):
        x = self.x
        arm = x.arch == 'arm64'
        add, ret = (0, 4) if arm else (3, 6)
        body = x.body.decode().splitlines()
        # Two deductions at the add, then one at the return bound.
        stop = [i+1 for i, s in enumerate(body) if s.startswith('q ')]
        self.assertEqual(len(stop), 3)
        prefix, last = body[:stop[1]], body[stop[1]:]
        self.question(x.st, [], body[:stop[0]], add)
        last_d = [s for s in last if s.startswith('d ')]
        last_q = [s for s in last if not s.startswith('d ')]
        nd = sum(1 for s in prefix + last_d if s.startswith('d '))
        d_cut = 'd 0 0:-1' if arm else 'd 0 7:-1'
        split = prefix + last_d + [d_cut, 't split', f'k {nd}']
        self.question(x.st, [], split, ret)
        self.question(x.st, [], split + last_q, ret)
        self.question(x.st, [], prefix, ret)

    def test_place_question_site(self):
        arm = self.x.arch == 'arm64'
        ret = 4 if arm else 6
        regs = prove.REGISTERS_ARM if arm else prove.REGISTERS
        steps = self.x.body.decode().splitlines()
        q_idxs = [i for i, l in enumerate(steps) if l.startswith('q ')]
        prefix = steps[:q_idxs[1]+1]
        fact = 'fact (bin < (bin + (name a0) (name a0)) (num 15))'
        for fields, body, pc in [(['check 0', fact], [], 0),
                                 ([f'check {ret}', fact], prefix, ret),
                                 ([f'join {ret}', 'keep '+' '.join(regs), fact], prefix, ret)]:
            with self.subTest(site=fields[0]):
                self.question(self.x.st, fields, body, pc)

    def test_output_question_site(self):
        # The input number can only be zero. Check its double as a literal
        # list and as a list whose elements are proved one at a time.
        if self.x.arch == 'arm64':
            code = 'machine arm64\ni 0 4 .movi .x2 0x0\ni 4 8 .strb .x2 .x0 0x0\ni 8 12 .ret\n'
            ret = 8
        else:
            code = 'i 0 3 .mov 8 (.mem .rdi 0x0) (.imm 0x0)\ni 3 4 .ret\n'
            ret = 3
        head = ('fn '+self.x.name+'\n'+code+'arg a0 out 1\narg a1 number\nbelow a1 1\nhidden a1\n'
                'ensures a0 (num 0) (num 1) ')
        for expr in ['(list (bin + (name a1) (name a1)))\nstack 0\n',
                     '(call zeros (name a1))\nstack 0\ndef zeros k = (each (bin + (name k) (name k)) i (num 0) (num 1))\n']:
            with self.subTest(expr=expr):
                self.question((head+expr).encode(), [], [], ret)

    def test_join_needs_stack_pointer(self):
        x = self.x
        arm = x.arch == 'arm64'
        ret = 4 if arm else 6
        regs = prove.REGISTERS_ARM if arm else prove.REGISTERS
        proof = x.head+f'join {ret}\nkeep '.encode()
        good = proof+' '.join(regs).encode()+b'\n'+x.body
        self.assertTrue(all(rc == 0 for rc, _ in files(x, self.d, x.st, good)))
        bad = proof+' '.join(regs[:4]+regs[5:]).encode()+b'\n'+x.body
        for i, (rc, out) in enumerate(files(x, self.d, x.st, bad)):
            with self.subTest(path=i):
                self.assertEqual(rc, 1)
                self.assertIn(b'keep must include the stack pointer', out)

    def test_row_width_and_scope(self):
        # Compare the split and call readers on sparse `d` row definitions.
        # The last in-scope variable is the data address. Malformed sparse
        # rows fail at parse time *before* scope checking.
        x = self.x
        arm = self.arch == 'arm64'
        n = len(prove.REGISTERS_ARM if arm else prove.REGISTERS) + 1
        machine = 'machine arm64\n' if arm else ''
        ret = 'i 0 4 .ret\n' if arm else 'i 0 1 .ret\n'
        tail = 'i 0 4 .b copy\n' if arm else 'i 0 5 .jmp copy\n'
        st = 'piece 1 00\nfn copy\n'+machine+ret+'stack 0\nfn '+x.name+'\n'+machine+'data 0\n'
        for code, tag in [(ret, b't split\n'), (tail, b'')]:
            job = (st+code+'stack 0\n').encode()
            prefix = b'for copy\n'+x.head
            def check(row, expected, detail=b''):
                pf = prefix + b'd ' + row.encode() + b'\n' + tag + b'k 0\n'
                for i, (rc, msg) in enumerate(files(x, self.d, job, pf)):
                    with self.subTest(tag=tag, row=row, reader=i):
                        self.assertEqual(rc, 1 if i == 1 and expected else expected, msg[:160])
                        self.assertIn(detail, msg, msg[:160])
            for row in ['0', '-0', '0xA', '0 0:1', '0 1:1', '0 2:1', str(2**150), f'0 {n-1}:1', '0 0:0x1']:
                check(row, 0)
            if tag:
                check('0 0:0xA 1:-0x2', 0)
            for row in ['0 0:0', '0 0:-0', '0 0:0x0', '0 0:-0x00', '0 1:1 2:0']:
                check(row, 2, b'zero')
            for row in ['0 1:1 1:2', '0 2:1 1:1', '0 0:1 0:1']:
                check(row, 2, b'increasing')
            for row in ['0 -1:1', '0 0x0:1', '0 +0:1', '0 1:', '0 :1', '0 1:2:3', '0 65536:1',
                        '0XA', '-0X10', '+1', '1_0', '0 1']:
                check(row, 2)
            check(f'0 {n}:1', 1, b'unknown')

    def test_sparse_row_dict_and_q_rules(self):
        # Differential Lean-vs-Rust negative controls for Option 3' + unit-sum:
        # row ID bounds, cross-function dictionary reset, atomic `q` syntax,
        # `qdead` outside `_start`, `d`/`q` closing declaration blocks, and unit-sum parity.
        x = self.x
        arm = self.arch == 'arm64'
        machine = 'machine arm64\n' if arm else ''
        ret = 'i 0 4 .ret\n' if arm else 'i 0 1 .ret\n'
        st2 = (f'fn copy\n{machine}{ret}stack 0\nfn {x.name}\n{machine}{ret}stack 0\n').encode()
        def run_both(st, pf):
            return files(x, self.d, st, pf)
        # Cross-`for` row ID reset: `copy` defines row 0, `x.name` must NOT see row 0.
        for use_line in (b't split\nk 0\n', b'q 0\n'):
            for rc, msg in run_both(st2, b'for copy\nd -1\nfor '+x.name.encode()+b'\n'+use_line):
                self.assertNotEqual(rc, 0, msg)
                self.assertIn(b'row id', msg)
        # Out-of-range row IDs, malformed `q`, `qdead` outside `_start`, bad `|` steps.
        for bad_pf in (
            b'for copy\nfor '+x.name.encode()+b'\nt split\nk 99\n',
            b'for copy\nfor '+x.name.encode()+b'\nd 0\nk 1\n',
            b'for copy\nfor '+x.name.encode()+b'\nq\n',
            b'for copy\nfor '+x.name.encode()+b'\nq | 0 1 0 1 1\n',
            b'for copy\nfor '+x.name.encode()+b'\nd -1\nq 0 |\n',
            b'for copy\nfor '+x.name.encode()+b'\nd -1\nq 0 | 0 1 0 1\n',
            b'for copy\nfor '+x.name.encode()+b'\nd -1\nq 0 | |\n',
            b'for copy\nfor '+x.name.encode()+b'\nd -1\nq 0 1\n',
            b'for copy\nfor '+x.name.encode()+b'\nd -1\nqdead 0\n',
            b'for copy\nfor '+x.name.encode()+b'\nd 0\nplace 0\nd -1\nkeep '+(b'x31' if arm else b'rsp')+b'\n',
            b'for copy\nfor '+x.name.encode()+b'\nd -1\ncheck 0\nq 0\nfact (bin == (num 1) (num 1))\n',
        ):
            with self.subTest(bad_pf=bad_pf):
                for i, (rc, msg) in enumerate(run_both(st2, bad_pf)):
                    self.assertNotEqual(rc, 0, (i, msg[:160]))
        # Unit-sum shorthand `q 0 1` equals explicit `q 0 1 | 0 1 1 1 1`.
        tail = 'i 0 4 .b copy\n' if arm else 'i 0 5 .jmp copy\n'
        p_unit = 'd 0 0:1\nd 0 1:1\nd -1 0:-1 1:-1\nd 0 0:1 1:1\nk 3\nq 0 1 2\nt next\n'
        p_expl = 'd 0 0:1\nd 0 1:1\nd -1 0:-1 1:-1\nd 0 0:1 1:1\nk 3\nq 0 1 2 | 0 1 1 1 1 3 1 2 1 1\nt next\n'
        for proof in (p_unit, p_expl):
            for rc, msg in self.call_files(tail, steps=proof):
                self.assertEqual(rc, 0, msg[:180])

    def test_scalar_and_decimal_record_fields(self):
        ret = 'i 0 4 .ret\n' if self.arch == 'arm64' else 'i 0 1 .ret\n'
        st = ret+'arg x number\nstack 0\n'
        self.replay(st+'linpre -0xF x 1\n', 'join 1\nslot value -0x10\n', True)
        for token in ('0_1', '+1', '-0', '0x1'):
            for field in ('atleast x ', 'below x '):
                with self.subTest(token=token, field=field):
                    self.replay(st+field+token+'\n', '', False)
            self.replay(st, 'join '+token+'\n', False)
        self.replay(st, 'join 1\nslot value -0X10\n', False)

    def test_know_proves_the_row_before_use(self):
        tail = 'i 0 4 .b copy\n' if self.arch == 'arm64' else 'i 0 5 .jmp copy\n'
        # x + y >= 0 from two register bounds. The first two k records
        # need no evidence. The third must consume exactly one derivation.
        defs = 'd 0\nd 0 0:1\nd 0 0:1 1:1\nd 0 1:1\nd -1 0:-1 1:-1\n'
        rows = 'k 0\nk 1\nk 2\n'
        derivation = 'q 1 3 4\n'
        spaced = 'd 0 0:1 2:1\nd 0 0:1\nd 0 2:1\nd -1 0:-1 2:-1\nk 0\nq 1 2 3\n'
        for proof, ok in [(defs+rows+derivation+'t next\n', True), (spaced, True),
                          (defs+rows, False), ('d -1\nk 0\n', False),
                          (defs.replace('d 0 0:1\n', 'd -1 0:1\n', 1)+rows+derivation, False),
                          (defs+'k 0\nt next\n'+derivation, False)]:
            with self.subTest(proof=proof):
                for rc, msg in self.call_files(tail, steps=proof):
                    self.assertEqual(rc, 0 if ok else 1, msg[:180])

    def test_split_premises_belong_to_one_arm(self):
        x = self.x
        lines = x.proof.decode().splitlines()
        last_q_i = max(i for i, l in enumerate(lines) if l.startswith('q '))
        prefix_lines = lines[:last_q_i]
        last_q = lines[last_q_i]
        nd = sum(1 for l in prefix_lines if l.startswith('d '))
        col = 0 if self.arch == 'arm64' else 7
        cut_id, other_id = nd, nd + 1
        cut_def = f'd -4 {col}:1'
        other_def = f'd 3 {col}:-1'
        # Both arms still need the upper-bound proof for 2*x. Also cite
        # the new premise in each arm; swapping them must fail membership.
        lhs, sep, rhs = last_q.partition(' | ')
        def arm(rid):
            return f'{lhs} {rid}{sep}{rhs}\n'
        base = ('\n'.join(prefix_lines + [cut_def, other_def, 't split']) + '\n').encode()
        for row, body, ok in [(f'k {cut_id}\n'.encode(), (arm(cut_id)+arm(other_id)).encode(), True),
                              (b'', (arm(cut_id)+arm(other_id)).encode(), False),
                              (f'k {cut_id}\n'.encode(), arm(cut_id).encode(), False),
                              (f'k {cut_id}\n'.encode(), arm(other_id).encode(), False),
                              (f'k {cut_id}\n'.encode(), (arm(other_id)+arm(cut_id)).encode(), False)]:
            for rc, msg in files(x, self.d, x.st, base+row+body):
                self.assertEqual(rc, 0 if ok else 1, msg[:180])

    def test_steps_use_decimal_naturals(self):
        x = self.x
        qline = next(s for s in x.body.splitlines() if s.startswith(b'q ') and b' | ' in s)
        head_q, _, step_part = qline.partition(b' | ')
        parts = step_part.decode().split()
        def replay(fields, expected):
            changed = x.proof.replace(qline, head_q + b' | ' + (' '.join(fields)).encode(), 1)
            for i, (rc, msg) in enumerate(files(x, self.d, x.st, changed)):
                with self.subTest(fields=fields, reader=i):
                    self.assertEqual(rc, 1 if i == 1 and expected else expected, msg[:180])
        replay(['0'+s for s in parts], 0)
        large = 2**160
        replay([str(int(s)*large) if i in (1,3,4) else s for i,s in enumerate(parts)], 0)
        for i, s in enumerate(parts):
            for token in ('0x'+s, '+'+s, '-'+s, '0_'+s):
                replay(parts[:i]+[token]+parts[i+1:], 2)
            replay(parts[:i]+['0' if i in (1,3,4) else str(large)]+parts[i+1:], 1)

    def test_pending_equation_does_not_consume_a_return_case(self):
        ret = 'i 0 4 .ret\n' if self.arch == 'arm64' else 'i 0 1 .ret\n'
        job = ret+'stack 0\ndef inc x = (bin + (name x) (num 1))\n'
        clause = 'fact (bin == (call inc (num 0)) (num 1))\n'
        second = 'fact (bin == (call inc (num 1)) (num 2))\n'
        # The second copy is held and consumes nothing. The next record
        # belongs to the other equation; only then is a return split legal.
        prefix = 'check 0\n'+clause+clause+second+'t open 0\n'
        self.replay(job, prefix+'d 0\nt open 1\nt split\nk 0\n', True)
        for tag in ('split', 'cases'):
            self.replay(job, prefix+f'd 0\nt {tag}\nk 0\nt open 1\nt open 1\n', False)

    def call_files(self, code, needs='', offers='', *, cross=False, steps=''):
        # The helper just returns. Its contract alone determines which
        # arguments the caller must show are safe for the trace.
        arm = self.arch == 'arm64'
        machine = 'machine arm64\n'
        ret = 'i 0 4 .ret\n' if arm else 'i 0 1 .ret\n'
        st = ('fn copy\n' + (machine if arm else '') + ret + needs + 'stack 0\n'
              'fn give\n' + (machine if arm != cross else '') + code + offers + 'stack 32\n')
        return files(SimpleNamespace(name='give', table=self.x.table), self.d, st.encode(),
                     b'for copy\nfor give\n'+steps.encode())

    def ordinary_call(self, offset):
        if self.arch == 'arm64':
            # Adjust after saving the link, so a bad offset first matters at bl.
            return ('i 0 4 .sub_sp 16\ni 4 8 .str64_sp .x30 0\n'
                    f'i 8 12 .sub_sp {offset}\ni 12 16 .bl copy\ni 16 20 .add_sp {offset}\n'
                    'i 20 24 .ldr64_sp .x30 0\ni 24 28 .add_sp 16\ni 28 32 .ret\n')
        return (f'i 0 4 .sub 64 (.reg .rsp) (.imm {offset})\ni 4 9 .call copy\n'
                f'i 9 13 .add 64 (.reg .rsp) (.imm {offset})\ni 13 14 .ret\n')

    def test_call_stack_offset(self):
        arm = self.arch == 'arm64'
        unit = 16 if arm else 8
        good = self.call_files(self.ordinary_call(unit))
        self.assertTrue(all(rc == 0 for rc, _ in good), good)
        bad = self.call_files(self.ordinary_call(unit // 2))
        other = self.call_files('i 0 4 .bl copy\ni 4 8 .ret\n' if arm else 'i 0 5 .call copy\ni 5 6 .ret\n', cross=True)
        for i, ((rc, msg), (code, why)) in enumerate(zip(bad, other)):
            with self.subTest(path=i, issue='offset'):
                self.assertEqual(rc, 1, msg)
                self.assertIn(f'stack offset from entry must be a known multiple of {unit} bytes'.encode(), msg)
            with self.subTest(path=i, issue='machine'):
                self.assertEqual(code, 1, why)
                self.assertIn(b'different machine' if i == 1 else b'agree on the machine and return link', why)
                self.assertNotIn(b'multiple of', why)

    def test_call_trace_permissions(self):
        arm = self.arch == 'arm64'
        tail = 'i 0 4 .b copy\n' if arm else 'i 0 5 .jmp copy\n'
        reg = 'x4' if arm else 'r9'
        item = f'arg item number\nargregs {reg}\n'
        kept = item + 'hidden item\n'
        buf = 'arg buf bytes 4\n'
        nonreg = b'buffers, frame writes and trace expressions'
        for site, code in [('call', self.ordinary_call(16 if arm else 8)), ('tail call', tail)]:
            for both in (item, kept, buf + 'hidden buf\n'):
                good = self.call_files(code, both, both)
                self.assertTrue(all(rc == 0 for rc, _ in good), good)
            for need, offer, lean, rust in [
                (item, kept, f"the callee's contract lets its trace depend on {reg},".encode(), b'trace arg'),
                (buf, buf + 'hidden buf\n', nonreg, b'buffer'),
                (kept + 'traceexpr (bin + (name item) (num 1))\n', kept, nonreg, b'trace expression')]:
                for i, (rc, out) in enumerate(self.call_files(code, need, offer)):
                    with self.subTest(site=site, path=i, input=rust):
                        self.assertEqual(rc, 1, out)
                        if i == 1:
                            self.assertIn(rust, out)
                            self.assertIn(b'may depend on values kept out of the trace', out)
                        else:
                            self.assertIn(f'at a {site}, '.encode(), out)
                            self.assertIn(lean, out)
                            if lean != nonreg:
                                self.assertIn(b'may depend on values kept out of the trace by the caller', out)

    def test_call_fixed_input(self):
        # A fixed input alone is outside the byte-output rule. There is
        # no write here. The Rust verifier checks the trace first.
        code = self.ordinary_call(16 if self.arch == 'arm64' else 8)
        buf = 'arg buf fixed 8\n'
        for both in (False, True):
            held = buf + 'hidden buf\n'
            for i, (rc, out) in enumerate(self.call_files(code, held if both else buf, held)):
                with self.subTest(path=i, both=both):
                    self.assertEqual(rc, 1, out)
                    if i == 1 and not both:
                        self.assertIn(b'fixed buffer', out)
                        self.assertIn(b'may depend on values kept out of the trace', out)
                    else:
                        self.assertIn(b'byte-output call rule does not cover fixed inputs', out)

    def test_counted_input(self):
        x = self.x
        head = self.d/'initial.proof'
        cmd = [session.EXE, '--only', x.table, put(self.d/'in.statement', x.st),
               put(head, x.head), x.name]
        n = x.body.count(b'\n')

        def packet(body, count=n, end=b'\n'):
            return b'lines '+str(count).encode()+end+body

        def reply(data):
            rc, out = run(cmd, data)
            _, marker, last = out.partition(b'.more\n')
            self.assertTrue(marker, out)
            return rc, last

        yes = (0, b'shown\n.end\n')
        for end in (b'\n', b'\r\n'):
            body = x.body.replace(b'\n', end)
            put(head, x.head.replace(b'\n', end))
            self.assertEqual(reply(packet(body, end=end)), yes)
            self.assertEqual(reply(packet(body+end, n+1)), yes)
            self.assertEqual(reply(packet(body[:-len(end)])), yes)
            q_pos = body.index(end + b'q ')
            q_end = body.index(end, q_pos + len(end)) + len(end)
            first = body[:q_end]
            one = packet(first, first.count(b'\n'), end)
            rc, parts = reply(one+b'back'+end+packet(body))
            self.assertTrue(rc == 0 and parts.endswith(b'.more\n.back\n'+yes[1]), parts)
            # Rolling back a batch that defined `d` rows must also roll back `curRowDict`.
            rc, parts = reply(one+b'back'+end+packet(b'q 0'+end, 1, end))
            self.assertTrue(rc == 0 and b'row id' in parts, parts)
            # A batch containing only `d` definitions supplies no proof items.
            rc, parts = reply(packet(b'd -1'+end, 1, end))
            self.assertTrue(rc == 0 and b'no line of a proof' in parts, parts)
        # A failed batch must leave the preceding checkpoint intact.
        for bad in (b'k 0 0\n', b'd -1\nq 0 | 0 0x1 0 1 1\n'):
            rc, parts = reply(packet(bad, bad.count(b'\n'))+packet(x.body))
            self.assertEqual(rc, 0)
            self.assertTrue(parts.endswith(b'.end\n'+yes[1]), parts)
            self.assertEqual(parts.count(b'shown'), 1)
        for raw in (packet(x.body, n+1), packet(x.body[:-1], n+2), packet(b'', 1)):
            rc, parts = reply(raw)
            self.assertTrue(rc == 2 and b'EOF' in parts and b'shown' not in parts, (rc, parts))
        for malformed, reason in [(b'lines 2x\n', b'count'), (b'lines 0_1\n', b'count'), (b'back\r', b'lines N or back'),
                                  (b'lines\t1\n', b'lines N or back')]:
            rc, parts = reply(malformed)
            self.assertTrue(rc == 2 and reason in parts and parts.endswith(b'.end\n'), (rc, parts))
        for empty in (packet(b'', 0), packet(b'  \r\n', 1)):
            rc, parts = reply(empty)
            self.assertTrue(rc == 0 and b'no line of a proof' in parts, (rc, parts))
        for body in (x.body[:-1]+b'\r', x.body.replace(b'd 7 ', b'd 0\r7 ', 1),
                     x.body.replace(b'\n', b'\r\r\n', 1), x.body.replace(b' ', b'\t', 1)):
            _, parts = reply(packet(body))
            self.assertTrue(b'ASCII space' in parts and b'shown' not in parts, parts)
        for extra in (b'check 0\nfact (bin == (num 1) (num 0))\n', b'place 1\n', b'join 1\n'):
            _, parts = reply(packet(x.body+extra, n+extra.count(b'\n')))
            self.assertTrue(b'head' in parts and b'shown' not in parts, parts)
        # getLine alone can replace an invalid byte by U+FFFD. Reject it at
        # decoding, before trying to interpret any instruction or proof tag.
        for invalid in (b'\xff\n', packet(b't \xff\n', 1)):
            rc, parts = reply(invalid)
            self.assertEqual(rc, 2)
            self.assertEqual(parts, b'refused: expected UTF-8 in record\n.end\n')
        cmd.insert(1, '--with-pc')
        self.assertEqual(reply(packet(x.body)), yes)
        put(head, x.head[:-1]+b'\r')
        rc, out = run(cmd)
        self.assertTrue(rc == 2 and b'ASCII space' in out)

    def test_replay_bytes(self):
        x = self.x
        quad = ROOT/'paper/examples/quad.ode'
        packed = self.d/'quad.o'
        r = audit.pack_verified(str(quad), str(packed), target=x.arch, c_abi=True, verifier='both')
        self.assertTrue(r['verdict'] == 'shown' and r['coverage']['functions'] == 2)
        marker = audit.PROOF_BEGIN.encode()+b'\n'
        front, suffix = audit.read_proof(packed).split(marker)
        self.assertNotIn(b'\r', front+suffix)
        # Tabs and a CR line ending in helper source are not raw records.
        front = front.replace(b'    ensures ', b'\tensures ', 1).replace(b'\n    stack', b'\r    stack', 1)
        self.assertIn(b'\tensures', front)
        self.assertIn(b'\r    stack', front)
        header = (front+marker).replace(b'\n', b'\r\n')
        src = put(self.d/'keep.ode', b'extern "C" fn keep(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
        leaf = self.d/'leaf.o'
        keep = audit.pack_verified(src, str(leaf), target=x.arch, c_abi=True, verifier='both')
        self.assertEqual(keep['verdict'], 'shown')
        self.assertEqual(audit.read_proof(leaf), ('for '+keep['symbol']+'\n').encode())
        launched = []
        invoke = subprocess.run

        def observe(cmd, *args, **kwargs):
            if Path(cmd[0]).name in ('odeverify', 'ode-verify2') or '--outline' in cmd:
                launched.append((Path(cmd[0]).name, read(Path(cmd[-1]))))
            return invoke(cmd, *args, **kwargs)

        monitor = mock.patch.object(subprocess, 'run', observe)
        self.addCleanup(monitor.stop)
        monitor.start()
        for obj, cid, prefix, original in ((x.obj, x.cid, b'', x.proof),
                                            (leaf, keep['contract_b32'], b'', audit.read_proof(leaf)),
                                            (packed, r['contract_b32'], header, suffix)):
            for raw, good in [(original, True), (original[:-1], True), (b'', False),
                              (original.replace(b'for ', b'  for   ', 1), True),
                              (original.replace(b'\n', b'\r\n'), True),
                              (original[:-1]+b'\r', False), (original.replace(b'\n', b'\r'), False),
                              (original.replace(b'for ', b'for\t', 1), False),
                              (b'\xc2\xa0'+original, False), (b'\xff'+original, False)]:
                launched.clear()
                received = put(self.d/'received.o', changed(read(obj), body=prefix+raw))
                result = audit.audit_binary(received, expect_contract=cid, verifier='both')
                self.assertEqual(launched, [('odeverify', raw), ('ode-verify2', raw)], result['errors'])
                self.assertEqual(result['proof_bytes'], len(prefix+raw))
                self.assertEqual((result['verdict'] == 'shown'), good)
                for engine in ENGINES:
                    self.assertEqual(result['verifiers'][engine]['ok'], good)

        received = header+suffix.replace(b'\n', b'\r\n')
        line = next(n for n, row in enumerate(received.splitlines(), 1) if row.startswith(b'q '))
        launched.clear()
        obj = put(self.d/'mixed.o', changed(read(packed), body=received))
        view = ode_proof_view.inspect(obj, line=line)
        self.assertTrue(view['verdict'] == 'shown' and view['detail']['first'] == line)
        self.assertEqual(view['proof_b32'], ode_canon.blake3_b32(received))
        self.assertIn(('odeprove', received[len(header):]), launched)

    def test_wrapper_preserves_the_end(self):
        order = ['inner', self.x.name]
        for end in ('', '\r', '\r\n', '\n\n'):
            raw = self.x.proof.decode()[:-1]+end
            wrapped = audit.format_proof_bundle(order, '', raw)
            self.assertEqual(audit.split_proof_bundle(wrapped), (order, '', raw))
            self.assertEqual(audit.split_proof_bundle(wrapped.encode()), (order, '', raw.encode()))

    def test_cache_lookup(self):
        x = self.x
        st = put(self.d/'job.statement', x.st)
        cache = self.d/'items.proof'
        body = x.body.decode().splitlines()

        def lookup(raw):
            put(cache, raw)
            return proof_cache.lookup_verified(self.d, 'items', {}, session.EXE, x.table, st, x.name)

        for raw in (x.body, x.body[:-1], x.body.replace(b'\n', b'\r\n')):
            self.assertEqual(lookup(raw), body)
        for raw in (x.body[:-1]+b'\r', x.body.replace(b'\n', b'\r'), x.body.replace(b'd 7 ', b'd 0\r7 ')):
            self.assertIsNone(lookup(raw))

    def test_one_function_only(self):
        # --only may ignore another function's proof in a complete file.
        # A cached fragment or batch has no such second section.
        x = self.x
        ret = b'machine arm64\ni 0 4 .ret\n' if x.arch == 'arm64' else b'i 0 1 .ret\n'
        st = put(self.d/'job.statement', x.st+b'fn g\n'+ret+b'stack 0\n')
        extra = ['  for   g ', 't extra']
        body = x.body.decode().splitlines()
        put(self.d/'entry.proof', x.body + b'  for   g \r\nt extra\n')
        self.assertIsNone(proof_cache.lookup_verified(self.d, 'entry', {}, session.EXE, x.table, st, x.name))
        with self.assertRaisesRegex(ValueError, 'another section'):
            proof_cache.store(self.d, 'another', {}, body+extra)
        head = x.proof.decode().splitlines()
        with self.assertRaisesRegex(ValueError, 'requested function'):
            session.Session(st, head+extra[:1], x.name, only=True).close()
        query = session.Session(st, head, x.name, only=True)
        self.addCleanup(query.close)
        self.assertEqual(query.ask([]), 'shown\n')
        self.assertIn('proof says more', query.ask(['t extra']))
        self.assertEqual(query.ask([]), 'shown\n')
        for change in (extra, ['check 0'], ['place 1']):
            with self.assertRaisesRegex(ValueError, 'only proof items'):
                query.ask(change)
        with self.assertRaisesRegex(ValueError, 'ASCII space'):
            query.ask(['q\r'])
        self.assertEqual(query.ask([]), 'shown\n')
        self.assertFalse(session.whole(['d -1', '   ']))

    def test_prover_reads_the_head_once_in_the_statement_workspace(self):
        x = self.x
        st = put(self.d/'trial.statement', x.st)
        names = []
        create = session.tempfile.NamedTemporaryFile
        def observe(*args, **kwargs):
            f = create(*args, **kwargs)
            names.append(Path(f.name))
            return f
        with mock.patch.object(session.tempfile,'NamedTemporaryFile',observe):
            query = session.Session(st, ['for '+x.name], x.name, only=True)
        try:
            head, = names
            self.assertEqual(head.resolve().parent, self.d.resolve())
            self.assertFalse(head.exists())
            self.assertEqual(query.ask(x.body.decode().splitlines()), 'shown\n')
        finally:
            query.close()

    def test_session_and_cache_writers(self):
        x = self.x
        st = put(self.d/'job.statement', x.st)
        body = x.body.decode().splitlines()
        # A list element is one record without a terminator. Adding LF must
        # not turn an invalid trailing CR into a valid CRLF record.
        query = session.Session(st, ['for '+x.name], x.name, only=True)
        try:
            for final in ('q\r', 'q\n', 'q\u2028'):
                bad = body[:-1] + [final]
                with self.assertRaises(ValueError):
                    query.ask(bad)
                with self.assertRaises(ValueError):
                    proof_cache.store(self.d, 'bad', {}, bad)
            self.assertEqual(query.ask(body), 'shown\n')
        finally:
            query.close()
        self.assertFalse((self.d/'bad.proof').exists())

    def test_pack_remaps_only_valid_records(self):
        x = self.x
        obj = audit.rename_elf_symbol(read(x.obj), x.name, 'twice')
        contract = ode_canon.bind_symbol(x.canonical, 'twice')
        output = self.d/'out.o'

        def pack(raw):
            return audit.pack_bundle([changed(obj, body=raw)], ['twice'], 'twice', contract,
                                     str(output), verifier='both')

        for end in (b'\n', b'\r\n'):
            r = pack((b'  for   twice  \n'+x.body).replace(b'\n', end))
            self.assertTrue(r['verdict'] == 'shown', r['errors'])
            self.assertEqual(audit.read_proof(output), x.proof)
        for raw in (b'for twice\r'+x.body, b'for twice\n'+x.body[:-1]+b'\r',
                    b'\tfor twice\n'+x.body, b'for twice\n'+x.body.replace(b'\n', b'\xc2\x85')):
            with self.assertRaisesRegex(ValueError, 'ASCII space'):
                pack(raw)
        self.assertEqual(audit.read_proof(output), x.proof)

        def prebuilt(lines):
            return pack(('for twice\n' + '\n'.join(lines)).encode())

        body = x.body.decode().splitlines()
        self.assertEqual(prebuilt(body)['verdict'], 'shown')
        with self.assertRaisesRegex(ValueError, 'ASCII space'):
            prebuilt(body[:-1]+['q\r'])
        with self.assertRaisesRegex(ValueError, 'another section'):
            prebuilt(body+['  for  g'])
        self.assertEqual(audit.read_proof(output), x.proof)

    def test_library_snapshot(self):
        x = self.x
        library = self.d/'test.o'
        put(library, read(x.obj))
        good = ode_lib.load_compiled_lib(x.cid, [self.d], x.arch, 'helper_', verifier='both')
        self.assertEqual(good['digest'], x.cid)
        verify = audit.audit_binary

        def capture(obj, **kwargs):
            self.assertEqual(audit.read_proof(obj), bad)
            return verify(obj, **kwargs)

        # A cached success and a matching detached file cannot rescue a
        # different embedded proof, even if the code and contract are identical.
        put(self.d/'test.proof', x.proof)
        for bad in (x.head, x.proof.replace(b'\n', b'\r'), x.proof[:-1]+b'\r', b'\xff'+x.proof):
            put(library, changed(read(x.obj), body=bad))
            with mock.patch.object(audit, 'audit_binary', capture):
                with self.assertRaisesRegex(ValueError, 'refused by audit'):
                    ode_lib.load_compiled_lib(x.cid, [self.d], x.arch, 'helper_', verifier='both')


class RecordNames(TestCase):
    def test_source_clauses_keep_their_tags_and_local_scope(self):
        before = '''place +0x4 {
    name a0 = r9
    keep r9
    fact a0 == fact
    wrote out[.. a0] = f(f)
    lane i: zmm0 .. zmm3 = f(f) after after
    decreases 8 - a0
}
check +0x8 {
    fact a0 == r9
}
'''
        expected = '''place +0x4 {
    name ode_p0 = r9
    keep r9
    fact ode_p0 == a0
    wrote a1[.. ode_p0] = f0(a2)
    lane i: zmm0 .. zmm3 = f0(a2) after a3
    decreases 8 - ode_p0
}
check +0x8 {
    fact a4 == a5
}
'''
        variables = dict(fact='a0', out='a1', f='a2', after='a3', a0='a4', r9='a5')
        self.assertEqual(ode_canon.remap_places(before, {'f': 'f0'}, variables), expected)

    def test_remap_whole_atoms(self):
        before = ['  for   h ', 'fact (call   F  (name p))', 'for  fn', 'fact (call Foo (name   p2))',
                  ' wrote_pre   p  (index ( call  F.part ( name  p )) (num 1))']
        after = ['for h1', 'fact (call   f0  (name p))', 'for new', 'fact (call Foo (name   p2))',
                 ' wrote_pre   a0  (index ( call  f0.part ( name  a0 )) (num 1))']
        renamed = ode_canon.remap_proof_lines(before, {'h': 'h1', 'fn': 'new'}, {'F': 'f0'}, 'fn', {'p': 'a0'})
        self.assertEqual(list(renamed), after)
        local = ode_lib.remap_proof_lines_for_top(before[1:2], {'F': 'f0', 'p': 'c'}, ['p'])
        self.assertEqual(local, ['fact (call   f0  (name c))'])


class X86Records(Records, TestCase):
    arch = 'x86_64'


class ArmRecords(Records, TestCase):
    arch = 'arm64'


if __name__ == '__main__':
    main()
