"""A specification can select words without a machine load of every other word."""
from dataclasses import replace
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import delivered
import ode_audit as audit
import ode_canon as canon
import ode_proof_view
import odec
from delivered import File
from elf_fixture import rebound


PROGRAM = '''
spec fn pick(src: [12]u32) -> [4]u32 {
    [src[4], src[5], src[6], src[7]]
}
extern "C" fn middle(out dst: [4]u32, src: [12]u32)
    ensures dst == pick(src)
    needs(x86_64: avx)
    stack(0)
{
    let v: u32x4 = src.u32x4(16)
    dst.u32x4(0) := v
}
'''


class WordViews(unittest.TestCase):
    @staticmethod
    def instructions(path):
        return sum(line.startswith('i ') for line in ode_proof_view.statement_of(path)[0])

    def straight_line(self, root, text, arch, answers, *, order=None):
        # Supply the ordinary empty step sequence so a discovery stop in
        # one engine cannot hide the other reader's answer.
        path = Path(root) / 'code.ode'
        obj = Path(root) / 'code.o'
        path.write_text(text)
        wanted = canon.canonicalize_ode(text, target=arch) if order is None else order
        symbol = wanted['symbol']
        code = File.of(odec.compile_info(str(path), 'copy', symbol=symbol, target=arch)['elf'])
        obj.write_bytes(replace(code, contract=wanted['canonical'].encode()).with_proof(f'fn {symbol}', f'for {symbol}').bytes())
        got = audit.audit_binary(str(obj), contract=wanted['contract_id'], verifier='both')
        self.assertTrue('verifiers' in got, got['errors'])
        self.assertEqual([got['verifiers'][k]['returncode'] for k in ('lean', 'rust')], answers, got)

    def test_indexed_add_reads_the_selected_column(self):
        text = '''spec fn add(src: [48]u32) -> [16]u32 {
    [src[i] +% src[i + 32] for i in 0..16]
}
extern "C" fn copy(out dst: [16]u32, src: [48]u32)
    ensures dst == add(src) needs(avx512) stack(0)
{
    var offset: u64 := 64
    var a: u32x16 := src.u32x16(0)
    a := vpaddd(a, src.u32x16(offset + 64))
    dst.u32x16(0) := a
}
'''
        with tempfile.TemporaryDirectory() as root:
            self.straight_line(root, text, 'x86_64', [0, 0])
            # The first two changes still name a complete input column.
            for bad in [text.replace('offset + 64', 'offset'), text.replace(':= 64', ':= 0'),
                        text.replace('offset + 64', 'offset + 68')]:
                self.straight_line(root, bad, 'x86_64', [1, 1])
            # Exports must declare required ISA extensions; private helpers still infer them.
            # Removing needs(avx512) from the actual order must stop both readers.
            implicit = text.replace('needs(avx512)', '')
            with self.assertRaisesRegex(Exception, 'needs\\(avx512\\)'):
                canon.canonicalize_ode(implicit, target='x86_64')
            order = canon.canonicalize_ode(text, target='x86_64')['canonical']
            self.assertEqual(order, canon.canonicalize_ode(implicit.replace('extern "C" ', ''), target='x86_64')['canonical'])
            wrong = canon.canonicalize(order.replace('    needs(avx512)\n', ''))
            self.straight_line(root, text, 'x86_64', [1, 1], order=wrong)

    def test_zero_in_word_sums(self):
        # Independently choose whether the equation or the code adds
        # zero. A copy need not put zero in the machine's term table.
        text = '''spec fn sum(s: [4]u32) -> [4]u32 {
    [EXPR for i in 0..4]
}
extern "C" fn copy(out dst: [4]u32, src: [4]u32) ensures dst == sum(src) needs(x86_64: avx) stack(0) {
    let x: u32x4 = src.u32x4(0)
    dst.u32x4(0) := VALUE
}
'''
        z = 'u64_to_vec(0)'
        cases = [
            ('s[i] +% 0', 'x'), ('u32(0) +% s[i]', 'x'),
            ('s[i] +% u32(4294967296)', 'x'),
            ('s[i]', f'x +% {z}'), ('s[i]', f'{z} +% x'),
            ('s[i] +% 0', f'x +% {z}'), ('u32(0) +% 0', z),
            ('s[i] +% 0 +% s[i]', 'x +% x'),
            ('s[i] +% s[i]', f'x +% ({z} +% x)'),
            ('s[i] +% u32(u64(1) >> 32)', f'x +% {z}'),
        ]
        wrong = [
            ('s[i] +% 1', 'x'), ('s[i] +% 4294967297', f'x +% {z}'),
            ('s[i]', 'x +% u64_to_vec(1)'), ('u32(0)', 'x'),
            ('s[i] +% s[4]', 'x'), ('s[i] +% s[0]', f'x +% {z}'),
            ('s[i] +% 1', 'x +% u64_to_vec(1)'),
        ]
        with tempfile.TemporaryDirectory() as root:
            for arch in ('x86_64', 'arm64'):
                for examples, answers in [(cases, [0, 0]), (wrong, [1, 1])]:
                    for spec, code in examples:
                        with self.subTest(arch=arch, spec=spec, code=code):
                            src = text.replace('EXPR', spec).replace('VALUE', code)
                            self.straight_line(root, src, arch, answers)
                # Word four is now in bounds, but the machine never reads
                # it. Absence of a term is not evidence that it is zero.
                unseen = text.replace('s: [4]u32', 's: [8]u32').replace('src: [4]u32', 'src: [8]u32').replace('EXPR', 's[i] +% s[4]')
                self.straight_line(root, unseen.replace('VALUE', 'x'), arch, [1, 1])

    def test_selecting_a_prefix_does_not_require_the_extra_words(self):
        text = '''spec fn expanded(s: [4]u32) -> [5]u32 {
    [s[0], s[1], s[2], s[3], EXTRA]
}
spec fn prefix(s: [4]u32) -> [4]u32 {
    let w = expanded(s)
    [w[0], w[1], w[2], w[3]]
}
extern "C" fn copy(out dst: [4]u32, src: [4]u32) ensures dst == prefix(src) needs(x86_64: avx) stack(0) {
    dst.u32x4(0) := src.u32x4(0)
}
'''
        with tempfile.TemporaryDirectory() as root:
            for arch in ('x86_64', 'arm64'):
                for expr in ('s[0] ^ s[1]', 's[0] & s[1]', 's[1] >>> 13', 's[2] >> 4', '(s[0] +% s[1]) ^ s[2]'):
                    with self.subTest(arch=arch, expr=expr):
                        src = text.replace('EXTRA', expr)
                        self.straight_line(root, src, arch, [0, 0])
                        self.straight_line(root, src.replace('w[3]', 'w[4]'), arch, [1, 1])
                # Every expression still needs a meaning. Even a dropped
                # result cannot come from an illegal shift or index.
                for expr in ('s[0] >> 32', 's[4] ^ s[0]'):
                    with self.subTest(arch=arch, invalid=expr):
                        self.straight_line(root, text.replace('EXTRA', expr), arch, [1, 1])
                with self.subTest(arch=arch, invalid='s[0] >>> 33'):
                    with self.assertRaisesRegex(ValueError, 'shift'):
                        canon.canonicalize_ode(text.replace('EXTRA', 's[0] >>> 33'), target=arch)
                    # Even bypassing `ode_fit`, both verifiers directly refuse `>>> 33`.
                    valid = canon.canonicalize_ode(text.replace('EXTRA', 's[0] >>> 13'), target=arch)
                    tampered_acc = valid['canonical'].replace('>>> 13', '>>> 33')
                    tampered_id = canon.blake3_b32(tampered_acc.encode('utf-8'))
                    tampered_sym = canon.accord_symbol(tampered_id)
                    p = Path(root) / 'code.ode'
                    p.write_text(text.replace('EXTRA', 's[0] >>> 13'))
                    code = File.of(odec.compile_info(str(p), 'copy', symbol=tampered_sym, target=arch)['elf'])
                    blob = replace(code, contract=tampered_acc.encode()).with_proof(f'fn {tampered_sym}', f'for {tampered_sym}').bytes()
                    asked = audit.ask(blob, tampered_id, verifier='both')
                    self.assertEqual([asked[k]['returncode'] for k in ('lean', 'rust')], [1, 1], asked)

    def test_word_bytes_can_be_the_argument_of_another_definition(self):
        text = '''spec fn view(s: [16]u8) -> [4]u32 { words(s) }
extern "C" fn copy(out dst: [4]u32, src: [4]u32)
    ensures dst == view(bytes_of(src))
    needs(x86_64: avx)
    stack(0)
{
    dst.u32x4(0) := src.u32x4(0)
}
'''
        with tempfile.TemporaryDirectory() as root:
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    self.straight_line(root, text, arch, [0, 0])
                    same = text.replace('bytes_of(src)', 'bytes_of([src[i] for i in 0..4])')
                    self.straight_line(root, same, arch, [0, 0])
                    wrong = text.replace('bytes_of(src)', 'bytes_of([src[3-i] for i in 0..4])')
                    self.straight_line(root, wrong, arch, [1, 1])

    def test_only_the_body_sees_the_local_binding(self):
        st = audit.statement
        x = ('name', 'x')
        i = ('index', x, ('num', 0))
        w = ('index', st.WORDS(x), ('num', 0))
        # x is a word array outside either binder, a number inside.
        for expr, result in [(('each', x, 'x', i, i), ('each', x, 'x', w, w)),
                             (('let', 'x', i, x), ('let', 'x', w, x)),
                             (('ifx', ('bin', '==', i, i), x, x),
                              ('ifx', ('bin', '==', w, w), st.WORDS(x), st.WORDS(x)))]:
            self.assertEqual(st.by_kind(expr, {'x': st.WORDS}, 'copy'), result)

    def test_same_byte_input_for_local_and_external_destinations(self):
        text = '''spec fn view(s: [16]u8) -> [4]u32 { words(s) }
fn get(out dst: [4]u32, s: [16]u8)
    ensures dst == view(s)
    stack(0)
{
    dst.u32x4(0) := s.u32x4(0)
}
extern "C" fn copy(out dst: [4]u32, src: [4]u32)
    ensures dst == view(bytes_of(src))
    needs(x86_64: avx)
    stack(96)
{
    var local: align(8) [16]u8
    local.u32x4(0) := src.u32x4(0)
    BODY
}
'''
        with tempfile.TemporaryDirectory() as root:
            path, obj = Path(root) / 'frame.ode', Path(root) / 'frame.o'
            for arch in ('x86_64', 'arm64'):
                for target, body in [('caller', 'get(out dst, local)'),
                                     ('frame', 'var tmp: align(8) [4]u32\n    get(out tmp, local)\n    dst.u32x4(0) := tmp.u32x4(0)')]:
                    with self.subTest(arch=arch, output=target):
                        path.write_text(text.replace('BODY', body))
                        got = audit.pack_verified(str(path), str(obj), target=arch, fn_name='copy', verifier='both')
                        self.assertEqual(got['verdict'], 'shown')
                        self.assertEqual(got['code']['functions'], 2)
                        if target == 'frame':
                            self.reject_frame_overlap(obj, arch, got['contract_b32'])

    def reject_frame_overlap(self, obj, arch, cid):
        # Move the result pointer and its load onto the input. AArch64
        # scales these load offsets by 16. Also test an eight-byte
        # overlap at the call, before the result is loaded.
        file = File.of(obj.read_bytes())
        *others, last = file.functions
        variants = {
            'x86_64': [[('48 8d 7c 24 10', '48 8d 7c 24 08'),   # lea rdi, [rsp+8]
                        ('c5 fa 6f 44 24 10', 'c5 fa 6f 44 24 08')]],
            'arm64': [[('e0 83 00 91', 'e0 63 00 91')],          # add x0, sp, 24
                      [('e0 83 00 91', 'e0 43 00 91'), ('ff 0b c0 3d', 'ff 07 c0 3d')]],
        }
        for variant in variants[arch]:
            code = last.code
            for old, new in variant:
                self.assertEqual(code.count(bytes.fromhex(old)), 1)
                code = code.replace(bytes.fromhex(old), bytes.fromhex(new))
            obj.write_bytes(replace(file, functions=(*others, replace(last, code=code))).bytes())
            got = audit.audit_binary(str(obj), contract=cid, verifier='both')
            self.assertEqual(set(got.get('verifiers', {})), {'lean', 'rust'}, got['errors'])
            for result in got['verifiers'].values():
                self.assertEqual(result['returncode'], 1)
                self.assertRegex(result['output'], 'overlap|disjoint')

    def test_wide_store_preserves_only_separate_saved_addresses(self):
        # The saved pointer borders a 64-byte store on either side. Change
        # the displacement by one byte to overwrite part of the pointer.
        text = '''spec fn twice(s: [16]u32) -> [32]u32 {
    [s[i % 16] for i in 0..32]
}
extern "C" fn copy(out dst: [32]u32, src: [16]u32)
    ensures dst == twice(src)
    needs(avx512)
    stack(136)
{
    for x86_64 asm {
        sub rsp, 136
        mov qword ptr [rsp + 64], rdi
        vmovdqu32 zmm1, [rsi]
        vmovdqu32 [rsp + OFF], zmm1
        mov rax, qword ptr [rsp + 64]
        vmovdqu32 [rax], zmm1
        mov rax, qword ptr [rsp + 64]
        vmovdqu32 [rax + 64], zmm1
        vzeroupper
        add rsp, 136
        ret
    }
}
'''
        with tempfile.TemporaryDirectory() as root:
            for off, want in ((0, 0), (72, 0), (1, 1), (71, 1), (64, 1)):
                with self.subTest(offset=off):
                    self.straight_line(root, text.replace('OFF', str(off)), 'x86_64', [want, want])

    def test_pair_of_bounded_arguments_as_one_counter(self):
        source = '''spec fn fields(s: [4]u32, a: nat, b: nat) -> [4]u32 {
    let t = u64(a + 4294967296 * b)
    [u32(t), u32(t >> 32), s[0], s[1]]
}
extern "C" fn copy(out dst: [4]u32, src: [4]u32, x: u64 in 0..4294967296, y: u64 in 0..4294967296)
    ensures dst == fields(src, x, y)
    needs(x86_64: avx)
    stack(0)
{
    let p = u64_to_vec(x + (y << 32))
    dst.u32x4(0) := unpacklo64(p, src.u32x4(0))
}
'''
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'fields.ode', Path(root) / 'fields.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    # Proving that the machine addition fits needs arithmetic
                    # evidence. A bare header must still fail in each reader.
                    self.straight_line(root, source, arch, [1, 1])
                    path.write_text(source)
                    got = audit.pack_verified(str(path), str(out), target=arch, verifier='both')
                    self.assertEqual(got['verdict'], 'shown')
                    self.assertGreater(got['proof_bytes'], 61)
                    # Keep that evidence, but ask for twice the high word.
                    shifted = source.replace('4294967296', '8589934592')
                    self.reject_other_order(root, arch, got, out.read_bytes(), shifted)

    def test_only_defined_word_shifts_can_prove_results(self):
        text = '''spec fn shifted(s: [4]u32) -> [4]u32 { [s[i] OP 2 for i in 0..4] }
extern "C" fn copy(out dst: [4]u32, src: [4]u32) ensures dst == shifted(src) needs(x86_64: avx) stack(0) {
    dst.u32x4(0) := src.u32x4(0) OP 2
}
'''
        # The machine has both instructions. The contract's word/number
        # operation defines right shift only. Do not import machine rules.
        with tempfile.TemporaryDirectory() as root:
            for arch in ('x86_64', 'arm64'):
                self.straight_line(root, text.replace('OP', '>>'), arch, [0, 0])
                self.straight_line(root, text.replace('s[i] OP 2', 'u32(s[i] << 2)').replace('OP', '<<'), arch, [1, 1])
                with self.assertRaisesRegex(ValueError, 'an element of the result can be 17179869180, and `u32` ends at 4294967295'):
                    canon.canonicalize_ode(text.replace('OP', '<<'), target=arch)
                for op in ('>>', '<<'):
                    # A shift of numbers by what is no constant is in no contract.
                    bad = text.replace('OP', '>>').replace('s: [4]u32)', 's: [4]u32, k: nat)')
                    bad = bad.replace('shifted(src)', 'shifted(src, 1)').replace('{ [s[i]', '{ let z: nat = 2 ' + op + ' k; [s[i]')
                    with self.assertRaisesRegex(ValueError, 'shifts by what is no constant'): canon.canonicalize_ode(bad, target=arch)

    def test_a_caller_sees_the_word_alignment_and_exclusive_borrow(self):
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    path.write_text(PROGRAM)
                    got = audit.pack_verified(str(path), str(out), target=arch, verifier='both')
                    for condition in ('aligned(a0, 4)', 'aligned(a1, 4)', 'disjoint(a0, a1, 1)'):
                        self.assertIn(condition, got['obligations']['requires'])
                        self.assertIn(condition, audit.format_audit_report(got))

    def test_explicit_alignment_reaches_the_verifiers(self):
        for arg, detail in (('[12]u32', 'align a1 16'), ('[]u8', 'align a1 32')):
            with self.subTest(arg=arg):
                src = f'''spec fn read(a: [12]u32) -> [4]u32 {{ [a[i] for i in 0..4] }}
contract (out o: [4]u32, s: {arg}) {{
    requires aligned(s, {detail.split()[-1]})
    ensures o == read(s)
    stack(0)
}}
'''
                if 'u8' in arg:
                    src = src.replace('    ensures o == read(s)', '    requires s.len >= 48\n    ensures o == read(words(s[0..48]))')
                spec = audit.ode.Spec(canon.canonicalize(src)['canonical'])
                name, c = next(iter(spec.contracts.items()))
                self.assertIn(detail, audit.statement.contract_lines(c, name))

    def test_byte_and_word_contracts_cover_the_same_instructions(self):
        # A caller with arbitrary byte addresses must demand the byte order.
        # Keep the same word equation, and convert at the interface.
        byte = PROGRAM.replace('out dst: [4]u32, src: [12]u32', 'out dst: [16]u8, src: [48]u8')
        byte = byte.replace('ensures dst == pick(src)', 'ensures dst == bytes_of(pick(words(src)))')
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    def build(source):
                        path.write_text(source)
                        got = audit.pack_verified(str(path), str(out), target=arch, verifier='both')
                        self.assertEqual(got['verdict'], 'shown', got)
                        code = delivered.parse_elf64(out.read_bytes())['by_name']['.text'][0]['body']
                        return got, code
                    old, before = build(PROGRAM)
                    new, after = build(byte)
                    self.assertNotEqual(old['contract_b32'], new['contract_b32'])
                    self.assertEqual(before, after)
                    self.assertEqual(new['obligations']['requires'], ['disjoint(a0, a1, 1)'])
                    with self.assertRaises(audit.PackProofError):
                        build(byte.replace('src[4]', 'src[3]'))
                    mismatch = audit.audit_binary(str(out), contract=old['contract_b32'], verifier='both')
                    self.assertEqual(mismatch['verdict'], 'refused')
                    self.assertIn(f"the contract in this file is {new['contract_b32']}, and not {old['contract_b32']}", str(mismatch['errors']))

    def test_byte_destination_does_not_reinterpret_a_word_input(self):
        # The same middle four words, now serialized into a byte buffer.
        # An index of 4 still asks for byte offset 16, not byte offset 4.
        source = PROGRAM.replace('out dst: [4]u32', 'out dst: [16]u8')
        source = source.replace('ensures dst == pick(src)', 'ensures dst == bytes_of(pick(src))')
        with tempfile.TemporaryDirectory() as root:
            path, obj = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            path.write_text(source)
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch, step='proof'):
                    actual = audit.pack_verified(str(path), str(obj), target=arch, verifier='both')
                    self.assertEqual(actual['obligations']['alignments'], {'a1': 4})
                    self.reject_other_order(root, arch, actual, obj.read_bytes(), source.replace('src[4]', 'src[3]'))
                with self.subTest(arch=arch, step='translation'):
                    spec = audit.ode.Spec(canon.canonicalize_ode(source, target=arch)['canonical'])
                    name, contract = next(iter(spec.contracts.items()))
                    self.assertEqual(dict(contract['args'])['a1'], '12 u32')
                    rows = audit.statement.contract_lines(contract, name)
                    self.assertIn('arg a1 fixed 48', rows)
                    self.assertIn('ensuresw a0 (call bytes_of (call f0 (call words (name a1))))', rows)

    def test_numeric_index_does_not_become_a_word(self):
        # The enclosing result contains words. The start of the selection
        # is an ordinary number, including the literal in its initializer.
        text = '''spec fn pick(s: [48]u8, start: nat) -> [4]u32 {
    let offset: nat = start + 1
    let w = words(s)
    [w[offset + j] for j in 0..4]
}
extern "C" fn copy(out dst: [16]u8, src: [48]u8)
    ensures dst == bytes_of(pick(src, 3))
    needs(x86_64: avx)
    stack(0)
{
    dst.u32x4(0) := src.u32x4(16)
}
'''
        with tempfile.TemporaryDirectory() as root:
            src, out = Path(root) / 'copy.ode', Path(root) / 'copy.o'
            for arch in ('arm64', 'x86_64'):
                with self.subTest(arch=arch):
                    src.write_text(text)
                    got = audit.pack_verified(str(src), str(out), target=arch, verifier='both')
                    self.assertEqual(got['verdict'], 'shown')
                    src.write_text(text.replace('start + 1', 'start + 2'))
                    with self.assertRaises(audit.PackProofError):
                        audit.pack_verified(str(src), str(out), target=arch, verifier='both')

    def test_words_of_bytes_use_the_same_output_order(self):
        # No word-typed parameters: the call to words supplies the word view.
        # A second definition selects from it before the result is serialized.
        defs = '''spec fn pick(src: [48]u8) -> [4]u32 {
    let w = words(src)
    [w[i+4] for i in 0..4]
}
spec fn selected(src: [48]u8) -> [4]u32 { pick(src) }
'''
        body = PROGRAM[PROGRAM.index('extern'):].replace('[12]u32', '[48]u8').replace('pick(src)', 'selected(src)')
        with tempfile.TemporaryDirectory() as root:
            path, out = Path(root) / 'middle.ode', Path(root) / 'middle.o'
            for arch in ('x86_64', 'arm64'):
                with self.subTest(arch=arch):
                    path.write_text(defs + body)
                    got = audit.pack_verified(str(path), str(out), target=arch, verifier='both')
                    self.assertEqual(got['verdict'], 'shown', got)
                    self.assertEqual(self.instructions(out), 3)
                    path.write_text(defs.replace('i+4', 'i+3') + body)
                    with self.assertRaises(audit.PackProofError):
                        audit.pack_verified(str(path), str(out), target=arch, verifier='both')

    def test_only_used_words_need_terms(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root)/'middle.ode'
            out = Path(root)/'middle.o'
            for arch in ('x86_64','arm64'):
                with self.subTest(arch=arch):
                    path.write_text(PROGRAM)
                    result = audit.pack_verified(str(path), str(out), target=arch, verifier='both')
                    self.assertEqual(result['verdict'], 'shown', result)
                    self.assertEqual(self.instructions(out), 3)
                    self.assertEqual({k:v['ok'] for k,v in result['verifiers'].items()},
                                     {'lean':True, 'rust':True})
                    original = out.read_bytes()
                    for other in (0, 5, 11):
                        wrong = PROGRAM.replace('src[4]', f'src[{other}]')
                        path.write_text(wrong)
                        with self.assertRaises(audit.PackProofError):
                            audit.pack_verified(str(path), str(out), target=arch, verifier='both')
                        self.assertEqual(out.read_bytes(), original)
                        self.reject_other_order(root, arch, result, original, wrong)

    def reject_other_order(self, root, arch, result, original, wrong):
        # Rebind the ELF symbol and proof header. Both readers must stop
        # on the value, not on an ID mismatch or on the packing step.
        order = canon.canonicalize_ode(wrong, target=arch)
        trial = Path(root) / 'wrong.o'
        trial.write_bytes(rebound(original, result['symbol'], order))
        bad = audit.audit_binary(str(trial), contract=order['contract_id'], verifier='both')
        self.assertEqual(bad['verdict'], 'refused', bad)
        self.assertEqual({k:v['returncode'] for k,v in bad['verifiers'].items()},
                         {'lean':1, 'rust':1}, bad)


if __name__ == '__main__':
    unittest.main()
