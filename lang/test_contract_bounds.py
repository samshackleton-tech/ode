"""A declared interval has to reach the machine statement or stop translation."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ode2_ocl
import delivered
import ode_audit
import ode_canon
import ode_proof_view
import ode_unified
import statement
from elf_fixture import changed, rebound


TARGETS = ('x86_64', 'arm64')


class ContractBounds(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.src = Path(folder.name)/'test.ode'
        self.obj = self.src.with_suffix('.o')

    def pack(self, source, arch, name='count'):
        self.src.write_text(source)
        return ode_audit.pack_verified(str(self.src), str(self.obj), fn_name=name,
                                       target=arch, c_abi=True, verifier='both')

    def both_refuse(self, blob, cid, where):
        # The name and order must match. Require both engines to reach the
        # function in question; stopping at the ELF or hash gate does not count.
        self.obj.write_bytes(blob)
        report = ode_audit.audit_binary(self.obj, contract=cid, verifier='both')
        self.assertEqual(report['verdict'], 'refused')
        self.assertEqual(set(report['verifiers']), {'odeverify', 'verify2'}, report['errors'])
        for verdict in report['verifiers'].values():
            self.assertEqual(verdict['returncode'], 1, verdict)
            self.assertIn(where, verdict['output'])

    def rows(self):
        return ode_proof_view.statement_of(self.obj)[0]

    def test_position_and_length(self):
        # Exercise the example verbatim, including the helper boundary and
        # the caller's subtraction under the original specification.
        proposal = Path(__file__).resolve().parents[1]/'paper/PROPOSALS/result-intervals.md'
        example = (
            proposal.read_text().split('```ode\n', 1)[1].split('```', 1)[0]
            .replace('&[trace u8]', '[]vartime u8')
            .replace('&[u8]', '[]u8')
            # A definition has no `requires`: its recursion ends for every argument.
            .replace('    requires p <= end, end <= s.len\n    decreases end - p', '    decreases end - p').replace('p == end', 'p >= end')
            .replace('trace u64<345..501>', 'vartime u64 in 345..501')
            .replace('trace u64<0..156>', 'vartime u64 in 0..156')
        )
        # Chosen for the caller that subtracts 345 (Round 2 `mode` syntax).
        cid = 'qxykkujoilvecicdsg2tgiekqkwwazw5joeubwx33mwnecva4nmq'
        for arch in TARGETS:
            with self.subTest(arch=arch):
                receipt = self.pack(example, arch, 'plen')
                self.assertEqual(receipt['verdict'], 'shown')
                self.assertEqual(receipt['contract_b32'], cid)
                self.assertEqual(receipt['code']['functions'], 2)
                self.assertEqual({k for k, v in receipt['verifiers'].items() if v['ok']},
                                 {'odeverify', 'verify2'})
                data = self.obj.read_bytes()
                proof = delivered.proof_of(self.obj)
                self.assertEqual(proof.count(b'\nretbelow 501\nretfrom 345\n'), 1)
                # Remove the promise: the caller stops. Strengthen it by
                # one: the provider itself stops. No other byte of evidence changes.
                for lo, where in ((0, receipt['symbol']), (344, receipt['symbol']), (346, 'h0')):
                    modified = proof.replace(b'\nretfrom 345\n', f'\nretfrom {lo}\n'.encode() if lo else b'\n')
                    self.both_refuse(changed(data, body=modified), cid, where)
                for false in (example.replace('return i }', 'return 344 }'),
                              example.replace('return e - 345', 'return e - 346')):
                    with self.assertRaises(ode_audit.PackProofError):
                        self.pack(false, arch, 'plen')

    def test_result_bound_cannot_vanish_at_either_boundary(self):
        # A true equation and a false range. Exercise the producer's
        # counterexample and both receipt engines separately.
        for ty in ('u64 in 1..3', 'u64 in 1..'):
            order = 'contract (n:u64) -> '+ty+' { ensures result == 0 stack(0) }'
            _, _, decls = ode2_ocl.parse_ocl_file(order)
            self.assertEqual(next(iter(decls.values()))['ret_from'], 1)
            expected = ode_canon.canonicalize(order)
            source = 'extern "C" fn count(n:u64) -> '+ty+' ensures result == 0 stack(0) { return 0 }'
            for arch in TARGETS:
                with self.subTest(ty=ty, arch=arch):
                    with self.assertRaisesRegex(ode_audit.PackProofError, 'result >= 1'):
                        self.pack(source, arch)
                    weak = self.pack(source.replace('in 1..', 'in 0..'), arch)
                    self.assertEqual(weak['verdict'], 'shown')
                    self.assertNotEqual(weak['symbol'], expected['symbol'])
                    # Keep the code and arithmetic evidence. Change the
                    # order, its symbol and the matching proof section name.
                    blob = self.obj.read_bytes().replace(weak['canonical_ocl'].encode(), expected['canonical'].encode())
                    self.both_refuse(blob.replace(weak['symbol'].encode(), expected['symbol'].encode()),
                                     expected['contract_id'], expected['symbol'])

    def test_bad_ranges_stop_at_either_boundary(self):
        for ty in ('u64 in 0..n', 'u64 in n..', 'u64 in -1..2', 'u64 in 3..3', 'u64 in 4..=2',
                   'u8 in 256..300', 'u64 in 18446744073709551616..', '{ y: u64 | y > 0 }'):
            with self.subTest(ty=ty, step='receipt'):
                with self.assertRaisesRegex(ode2_ocl.OclErr, 'result'):
                    ode2_ocl.parse_ocl_file('contract (n:u64) -> '+ty+' { ensures result == 0 stack(0) }')
            for arch in TARGETS:
                source = 'extern "C" fn count(n:u64) -> '+ty+' ensures result == 0 stack(0) { return 0 }'
                with self.subTest(ty=ty, arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'result'):
                    self.pack(source,arch)

    def test_interval_endpoints(self):
        def translation(ty):
            contract = f'contract f() -> {ty} {{ ensures result == 1 stack(0) }}'
            c = ode2_ocl.parse_ocl_file(contract)[2]['f']
            return statement.contract_lines(c, 'f')
        self.assertEqual(translation('u64 in ..4'), translation('u64 in 0..4'))
        self.assertEqual(translation('u64'), translation('u64 in 0..'))
        self.assertEqual(translation('u8 in 1..=1'), translation('u8 in 1..2'))
        for bits in (8, 16, 32, 64):
            limit = 1 << bits
            bounds = translation(f'u{bits} in {limit-1}..= {limit-1}')
            self.assertIn(f'retfrom {limit-1}', bounds)
            self.assertEqual(f'retbelow {limit}' in bounds, bits < 64)
        for arch in TARGETS:
            with self.subTest(arch=arch):
                r = self.pack('''const HIGH: u64 = 18446744073709551615
extern "C" fn count(x: u64 in HIGH..) -> (r:u64 in HIGH..=HIGH)
    ensures r == x stack(0) { return x }''', arch)
                self.assertEqual(r['verdict'], 'shown')
                self.assertIn('retfrom 18446744073709551615', self.rows())
                self.assertFalse(any(s.startswith('retbelow ') for s in self.rows()))
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'empty'):
                    self.pack('extern "C" fn count() -> u8 in 5..9 ensures result == 5, result < 5 { return 5 }', arch)

    def test_word_counter_is_a_number_at_the_call_boundary(self):
        # The helper consumes a pair of 32-bit words, but the caller
        # must establish a bound on the whole 64-bit argument.
        limit = 2**64 - 32
        example = '''spec fn plus(x: [4]u32, n: u64) -> [4]u32 {
    let t = counter(n)
    [x[0] +% lo(t), x[1] +% hi(t), x[2], x[3]]
}
fn put(out dst: [4]u32, x: [4]u32, n: u64)
    requires n <= 18446744073709551584
    ensures dst == plus(x, n)
    stack(0)
{
    let v = x.u32x4(0)
    dst.u32x4(0) := v +% u64_to_vec(n)
}
extern "C" fn count(out dst: [4]u32, x: [4]u32, n: u64)
    requires n + 31 <= 18446744073709551615
    ensures dst == plus(x, n)
    stack(64)
{
    put(dst, x, n)
}
'''
        for arch in TARGETS:
            with self.subTest(arch=arch):
                r = self.pack(example, arch)
                self.assertEqual(r['verdict'], 'shown')
                rows = self.rows()
                self.assertIn(f'below n {limit + 1}', rows)
                self.assertIn(f'linpre {limit} a2 -1', rows)
                # `plus` is given the number and makes the pair of words itself.
                self.assertTrue(any(line.startswith('def ') and '(call counter (name ' in line for line in rows))
                self.assertIn('hidden a2', rows)
                # Admit exactly one extra value at the caller, with the
                # helper, code and arithmetic evidence held fixed.
                weaker = example.replace('n + 31', 'n + 30')
                order = ode_canon.canonicalize_ode(weaker, fn_name='count', target=arch)
                blob = rebound(self.obj.read_bytes(), r['symbol'], order)
                self.both_refuse(blob, order['contract_id'], order['symbol'])
                with self.assertRaises(ode_audit.PackProofError):
                    self.pack(weaker, arch)
                # A byte writer that calls a word helper uses the same
                # numeric bound and spells out the counter at the call.
                head, caller = example.split('extern "C"')
                byte_caller = caller.replace('[4]u32', '[16]u8', 1).replace(
                    '== plus(x, n)', '== bytes_of(plus(x, counter(n)))')
                with self.assertRaisesRegex(ode_audit.PackProofError, '4-byte aligned'):
                    self.pack(head + 'extern "C"' + byte_caller, arch)
                aligned = byte_caller.replace('requires n', 'requires aligned(dst, 4), n')
                r = self.pack(head + 'extern "C"' + aligned, arch)
                self.assertEqual(r['verdict'], 'shown')
                self.assertIn(f'below n {limit + 1}', self.rows())

    def test_scalar_result_never_comes_from_an_incidental_register(self):
        import odec
        # x already occupies the result register on AArch64. A call can
        # also leave a value there on either target. Neither is a return.
        head = 'extern "C" fn count(x: vartime u64) -> vartime u64 ensures result == x stack(32) { '
        echo = 'fn echo(x: vartime u64) -> (y: vartime u64) ensures y == x stack(0) { return x }\n'
        for arch, other in (('x86_64', 'arm64'), ('arm64', 'x86_64')):
            for body in ('', 'return', 'if x == 0 { return 0 }', 'if x == 0 { return } return x',
                         'for p in 0..x { return x }', 'echo(x)',
                         f'for {arch} {{ if x == 0 {{ return 0 }} }} for {other} {{ return x }}'):
                src = echo + head + body + ' }'
                self.src.write_text(src)
                for act in (lambda: odec.compile_info(str(self.src), 'count', target=arch),
                            lambda: self.pack(src, arch)):
                    with self.subTest(arch=arch, body=body), self.assertRaisesRegex(
                            ode_unified.UnifiedErr, r'line 2: .*count.*return EXPR'):
                        act()
            for body in ('if x == 0 { return 0 } else { return x }', 'return echo(x)',
                         'if 1 == 1 { return x }', f'for {arch} {{ return x }} for {other} {{ }}'):
                with self.subTest(arch=arch, complete=body):
                    self.assertEqual(self.pack(echo + head + body + ' }', arch)['verdict'], 'shown')

    def test_call_result_matches_its_use_even_on_a_tail_jump(self):
        import odec
        helper = 'fn emit(out dst: [1]u8, x: u8) ensures dst == [x] stack(0) { dst[0] := x }\n'
        head = helper + 'extern "C" fn count(out dst: [1]u8, x: u8) '
        end = 'ensures dst == [x] stack(32) { '
        scalar = head + '-> u64 ensures result == x ' + end
        writer = head + end
        call = 'emit(out dst, x)'
        for arch in TARGETS:
            for prefix, body, why in ((scalar, 'return '+call, 'emit.*no scalar result'),
                                      (scalar, 'let n = '+call+' return n', 'emit.*no scalar result'),
                                      (writer, 'dst[0] := x return x', 'count.*no scalar result')):
                with self.subTest(arch=arch, body=body), self.assertRaisesRegex(ode_unified.UnifiedErr, why):
                    self.src.write_text(prefix + body + ' }')
                    odec.compile_info(str(self.src), 'count', target=arch)
            for prefix, body in ((scalar, call+' return x'), (writer, call), (writer, call+' return'),
                                 (writer, 'return '+call)):
                with self.subTest(arch=arch, valid=body):
                    self.assertEqual(self.pack(prefix + body + ' }', arch)['verdict'], 'shown')

    def test_template_result_agrees_with_its_declaration(self):
        head = 'extern "C" fn count(x: u64) -> u64 ensures result == x stack(0) { '
        for arch in TARGETS:
            for decl, call, why in [('-> u64 { }', 'return pick(x)', 'pick.*return EXPR'),
                                    ('-> u64 { return }', 'pick(x) return x', 'pick.*return EXPR'),
                                    ('{ return x }', 'return pick(x)', 'pick.*no result')]:
                with self.subTest(arch=arch, decl=decl), self.assertRaisesRegex(ode_unified.UnifiedErr, why):
                    self.pack('inline fn pick(x: u64) '+decl+'\n'+head+call+' }', arch)
            src = 'inline fn pick(x: u64) -> u64 { x }\n'+head+'return pick(x) }'
            self.assertEqual(self.pack(src, arch)['verdict'], 'shown')

    def test_else_if_keeps_the_entire_template_expansion_in_its_arm(self):
        src = '''spec fn pick(x: nat) -> nat { if x == 2 { 99 } else { x } }
inline fn read(x: vartime u64) -> vartime u64 { let a = x let b = a return b }
extern "C" fn count(n: vartime u64) -> vartime u64 ensures result == pick(n) stack(0) {
    if n == 1 { return 1 }
    else if read(n) == 2 { return 99 }
    return n
}'''
        explicit = src.replace('else if read(n) == 2 { return 99 }',
                               'else { let a = n let b = a if b == 2 { return 99 } }')
        for arch in TARGETS:
            with self.subTest(arch=arch):
                self.assertEqual(self.pack(explicit, arch)['verdict'], 'shown')
                expected = self.obj.read_bytes()
                self.assertEqual(self.pack(src, arch)['verdict'], 'shown')
                self.assertEqual(self.obj.read_bytes(), expected)
                with self.assertRaises(ode_audit.PackProofError):
                    self.pack(src.replace('result == pick(n)', 'result == n'), arch)

    def test_loop_initial_call_contributes_frame_and_features(self):
        src = '''fn first(n: vartime u64 in 0..3) -> vartime u64 in 0..3 ensures result == n stack(64) {
    for x86_64 needs(avx) { return n }
    for arm64 needs(sha2) { return n }
}
extern "C" fn count(n: vartime u64 in 0..3) -> vartime u64 ensures result == n {
    for i in first(n)..2 { }
    return n
}'''
        for arch, feature in [('x86_64','avx'), ('arm64','sha2')]:
            with self.subTest(arch=arch):
                written = self.pack(src.replace('for i in first(n)', 'let lo = first(n) for i in lo'), arch)
                direct = self.pack(src, arch)
                self.assertEqual(direct['verdict'], 'shown')
                self.assertEqual(direct['obligations']['needs'], [feature])
                self.assertEqual(direct['obligations']['stack'], '80')
                self.assertEqual(direct['contract_b32'], written['contract_b32'])
            with self.subTest(arch=arch, void=True), self.assertRaisesRegex(ode_unified.UnifiedErr, 'emit.*no scalar result'):
                self.pack('''fn emit(x: vartime u8, out dst: [1]u8) ensures dst == [x] { dst[0] := x }
extern "C" fn count(x: vartime u8, out dst: [1]u8) ensures dst == [x] {
    for i in emit(x, out dst)..2 { }
}''', arch)

    def test_repeated_tests_cannot_move_template_statements_before_the_loop(self):
        import odec
        src = '''inline fn start(x: vartime u64) -> vartime u64 { let y = x return y }
inline fn end(x: vartime u64) -> vartime u64 { return x }
extern "C" fn count(n: vartime u64 in 0..3) -> vartime u64 ensures result == n {
    for i in start(0)..end(n) { }
    var p: u64 := 0
    while p < end(n) invariant p <= n decreases n - p { p := p + 1 }
    return n
}'''
        for arch in TARGETS:
            with self.subTest(arch=arch):
                # The bound establishes nonnegativity of the while measure.
                # The template expansion must give exactly the written tests
                # with or without that proof clause.
                for program in (src, src.replace('invariant p <= n ', '')):
                    self.src.write_text(program.replace('start(0)', '0').replace('end(n)', 'n'))
                    explicit = odec.assembly(str(self.src), 'count', target=arch)
                    self.src.write_text(program)
                    self.assertEqual(odec.assembly(str(self.src), 'count', target=arch), explicit)
                self.assertEqual(self.pack(src, arch)['verdict'], 'shown')
            for site in ('..', '< '):
                with self.subTest(arch=arch, site=site), self.assertRaisesRegex(ode_unified.UnifiedErr, 'repeated.*statements'):
                    self.pack(src.replace(site+'end(n)', site+'start(n)'), arch)

    def test_tail_transfer_checks_the_caller_not_just_the_callee(self):
        def source(arg, echo, caller):
            return f'''fn echo(x:vartime u64 in {arg}..501) -> vartime u64 in {echo}..501
    ensures result == x stack(0) {{ return x }}
extern "C" fn count(x:vartime u64 in {arg}..501) -> vartime u64 in {caller}..501
    ensures result == x stack(64) {{ return echo(x) }}
'''
        for arch in TARGETS:
            with self.subTest(arch=arch):
                # The caller's bound can follow from the equation and its own
                # input, even when echo's result type admits zero.
                for lo, wanted in ((0, 345), (345, 0)):
                    r = self.pack(source(345, lo, wanted), arch)
                    self.assertEqual(r['verdict'], 'shown')
                    jump = 'i 0 4 .b h0' if arch == 'arm64' else 'i 0 5 .jmp h0'
                    self.assertIn(jump, self.rows())
                    self.assertIn(f'RESULT TYPE:       vartime u64 in {wanted}..501', ode_audit.format_audit_report(r))
                with self.assertRaises(ode_audit.PackProofError):
                    self.pack(source(344, 0, 345), arch)
                # Now let both sides return 344, prove that, and strengthen
                # only the caller. This reaches the readers' tail-exit path.
                r = self.pack(source(344, 0, 344), arch)
                new = r['canonical_ocl'].replace('-> vartime u64 in 344..501', '-> vartime u64 in 345..501')
                cid = ode_canon.blake3_b32(new.encode())
                self.assertNotEqual(cid, r['contract_b32'])
                blob = self.obj.read_bytes().replace(r['canonical_ocl'].encode(), new.encode())
                self.both_refuse(blob.replace(r['symbol'].encode(), ('accord_'+cid).encode()), cid, 'accord_'+cid)

    def test_stack_must_reach_the_selected_implementation(self):
        head = 'extern "C" fn count(n: vartime u64) -> u64 ensures result == n '
        for where, body in (
                ('stack', 'stack(0) stack(8) { return n }'),
                ('decreases', 'decreases n decreases n stack(0) { return n }'),
                ('stack', '{ for x86_64 stack(16) { return n } }'),
                ('calling', '{ for x86_64 calling { args(n = rax) } { return n } }'),
                ('calling', 'calling { args(n = rax) } { return n }'),
                ('stack', 'stack(8) { for x86_64 stack(0) asm {\nmov rax, rdi\nret\n} }'),
                ('stack', '{ for x86_64 stack(8) stack(0) asm {\nmov rax, rdi\nret\n} }')):
            with self.subTest(body=body), self.assertRaisesRegex(ode_unified.UnifiedErr, where):
                self.pack(head + body, 'x86_64')

    def test_target_stack_and_features_reach_the_caller(self):
        # No vector instruction in the caller or helper. Only the chosen
        # target's declared duties can account for the feature and size.
        src = '''fn seven(n: vartime u64) -> vartime u64 ensures result == 7 {
    for x86_64 needs(avx) stack(64) asm {
        mov rax, 7
        ret
    }
    for arm64 needs(sha2) stack(96) asm {
        mov x0, 7
        ret
    }
}
extern "C" fn count(n: vartime u64) -> vartime u64 ensures result == 8 {
    let x = seven(n)
    return x + 1
}
'''
        for arch, cap, feature in (('x86_64', '80', 'avx'), ('arm64', '112', 'sha2')):
            with self.subTest(arch=arch):
                receipt = self.pack(src, arch)
                self.assertEqual(receipt['verdict'], 'shown')
                self.assertEqual(receipt['obligations']['stack'], cap)
                self.assertEqual(receipt['obligations']['needs'], [feature])
        # The other target's call must not add an obligation here.
        per_target = '''fn pick(n: u64) -> u64 ensures result == n {
    for x86_64 needs(avx512) { return n }
    for arm64 needs(sha2) { return n }
}
extern "C" fn count(n: u64) -> u64 ensures result == n {
    for x86_64 { return pick(n) }
    for arm64 { return n }
}
'''
        for arch, needs in (('x86_64', ['avx512']), ('arm64', [])):
            with self.subTest(arch=arch, selective=True):
                receipt = self.pack(per_target, arch)
                self.assertEqual(receipt['verdict'], 'shown')
                self.assertEqual(receipt['obligations']['needs'], needs)
                self.assertEqual(receipt['code']['functions'], 2 if needs else 1)

    def test_fix_preserves_each_targets_declared_needs(self):
        # No instruction in this function happens to require a feature.
        # The written requirements must still reach the caller's order.
        pick = '''fn pick(n: u64) -> u64 ensures result == n {
    for x86_64 needs(avx) { return n }
    for arm64 needs(sha2) { return n }
}
'''
        caller = '''extern "C" fn count(n: u64) -> u64 ensures result == n {
    return pick(n)
}
'''
        separate = 'proto P { const K: u64 = 7 }\nmodule M = fix(P)\n'
        fixed = 'proto P needs(avx, sha2) {\n' + pick + '}\nmodule M = fix(P)\n'
        for arch, feature in [('x86_64','avx'), ('arm64','sha2')]:
            plain = self.pack(pick + caller, arch)
            self.assertEqual(plain['obligations']['needs'], [feature])
            for tag, src in [('other module', separate + pick + caller),
                             ('member', fixed + caller.replace('pick(n)', 'M.pick(n)')),
                             ('template', fixed + 'inline fn use_pick(x: u64) -> u64 { return M.pick(x) }\n'
                              + caller.replace('pick(n)', 'use_pick(n)'))]:
                with self.subTest(arch=arch, context=tag):
                    receipt = self.pack(src, arch)
                    self.assertEqual(receipt['obligations']['needs'], [feature])
                    self.assertEqual(receipt['contract_b32'], plain['contract_b32'])
                    for v in ('odeverify','verify2'):
                        self.assertTrue(receipt['verifiers'][v]['ok'])

    def test_module_member_does_not_capture_a_field(self):
        src = '''record Point { value: u64, }
extern "C" fn count(M: Point) -> u64 ensures result == M.value { return M.value }
'''
        fixed = 'proto P { const value: u64 = 7 }\nmodule M = fix(P)\n' + src
        for target in TARGETS:
            with self.subTest(target=target):
                plain, grouped = self.pack(src, target), self.pack(fixed, target)
                self.assertEqual(plain['contract_b32'], grouped['contract_b32'])
                self.assertEqual(grouped['verdict'], 'shown')

    def test_mixin_must_cover_a_target_requirement(self):
        for target, feature in [('x86_64','avx'), ('arm64','sha2')]:
            src = f'''proto Base {{ fn f(n: u64) -> u64 ensures result == n {{ return n }} }}
mixin Fast on Base {{
    override fn f(n: u64) -> u64 ensures result == n {{
        for {target} needs({feature}) {{ return n }}
    }}
}}
module M = fix(Fast mix Base)
extern "C" fn count(n: u64) -> u64 ensures result == n {{ return M.f(n) }}
'''
            with self.subTest(target=target):
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'contravariant'):
                    self.pack(src,target)
                ok = self.pack(src.replace('Fast on Base', f'Fast on Base needs({feature})'), target)
                self.assertEqual(ok['obligations']['needs'], [feature])

    def test_fixed_helper_in_a_growing_frame(self):
        # The argument to the helper is zero. The size of the caller's
        # stack comes from its own entry argument, even after a move.
        for arch in TARGETS:
            for tail, call, slots in ((True, 'return seven(0)', 3),
                                      (False, 'let x = seven(0)\n    return x + 1', 4)):
                for linear in (False, True):
                    q = '((n - 3) / 5)'
                    units = q if linear else 'bits' + q
                    threshold = 3 + 5 * (slots if linear else 2**(slots-1))
                    source = f'''fn seven(x: vartime usize) -> vartime u64
    ensures result == 7 stack(64) {{ return 7 }}
extern "C" fn count(n: vartime usize) -> vartime u64
    requires n >= {threshold}
    ensures result == {7 if tail else 8}
    stack(16 + 16 * {units})
{{
    {call}
}}
'''
                    with self.subTest(arch=arch, tail=tail, linear=linear):
                        r = self.pack(source, arch)
                        self.assertEqual(r['verdict'], 'shown')
                        stmt = '\n'.join(self.rows())
                        op = ('.b' if tail else '.bl') if arch == 'arm64' else ('.jmp' if tail else '.call')
                        self.assertIn(op + ' h0', stmt)
                        self.assertIn(('stacklin' if linear else 'stackbits') + ' 16 a0 3 5', stmt)
                        data = self.obj.read_bytes()
                        proof = delivered.proof_of(self.obj)
                        self.assertEqual(proof.count(b'\nstack 64\n'), 1)
                        # With the same caller, a callee allowed even one
                        # more byte no longer fits at the lower endpoint.
                        more = proof.replace(b'\nstack 64\n', b'\nstack 65\n')
                        self.both_refuse(changed(data, body=more), r['contract_b32'], r['symbol'])
                        for short in (source.replace(f'>= {threshold}', f'>= {threshold-1}'),
                                      source.replace('16 * ', '0 * ')):
                            with self.assertRaises(ode_audit.PackProofError):
                                self.pack(short, arch)

    def test_interval_at_a_join_and_a_loop(self):
        source = '''spec fn pos(s: []u8) -> nat { if s[0] == 0 { 345 } else { 500 } }
fn pick(s: []vartime u8) -> vartime u64 in 345..=500
    requires s.len == 1 ensures result == pos(s)
{
    if s[0] == 0 { return 345 }
    return 500
}
extern "C" fn count(s: []vartime u8, x: vartime u8) -> vartime u64 in 0..156
    requires s.len == 1 ensures result == pos(s)-345 stack(64)
{
    let p = pick(s)
    %s
    return p - 345
}
'''
        for place in ('var t: u64 := 0\n    if x > 0 { t := 1 }\n    join invariant t <= 1',
                      'for i in 0..1 invariant s.len == 1 { }'):
            for arch in TARGETS:
                with self.subTest(arch=arch, place=place):
                    r = self.pack(source % place, arch)
                    self.assertEqual(r['verdict'], 'shown')
                    self.assertIn('retbelow 501\nretfrom 345', '\n'.join(self.rows()))
                    with self.assertRaises(ode_audit.PackProofError):
                        self.pack((source % place).replace('345..=500', '344..=500'), arch)

    def test_ordinary_call_with_output_and_direct_recursion(self):
        fill = '''spec fn ys(x: u8) -> [8]u8 { [x for i in 0..8] }
spec fn pos(x: nat) -> nat { x+345 }
fn fill(out o: [8]u8, x: vartime u8) -> vartime u64 in 345..601
    ensures o == ys(x), result == pos(x)
{
    for i in 0..8 invariant o[0..i] == ys(x)[0..i] { o[i] := x }
    return x+345
}
extern "C" fn count(out o: [8]u8, x: vartime u8) -> vartime u64 in 0..256
    ensures o == ys(x), result == pos(x) - 345 stack(128)
{
    let v = fill(o,x)
    return v - 345
}
'''
        recursive = '''extern "C" fn count(n: vartime u64 in 0..9) -> vartime u64 in 345..346
    decreases n ensures result == 345 stack(64 + 64 * n)
{
    if n == 0 { return 345 }
    return count(n - 1)
}
'''
        for arch in TARGETS:
            with self.subTest(arch=arch):
                r = self.pack(fill, arch)
                self.assertEqual(r['verdict'], 'shown')
                data = self.obj.read_bytes()
                weaker = delivered.proof_of(self.obj).replace(b'\nretfrom 345\n', b'\n')
                self.both_refuse(changed(data, body=weaker), r['contract_b32'], r['symbol'])
                r = self.pack(recursive, arch)
                self.assertEqual(r['verdict'], 'shown')
                call = '.bl ' if arch == 'arm64' else '.call '
                self.assertTrue(any(call + r['symbol'] in s for s in self.rows()))

    def test_fields_and_elements_do_not_lose_promises(self):
        for source in (
            '''record Pair { x: u64 in 1..3, y: u64 }
extern "C" fn count(out o: Pair) ensures o.x == 0, o.y == 1 stack(0) {
    o.x := 0
    o.y := 1
}''',
            '''extern "C" fn count(out o: [1]u8 in 1..3) ensures o == [0] stack(0) { o[0] := 0 }''',
            '''extern "C" fn count(mut o: [1]u8 ~> [1]u8 in 1..3) ensures o == [0] stack(0) { o[0] := 0 }''',
        ):
            for arch in TARGETS:
                with self.subTest(source=source,arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'field|element'):
                    self.pack(source,arch)
        with self.assertRaisesRegex(ode2_ocl.OclErr, 'element'):
            ode2_ocl.parse_ocl_file('contract (out o: [1]u8 in 1..3) { ensures o == [0] stack(0) }')

    def test_zero_based_range_and_input_lower_bound_survive(self):
        for arch in TARGETS:
            source = '''extern "C" fn count(x: u64 in 1..4) -> u64 in 0..=2
    ensures result == x - 1 stack(0) { return x - 1 }'''
            with self.subTest(arch=arch):
                self.assertEqual(self.pack(source,arch)['verdict'], 'shown')
                for change in (source.replace('1..4','0..4'), source.replace('0..=2','0..2')):
                    with self.assertRaises(ode_audit.PackProofError):
                        self.pack(change,arch)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'result'):
                    self.pack(source.replace('stack(0)', ', result < 0 stack(0)'),arch)

    def test_result_equation_and_range_are_separate(self):
        with self.assertRaisesRegex(ode2_ocl.OclErr, 'equation'):
            ode2_ocl.parse_ocl_file('contract (x: u64) -> u64 in 0..3 { ensures x == x stack(0) }')
        for arch in TARGETS:
            with self.subTest(arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'bool result'):
                self.pack('extern "C" fn count() -> bool ensures result == 1, result < 1 stack(0) { return 1 }',arch)

    def test_a_refinement_cannot_widen_a_byte(self):
        _,_,decls = ode2_ocl.parse_ocl_file('contract f(x: u8 in 0..300) -> u8 in 0..300 { ensures result == x stack(0) }')
        self.assertEqual(decls['f']['ret_below'],256)
        self.assertIn(('bin','<',('name','x'),('num',256)),decls['f']['asks'])
        for arch in TARGETS:
            with self.subTest(arch=arch), self.assertRaises(ode_audit.PackProofError):
                self.pack('extern "C" fn count() -> u8 in 0..300 ensures result == 299 stack(0) { return 299 }',arch)


if __name__ == '__main__':
    unittest.main()
