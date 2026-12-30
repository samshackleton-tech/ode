"""The same spelling can name a function and its argument in one file."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import delivered
import ode_audit
import ode_canon
import ode_unified
from by_hash import by_hash
from elf_fixture import rebound


MATH = '''spec fn plus(x: nat) -> nat { x + 1 }
spec fn next(plus: nat) -> nat { plus(plus) }
'''
CLIENT = '''use math = "math.ode"
spec fn plus(n: nat) -> nat { n + 2 }
extern "C" fn apply(b: u64 in 0..256) -> u64
    ensures result == math.next(b)
    stack(0)
{ return b + 1 }
'''


class Bindings(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name)
        self.math = root / 'math.ode'
        self.entry = root / 'entry.ode'
        self.obj = root / 'library.o'

    def write(self, text):
        self.entry.write_text(by_hash(self.entry.parent, text))

    def pack(self, target):
        return ode_audit.pack_verified(str(self.entry), str(self.obj), fn_name='apply',
                                       target=target, verifier='both')

    def test_constant_branch_keeps_its_lexical_scope(self):
        for target in ('arm64', 'x86_64'):
            for block in ('{ let x = 7 }', 'if 1 == 1 { let x = 7 }',
                          'if 1 == 0 { let x = 3 } else { let x = 7 }'):
                with self.subTest(target=target, block=block):
                    src = 'extern "C" fn apply(x: u64) -> u64 ensures result == x stack(0) { ' + block + ' return x }'
                    self.write(src)
                    self.assertEqual(self.pack(target)['verdict'], 'shown')
                    self.write(src.replace('result == x', 'result == 7'))
                    with self.assertRaisesRegex(ode_audit.PackProofError, 'return value'):
                        self.pack(target)

    def test_duplicate_module_alias_does_not_select_the_second(self):
        self.math.write_text(MATH.replace('x + 1', 'x + 2'))
        self.math.with_name('second.ode').write_text(MATH)
        self.write(CLIENT.replace('spec fn plus', 'use math = "second.ode"\nspec fn plus'))
        with self.assertRaisesRegex(ode_unified.UnifiedErr, 'duplicate.*math'):
            self.pack('arm64')

    def test_client_cannot_change_an_imported_equation(self):
        # Choose the agreement without the importing file or either body.
        wanted = ode_canon.canonicalize(MATH + 'contract (b: u64 in 0..256) -> u64 {\n'
                                         '    ensures result == next(b)\n    stack(0)\n}\n')
        self.math.write_text(MATH)
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.write(CLIENT)
                actual = ode_canon.canonicalize_file(str(self.entry), 'apply', target=target)
                self.assertEqual(actual['canonical'], wanted['canonical'])
                self.assertEqual(self.pack(target)['verdict'], 'shown')
                result = ode_audit.audit_binary(str(self.obj), contract=wanted['contract_id'],
                                                 verifier='both')
                self.assertEqual(result['verdict'], 'shown')
                self.obj.unlink()
                self.write(CLIENT.replace('return b + 1', 'return b + 2'))
                with self.assertRaisesRegex(ode_audit.PackProofError, 'return value'):
                    self.pack(target)
                self.assertFalse(self.obj.exists())

    def test_helper_clause_keeps_callee_separate_from_value(self):
        program = '''spec fn plus(x: nat) -> nat { x + 1 }
fn step(plus: u8) -> u64 ensures result == plus(plus) stack(0) { return plus + 1 }
extern "C" fn apply(b: u64 in 0..256) -> u64 ensures result == plus(b) stack(0) { return step(b) }
'''
        self.write(program)
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.assertEqual(self.pack(target)['verdict'], 'shown')
                self.assertIn(b'\nreturns (call f0 (name plus))\n', delivered.proof_of(self.obj))

    def test_imports_cannot_borrow_declarations_from_the_client(self):
        for local, other in [
            ('spec fn next(x: nat) -> nat { plus(x) }', 'spec fn plus(n: nat) -> nat { n + 2 }'),
            ('spec fn next(x: nat) -> nat { x + delta }', 'const delta: u64 = 2'),
            ('fn next(x: u8) -> u64 ensures result == x + 2 { return plus(x) }',
             'fn plus(n: u8) -> u64 ensures result == n + 2 { return n + 2 }'),
        ]:
            with self.subTest(local=local):
                self.math.write_text(local)
                client = by_hash(self.entry.parent, 'use math = "math.ode"\n' + other + '\n')
                self.write(client)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, r'math\.ode: line 1:.*(plus|delta)'):
                    ode_unified.parse_unified(client, str(self.entry))

    def test_what_was_there_at_entry_has_one_name_and_one_place(self):
        """`old(b)` is what the `mut` parameter `b` held at entry. It stands on the right of `==`, and nothing else stands there for it."""
        for clauses, said in {
            "requires old(b)[0] < 3 ensures result == 0, b == old(b)": "`old\\(...\\)` has no place in a `requires`",
            "ensures old(b)[0] == result, b == old(b)": "`old\\(...\\)` stands on the right of `==`",
            "ensures result == b[0], b == old(b)": "write `old\\(b\\)`",
            "ensures result == 0, b == [b[0], old(b)[1]]": "write `old\\(b\\)`",
            "ensures result == old(k), b == old(b)": "can only refer to a `mut` parameter",
        }.items():
            for target in ("x86_64", "arm64"):
                with self.subTest(clauses), self.assertRaisesRegex(ode_unified.UnifiedErr, said):
                    ode_unified.parse_unified(f'extern "C" fn f(mut b: [2]u8, k: u64) -> u64\n    {clauses}\n    stack(0)\n{{ return b[0] }}\n', "<old>", target=target)

    def test_an_invariant_says_which_array_it_means(self):
        """In a loop too: what a `mut` array holds now is said by `b == ...` or `b[lo..hi] == ...`, and what it held at entry by `old(b)`."""
        for invariant, said in {
            "x == b[0]": "write `old\\(b\\)`", "b == b": "write `old\\(b\\)`", "b == [b[j] for j in 0..2]": "write `old\\(b\\)`",
            "b[0..2] == b[0..2]": "write `old\\(b\\)`", "b[0..b[0]] == old(b)[0..b[0]]": "write `old\\(b\\)`",
            "x == old(b)[0]": None, "b == old(b)": None, "b[0..2] == old(b)[0..2]": None, "i <= b.len": None, "x == [b * x for b in 0..2][1]": None,
        }.items():
            for target in ("x86_64", "arm64"):
                src = ('extern "C" fn f(mut b: [2]u8) -> u64\n    ensures result == old(b)[0], b == old(b)\n    stack(0)\n{\n    let x: u64 = b[0]\n'
                       f"    for i in 0..2 invariant {invariant} {{ }}\n    return x\n}}\n")
                with self.subTest(invariant):
                    if said is None: ode_unified.parse_unified(src, "<old>", target=target)
                    else:
                        with self.assertRaisesRegex(ode_unified.UnifiedErr, said): ode_unified.parse_unified(src, "<old>", target=target)

    def test_the_two_sides_of_what_an_invariant_says_of_an_array(self):
        """They are as long, and of elements of one size; and where the one is a part, so is the other."""
        for a, invariant, said in (
            ("[4]u8", "o == a", None), ("[8]u8", "o[0..i] == a[0..i]", None), ("[4]u8", "o[0..i] == [a[j] for j in 0..i]", None),
            ("[8]u8", "o == a", "`o` has 4 elements, and `a` has 8"), ("[4]u8", "o == [a[0], a[1], 2, 3, 4]", "`o` has 4 elements, and .* has 5"),
            ("[4]u8", "o[0..i] == a", "say which part of `a` that is: `o\\[0..i\\] == a\\[0..i\\]`"),
            ("[4]u16", "o[0..i] == a[0..i]", "the elements of `o` have 8 bits, and those of `a` have 16"),
        ):
            for target in ("x86_64", "arm64"):
                src = f'extern "C" fn f(out o: [4]u8, a: {a})\n    ensures o == [0 for j in 0..4]\n    stack(0)\n{{\n    for i in 0..4 invariant {invariant} {{ o[i] := 0 }}\n}}\n'
                with self.subTest(invariant):
                    if said is None: ode_unified.parse_unified(src, "<sides>", target=target)
                    else:
                        with self.assertRaisesRegex(ode_unified.UnifiedErr, said): ode_unified.parse_unified(src, "<sides>", target=target)

    def test_a_value_field_is_not_an_import(self):
        self.math.write_text('const len: u64 = 7\n')
        self.write('''use lib = "math.ode"
extern "C" fn apply(lib: []vartime u8) -> vartime u64
    requires lib.len <= 64
    ensures result == lib.len
    stack(0)
{ return lib.len }
''')
        wanted = ode_canon.canonicalize('''contract (s: []vartime u8) -> vartime u64 {
    requires s.len <= 64
    ensures result == s.len
    stack(0)
}''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.assertEqual(self.pack(target)['contract_b32'], wanted['contract_id'])

    def test_function_names_also_work_after_a_module_dot(self):
        for spec, code in (('on', 'mix'), ('mix', 'on')):
            self.math.write_text(f'''spec fn {spec}(v: nat) -> nat {{ v + 1 }}
inline fn {code}(v: u8) -> u64 {{ return v + 1 }}
''')
            self.write(f'''use lib = "math.ode"
inline fn {code}(v: u8) -> u64 {{ return v + 2 }}
extern "C" fn apply(x: u64 in 0..256) -> u64 ensures result == lib.{spec}(x) stack(0) {{
    return lib.{code}(x)
}}
''')
            for target in ('arm64', 'x86_64'):
                with self.subTest(target=target, code=code):
                    self.assertEqual(self.pack(target)['verdict'], 'shown')

    def test_template_and_loop_indices_reach_local_types(self):
        self.math.write_text('''type Row[k: nat] = [(k * 8)]u8
inline fn size(comptime n: u64) -> u64 {
    var tmp: Row[n]
    return tmp.len
}
inline fn sizes(out dst: [2]u8, comptime n: u64) {
    unroll j in 0..2 {
        var tmp: [(n * (1 + j))]u8
        dst[j] := tmp.len
    }
}
''')
        # A type name belongs to the file where the template is defined.
        # A qualified call is legal. A field expression is not a type.
        direct = '''use lib = "math.ode"
type Row[n: nat] = [(n * 4)]u8
extern "C" fn apply() -> u64 ensures result == 40 stack(48) {
    var left: Row[4]
    var right: [24]u8
    return left.len + right.len
}
'''
        self.write(direct.replace('Row[4]', 'lib.Row[2]'))
        with self.assertRaisesRegex(ode_unified.UnifiedErr, 'type.*lib.*local'):
            self.pack('x86_64')
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch, expansion='indexed alias'):
                self.write(direct)
                expected = self.pack(arch)['binary_b32']
                self.write(direct.replace('Row[4]', '[2 * 8]u8'))
                self.assertEqual(self.pack(arch)['binary_b32'], expected)
                self.write(direct.split('    var left:', 1)[0] + '''    let a = lib.size(2)
    let b = lib.size(1 + 2)
    return a + b
}
''')
                self.assertEqual(self.pack(arch)['binary_b32'], expected)
                self.write(self.entry.read_text().replace('lib.size(2)', 'lib.size(0)'))
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'positive compile-time constant'):
                    self.pack(arch)
            with self.subTest(arch=arch, expansion='loop'):
                self.write('''use lib = "math.ode"
extern "C" fn apply(out dst: [2]u8) ensures dst == [8, 16] stack(32) {
    lib.sizes(dst, 8)
}
''')
                expected = self.pack(arch)['binary_b32']
                # The same index in a function body used to reach the
                # allocator too late to determine the buffer length.
                self.write('''extern "C" fn apply(out dst: [2]u8) ensures dst == [8, 16] stack(32) {
    unroll j in 0..2 {
        var tmp: [(8 * (1 + j))]u8
        dst[j] := tmp.len
    }
}
''')
                self.assertEqual(self.pack(arch)['binary_b32'], expected)

    def test_repeated_blocks_keep_their_scope_and_template_result(self):
        # Only a return in the selected copy supplies the template
        # result. It does not return from the function using it.
        self.write('''inline fn choose(comptime n: u64) -> u64 {
    unroll i in 0..3 {
        let twice = 2 * i
        if i == n { return twice }
    }
    return 0
}
extern "C" fn apply(x: u64 in 0..256) -> u64 ensures result == x + 5 stack(0) {
    let twice = choose(2)
    unroll i in 0..2 { let twice = i + 10 }
    return twice + x + 1
}
''')
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                self.assertEqual(self.pack(arch)['verdict'], 'shown')

    def test_target_arm_can_return_a_template_value_only_to_its_caller(self):
        import odec
        # A target block followed by portable code is not the whole body.
        # Its local result supplies n. Only the caller returns from apply.
        text = '''inline fn choose(x: vartime u8, comptime k: u64) -> vartime u64 {
    for TARGET {
        if k == 1 { let v = x + 1 return v }
    }
    return x
}
extern "C" fn apply(x: vartime u64 in 0..256) -> vartime u64
    ensures result == x + DELTA
    stack(0)
{
    let v = 2
    let n = choose(x, 1)
    return n + v
}
'''
        for arch, other in [('x86_64', 'arm64'), ('arm64', 'x86_64')]:
            for target, delta in [(arch, 3), (other, 2)]:
                with self.subTest(arch=arch, target=target):
                    code = text.replace('TARGET', target).replace('DELTA', str(delta))
                    self.write(code)
                    received = self.pack(arch)
                    self.assertEqual(received['verdict'], 'shown')
                    self.assertEqual(odec.assembly(str(self.entry), 'apply', target=arch).count('    ret\n'), 1)
                    expected = delivered.parse_elf64(self.obj.read_bytes())['by_name']['.text'][0]['body']
                    both = ode_unified.parse_unified(code, str(self.entry), target=arch)
                    elf = odec.compile_info(str(self.entry), 'apply', target=arch, parsed=both)['elf']
                    self.assertEqual(delivered.parse_elf64(elf)['by_name']['.text'][0]['body'], expected)
            for arm in ('if x == 1 { return 7 }', '{ if x == 1 { return 7 } }'):
                with self.subTest(arch=arch, arm=arm):
                    code = text.replace('TARGET', arch).replace('DELTA', '2')
                    code = code.replace('if k == 1 { let v = x + 1 return v }', arm)
                    with self.assertRaisesRegex(ode_unified.UnifiedErr, 'choose.*return.*runtime'):
                        ode_unified.parse_unified(code, str(self.entry), target=arch)

    def test_template_feature_alternatives_stay_with_their_target(self):
        for arch, feature in [('x86_64', 'avx'), ('arm64', 'sha2')]:
            arm = f'for {arch} needs({feature}) {{ return 7 }}'
            caller = 'extern "C" fn apply() -> u64 ensures result == 8 stack(0) { return choose() + 1 }'
            for suffix in ('', 'return 2'):
                with self.subTest(arch=arch, portable=suffix):
                    template = 'inline fn choose() -> u64 { '+arm+' '+suffix+' }\n'
                    self.write(template+caller)
                    with self.assertRaisesRegex(ode_unified.UnifiedErr, 'features'):
                        self.pack(arch)
                    self.write(template+caller.replace('stack(0)', f'needs({feature}) stack(0)'))
                    receipt = self.pack(arch)
                    self.assertEqual(receipt['verdict'], 'shown')
                    self.assertEqual(receipt['obligations']['needs'], [feature])
            alternate = 'inline fn choose() -> u64 { '+arm+f' for {arch} {{ return 2 }} }}\n'
            self.write(alternate+caller.replace('== 8', '== 3'))
            self.assertEqual(self.pack(arch)['verdict'], 'shown')

    def test_runtime_branch_in_a_template_cannot_return_from_the_caller(self):
        # The template returns 7 or 3, so the caller should add one to
        # either. A return that survives expansion could skip the add.
        text = '''inline fn choose(x: vartime u8) -> vartime u64 {
    if x == 1 { return 7 }
    return 3
}
extern "C" fn apply(x: vartime u64 in 0..256) -> vartime u64
    ensures result == if x == 1 { 8 } else { 4 }
    stack(64)
{
    let n = choose(x)
    return n + 1
}
'''
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                self.write(text)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'choose.*return.*runtime'):
                    self.pack(arch)
                # A template with a single exit preserves the addition.
                one_exit = text.replace('if x == 1 { return 7 }\n    return 3',
                                        'var r: u64 := 3\n    if x == 1 { r := 7 }\n    return r')
                self.write(one_exit)
                answer = self.pack(arch)
                self.assertEqual(answer['verdict'], 'shown')

                # Separate proof boundary: at an ordinary call the result is held under its name, so its
                # type has to say how great it is. Then the return is split by the case that it tests.
                helper = text.replace('inline fn choose(x: vartime u8)', 'extern "C" fn choose(x: vartime u64 in 0..256)').replace('-> vartime u64 {',
                    '-> vartime u64 ensures result == if x == 1 { 7 } else { 3 } stack(0) {')
                self.write(helper)
                self.assertEqual(ode_audit.pack_verified(str(self.entry), str(self.obj), fn_name='choose',
                                                        target=arch, verifier='both')['verdict'], 'shown')
                requested = ode_canon.canonicalize_ode(helper, fn_name='apply', target=arch)
                self.assertEqual(requested['contract_id'], answer['contract_b32'])
                with self.assertRaisesRegex(ode_audit.PackProofError, 'need entail') as stopped:
                    self.pack(arch)
                self.assertEqual(stopped.exception.fn_sym, 'apply')
                self.write(helper.replace('-> vartime u64 ensures', '-> vartime u64 in 0..8 ensures'))
                answer = self.pack(arch)
                self.assertEqual((answer['verdict'], answer['contract_b32']), ('shown', requested['contract_id']))

    def test_expansion_is_bounded_and_runtime_counts_stay_in_loops(self):
        src = '''extern "C" fn apply(n: vartime u64) -> u64 ensures result == 0 stack(0) {
    unroll i in 0..LIMIT { unroll j in 0..100 { let n = i + j } }
    return 0
}
'''
        for bound, why in [('n', 'constant bounds'), ('100', '8192')]:
            self.write(src.replace('LIMIT', bound))
            with self.subTest(bound=bound), self.assertRaisesRegex(ode_unified.UnifiedErr, why):
                self.pack('arm64')

    def test_copy_limit_is_shared_by_calls_and_repetition_per_target(self):
        import ode2_parse, ode2_proto
        def stage(body, templates=''):
            text = (templates + '\nextern "C" fn apply() -> u64 ensures result == 0 stack(0) {\n'
                    + body + '\n}')
            ode2_proto.stage_file(ode2_parse.parse_ode2(text), target="arm64")

        arm = 'unroll i in 0..4097 {} return 0'
        with self.subTest(case='two targets'):
            stage('for arm64 { ' + arm + ' } for x86_64 { ' + arm + ' }')
        with self.subTest(case='both forms'), self.assertRaisesRegex(ode2_proto.Ode2ProtoErr, '8192'):
            stage('unroll i in 0..4097 { empty() } return 0', 'inline fn empty() {}')
        # No repetition or emitted instructions, yet 16383 template copies.
        tree = 'inline fn f0() {}\n' + ''.join(
            f'inline fn f{i}() {{ f{i-1}() f{i-1}() }}\n' for i in range(1, 14))
        with self.assertRaisesRegex(ode2_proto.Ode2ProtoErr, '8192'):
            stage('f13() return 0', tree)

    def test_void_template_branches_end_in_calls(self):
        # The call at the end of each arm is a statement. A compile-time
        # choice must emit just the same code as the selected arm alone.
        body = '''inline fn put(out dst: [1]u8, n: u8) {
    dst[0] := n
}
inline fn choose(out dst: [1]u8, n: u8, comptime side: u64) {
    BRANCH
}
extern "C" fn apply(out dst: [1]u8, n: u64 in 0..256) ensures dst == [n] stack(96) {
    choose(dst, n, 0)
}
'''
        arm = 'put(dst, n)'
        call = body.replace('inline fn put(out dst: [1]u8, n: u8) {',
                            'fn put(out dst: [1]u8, n: u8) ensures dst == [n] stack(0) {')
        for arch in ('x86_64', 'arm64'):
            for code in (body, call):
                self.write(code.replace('BRANCH', arm))
                self.assertEqual(self.pack(arch)['verdict'], 'shown')
                direct = self.obj.read_bytes()
                for branch in ['if side == 0 { put(dst, n) }',
                               'if side == 0 { put(dst, n) } else { put(dst, 1) }',
                               'if side == 1 { put(dst, 1) } else { put(dst, n) }']:
                    with self.subTest(arch=arch, branch=branch, inline=code == body):
                        self.write(code.replace('BRANCH', branch))
                        self.assertEqual(self.pack(arch)['verdict'], 'shown')
                        self.assertEqual(self.obj.read_bytes(), direct)

    def reject_byte_order(self, arch, result, wrong):
        order = ode_canon.canonicalize_ode(wrong, fn_name='apply', target=arch)
        trial = self.obj.with_name('wrong.o')
        trial.write_bytes(rebound(self.obj.read_bytes(), result['symbol'], order))
        bad = ode_audit.audit_binary(str(trial), contract=order['contract_id'], verifier='both')
        self.assertEqual({k: v['returncode'] for k, v in bad['verifiers'].items()},
                         {'lean': 1, 'rust': 1}, bad)

    def test_scalar_bytes_across_a_call(self):
        body = '''fn put(out dst: [1]u8, n: u8) ensures dst == [n] stack(0) {
    dst[0] := n
}
extern "C" fn apply(out dst: [1]u8, n: u64 in 0..256) ensures dst == [n] stack(96) {
    put(dst, n)
}
'''
        for arch in ('x86_64', 'arm64'):
            for prefix in ('', 'return '):
                with self.subTest(arch=arch, prefix=prefix):
                    self.write(body.replace('put(dst, n)', prefix + 'put(dst, n)'))
                    result = self.pack(arch)
                    self.assertEqual(result['verdict'], 'shown')
                    self.reject_byte_order(arch, result, body.replace('[n] stack(96)', '[7] stack(96)'))
                    self.write(body.replace('put(dst, n)', prefix + 'put(dst, 7)'))
                    with self.assertRaises(ode_audit.PackProofError):
                        self.pack(arch)

    def test_overlapping_output_intervals_replace_only_the_written_bytes(self):
        body = '''fn three(out d: [3]u8, a: u8, b: u8) ensures d == [a, b, 3] stack(0) {
    d[0] := a
    d[1] := b
    d[2] := 3
}
extern "C" fn apply(out dst: [6]u8, n: u64 in 0..256) ensures dst == [8, n, 2, 5, n, 3] stack(128) {
    dst[0] := 8
    three(dst + 1, n, 2)
    three(dst + 3, 5, n)
}
'''
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch):
                self.write(body)
                result = self.pack(arch)
                self.assertEqual(result['verdict'], 'shown')
                self.reject_byte_order(arch, result, body.replace('2, 5, n', '2, 3, n'))
                # The second call replaces 3 at offset three. Neither the
                # old value nor an out-of-bounds call can justify a return.
                for wrong in (body.replace('2, 5, n', '2, 3, n'), body.replace('dst + 3', 'dst + 4')):
                    self.write(wrong)
                    with self.assertRaises(ode_audit.PackProofError):
                        self.pack(arch)

    def test_output_words_survive_only_calls_that_leave_them_alone(self):
        text = '''spec fn copy(src: [4]u32) -> [4]u32 { [src[i] for i in 0..4] }
fn keep(x: u8) -> u8 ensures result == x stack(0) { return x }
extern "C" fn apply(out dst: [4]u32, src: [4]u32, n: u64 in 0..256) -> u8
    ensures dst == copy(src)
    ensures result == n
    needs(x86_64: avx)
    stack(96)
{
    dst.u32x4(0) := src.u32x4(0)
    let x = keep(n)
    return x
}
'''
        for arch in ('x86_64', 'arm64'):
            for call in ('let x = keep(n)\n    return x', 'return keep(n)'):
                with self.subTest(arch=arch, call=call):
                    code = text.replace('let x = keep(n)\n    return x', call)
                    self.write(code)
                    self.assertEqual(self.pack(arch)['verdict'], 'shown')
            overlap = '''spec fn copy(s: [4]u32) -> [4]u32 { [s[i] for i in 0..4] }
fn put(out d: [1]u8) ensures d == [0] stack(0) { d[0] := 0 }
extern "C" fn apply(out dst: [16]u8, src: [4]u32)
    ensures dst == bytes_of(copy(src)) needs(x86_64: avx) stack(96) {
    dst.u32x4(0) := src.u32x4(0)
    put(dst + 1)
}
'''
            self.write(overlap.replace('    put(dst + 1)', ''))
            self.assertEqual(self.pack(arch)['verdict'], 'shown')
            self.write(overlap)
            with self.assertRaises(ode_audit.PackProofError):
                self.pack(arch)

    def test_pack_selects_code_for_the_entry_and_the_calls_it_makes(self):
        body = '''use lib = "math.ode"
extern "C" fn apply(x: u64) -> u64 ensures result == x stack(32) {
    return lib.portable(x)
}
'''
        for arch, other in [('x86_64', 'arm64'), ('arm64', 'x86_64')]:
            part = f'''fn only(x: u64) -> u64 ensures result == x stack(0) {{
    for {other} {{ return x }}
}}
'''
            self.math.write_text(part + 'fn portable(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
            with self.subTest(target=arch, choice='portable'):
                self.write(body)
                expected = ode_canon.canonicalize_file(str(self.entry), 'apply', target=arch)
                result = self.pack(arch)
                self.assertEqual(result['verdict'], 'shown')
                self.assertEqual(result['contract_b32'], expected['contract_id'])
                self.assertEqual(result['code']['functions'], 2)
            with self.subTest(target=arch, choice='other'):
                self.write(body.replace('lib.portable', 'lib.only'))
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'no implementation'):
                    self.pack(arch)
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'no implementation'):
                    ode_canon.canonicalize_file(str(self.math), 'only', target=arch)
                self.assertEqual(self.pack(other)['verdict'], 'shown')

    def test_wide_neighbor_does_not_force_a_vector_isa_on_the_entry(self):
        self.write('''extern "C" fn columns(out dst: [16]u32, src: [16]u32)
    ensures dst == src
    needs(avx512)
    stack(0)
{
    dst.u32x16(0) := src.u32x16(0)
}
extern "C" fn apply(x: u64) -> u64 ensures result == x stack(0) { return x }
''')
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                result = self.pack(target)
                self.assertEqual(result['code']['functions'], 1)
                self.assertFalse(result['obligations']['needs'])
        with self.assertRaisesRegex(ode_unified.UnifiedErr, 'u32x16'):
            ode_audit.pack_verified(str(self.entry), str(self.obj), fn_name='columns',
                                    target='arm64', verifier='both')

    def test_helper_error_precedes_its_missing_argument_registers(self):
        # Nine arguments fit the private convention on both processors.
        # The convention cannot be computed until the helper lowers.
        source = '''fn ninth(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64,x:u64) -> u64
    ensures result == x / 3 { return x / 3 }
extern "C" fn apply(x:u64) -> u64 ensures result == x / 3 stack(64) {
    return ninth(1,2,3,4,5,6,7,8,x)
}'''
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                self.write(source)
                with self.assertRaises(ode_unified.UnifiedErr) as stop:
                    self.pack(target)
                self.assertIn('power of two', str(stop.exception))
                self.assertNotIn('too many arguments', str(stop.exception))
                good = source.replace('/ 3', '/ 2')
                self.write(good)
                self.assertEqual(self.pack(target)['verdict'], 'shown')
                self.write(good.replace('8,x)', 'x)'))
                with self.assertRaisesRegex(ode_unified.UnifiedErr, 'expects 9'):
                    self.pack(target)

    def test_helper_that_keeps_no_register(self):
        # `turn` writes every register of x86-64: twelve to move its arguments along, the rest in `first`. Its contract has
        # to say that it keeps none. Without a `preserves` line it promises rbx, rbp and r12 to r15, as a C function does.
        names = 'abcdefghijkl'
        params = ', '.join(f'{n}: vartime u64' for n in names)
        first = lambda v: f'({v[0]} & {v[1]}) ^ ' + ' ^ '.join(v)
        turned, given = names[-1] + names[:-1], [str(k) for k in range(11)] + ['x']
        self.write(f'''fn first({params}) -> vartime u64
    ensures result == {first(names)}
{{
    let p = a & b
    return p ^ {' ^ '.join(names)}
}}
fn turn({params}) -> vartime u64
    ensures result == {first(turned)} {{ return first({', '.join(turned)}) }}
extern "C" fn apply(x: vartime u64) -> vartime u64
    ensures result == {first(given[-1:] + given[:-1])} stack(128) {{ return turn({', '.join(given)}) }}
''')
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                got = self.pack(target)
                self.assertEqual((got['verdict'], got['code']['functions']), ('shown', 3), got)

    def test_recursive_call_uses_its_own_argument_registers(self):
        # Positions eight and nine are not C argument registers on x86-64;
        # the ninth is not one on AArch64 either.
        text = '''spec fn answer(x: nat, n: nat) -> nat decreases n {
    if n == 0 { x } else { answer(x + 1, n - 1) }
}
fn count(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, x: vartime u64, n: vartime u64) -> vartime u64
    requires x + n <= 255
    ensures result == answer(x, n)
    decreases n
    stack(32 + 32 * n)
{
    if n == 0 { return x }
    return count(a, b, c, d, e, f, g, x + 1, n - 1)
}
extern "C" fn apply(x: vartime u64, n: vartime u64) -> vartime u64
    requires x + n <= 255
    ensures result == answer(x, n)
    stack(8256)
{ return count(1, 2, 3, 4, 5, 6, 7, x, n) }
'''
        for target in ('x86_64', 'arm64'):
            with self.subTest(target=target):
                self.write(text)
                got = self.pack(target)
                self.assertEqual(got['verdict'], 'shown', got)
                self.assertEqual(got['code']['functions'], 2)
                self.write(text.replace('g, x + 1, n - 1', 'g, x, n - 1'))
                with self.assertRaises(ode_audit.PackProofError):
                    self.pack(target)

    def test_inline_parameter_can_call_a_named_function(self):
        self.math.write_text('''fn inc(v: u8) -> u64 ensures result == v + 1 stack(0) { return v + 1 }
''')
        self.write('''use lib = "math.ode"
inline fn invoke(x: u8, op: inline fn(y: u8) -> u64 ensures result == y + 1) -> u64
    ensures result == x + 1 { return op(x) }
extern "C" fn apply(x: u64 in 0..256) -> u64 ensures result == x + 1 stack(16) {
    return invoke(x, lib.inc)
}
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                r = self.pack(target)
                self.assertEqual(r['verdict'], 'shown')
                self.assertEqual(r['code']['functions'], 2)

    def test_callback_clause_ends_before_the_next_parameter(self):
        self.write('''inline fn inc(y: u64) -> u64 ensures result == y +% 1 { return y +% 1 }
inline fn via(op: inline fn(y: u64) -> u64 ensures result == y +% 1, x: u64) -> u64
    ensures result == x +% 1 { return op(x) }
extern "C" fn apply(v: u64) -> u64 ensures result == v +% 1 stack(0) { return via(inc, v) }
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target):
                self.assertEqual(self.pack(target)['verdict'], 'shown')

    def test_only_function_parameters_bind_a_call(self):
        helper = 'fn plus(n: u8) -> u64 ensures result == n + 1 stack(0) { return n + 1 }\n'
        for kind in ('fn', 'inline fn'):
            self.math.write_text(helper + kind + ' next(plus: u8) -> u64 ensures result == plus + 1 '
                                 '{ return plus(plus) }\n')
            self.write('use math = "math.ode"\nextern "C" fn apply(n: u64 in 0..256) -> u64 '
                                  'ensures result == n + 1 stack(16) { return math.next(n) }\n')
            for target in ('arm64', 'x86_64'):
                with self.subTest(target=target, kind=kind):
                    self.assertEqual(self.pack(target)['verdict'], 'shown')

        self.write(helper + '''inline fn next(plus: u8) -> u64
    ensures result == plus + 1 { return plus(plus) }
extern "C" fn apply(n: u64 in 0..256) -> u64 ensures result == n + 1 stack(16) { return next(n) }
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target, kind='local inline'):
                self.assertEqual(self.pack(target)['verdict'], 'shown')

        self.math.write_text(helper + '''inline fn next(x: u64, plus: inline fn(y: u64) -> u64
    ensures result == y +% 2) -> u64 ensures result == x +% 2 { return plus(x) }
''')
        self.write('''use math = "math.ode"
extern "C" fn apply(n: u64) -> u64 ensures result == n +% 2 stack(16) {
    return math.next(n, inline fn(y: u64) -> u64 { y +% 2 })
}
''')
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target, kind='callback'):
                self.assertEqual(self.pack(target)['verdict'], 'shown')


if __name__ == '__main__':
    unittest.main()
