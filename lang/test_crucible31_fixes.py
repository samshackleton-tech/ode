"""Regressions for incremental development, lexical scope and proof feedback."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import delivered
import ode_audit
import ode_canon
import ode_tool
import ode_unified
import prove
from by_hash import by_hash


class Preflight(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.src = Path(folder.name) / 'example.ode'

    def test_initializer_reads_outer_field(self):
        src = '''record Pair { first: u64, second: u64, }
extern "C" fn entry(x: u64) -> u64 ensures result == x stack(0) {
    var s: Pair
    s.first := x
    {
        var s: u64 := s.first
        return s
    }
}
'''
        for arch in ('arm64', 'x86_64'):
            with self.subTest(arch=arch):
                outputs = []
                for source in (src, src.replace('var s: u64', 'var t: u64').replace('return s', 'return t')):
                    self.src.write_text(source)
                    result = ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                        fn_name='entry', verifier='both', target=arch)
                    self.assertEqual(result['verdict'], 'shown')
                    outputs.append(result['binary_b32'])
                self.assertEqual(*outputs)

    def test_inner_type_cannot_justify_its_initializer(self):
        for arch in ('arm64', 'x86_64'):
            for stmt in ('let v: u8 = v', 'var v: u8 := v'):
                src = ('fn entry(x: u64) -> u64 ensures result == x {\n    var v: u64 := x\n'
                       '    {\n        ' + stmt + '\n        return v\n    }\n}\n')
                with self.subTest(stmt=stmt, arch=arch), self.assertRaisesRegex(ode_unified.UnifiedErr, 'silently narrow'):
                    ode_unified.parse_unified(src, 'example.ode', target=arch)

    def test_same_private_selection_for_check_assembly_and_probe(self):
        # 9 scalar slots exceed both C limits. A second, independent draft
        # exceeds even the private convention and must not block the first.
        args = ','.join('p%d: u64' % k for k in range(9))
        other = ','.join('p%d: u64' % k for k in range(30))
        self.src.write_text('fn take(' + args + ') -> u64 ensures result == p8 { return p8 }\n'
                            'fn draft(' + other + ') -> u64 ensures result == p0 { return p0 }\n')
        for arch in ('arm64', 'x86_64'):
            for op, extra in [('check', ['--verifier', 'both']), ('advise', ['--asm']), ('refute', [])]:
                args = [sys.executable, '-B', ode_tool.__file__, op, str(self.src), '--fn', 'take',
                        '--target', arch, '--json', *extra]
                with self.subTest(op=op, arch=arch):
                    r = subprocess.run(args, capture_output=True, text=True)
                    self.assertEqual(r.returncode, 0, r.stderr + r.stdout[:500])
                    row = json.loads(r.stdout)
                    if op == 'advise':
                        self.assertIn('take', row['asm_text'])
                    elif op == 'refute':
                        self.assertEqual(list(row['results']), ['take'])
                    else:
                        self.assertEqual(row['functions'], ['take'])
                        self.assertEqual(row['verdict'], 'shown')

    def test_check_reports_all_verifier_results_and_scope(self):
        self.src.write_text('extern "C" fn entry(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
        original, discover = subprocess.run, prove.prove
        for arch in ('arm64', 'x86_64'):
            for lean_ok in (True, False):
                ready = False
                def produce(*args, **kw):
                    nonlocal ready
                    numbers = discover(*args, **kw)
                    ready = True
                    return numbers
                def run(argv, **kw):
                    if ready and argv[0] in (prove.EXE, 'twin'):
                        ok = argv[0] == prove.EXE and lean_ok
                        return subprocess.CompletedProcess(argv, 0 if ok else 1,
                            'shown' if ok else 'twin detail' if argv[0] == 'twin' else 'lean detail', '')
                    return original(argv, **kw)
                with self.subTest(arch=arch, lean=lean_ok), patch.object(ode_audit, '_find_verify2', return_value=['twin']), \
                     patch.object(prove, 'prove', side_effect=produce), patch.object(subprocess, 'run', side_effect=run), \
                     patch.object(prove, 'locate', return_value=(None,None,'')):
                    result = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertNotEqual(result['verdict'], 'shown')
                    self.assertEqual(result['stop_cause'], 'verifier_disagreement' if lean_ok else 'evidence_rejected')
                    self.assertEqual(result['verifiers']['odeverify']['ok'], lean_ok)
                    self.assertFalse(result['verifiers']['verify2']['ok'])
                    for key in ('compile_s', 'prove_s', 'verify_s'):
                        self.assertGreaterEqual(result[key], 0)
                    self.assertNotIn('helper proof', result['diagnostic'])
                    if not lean_ok:
                        self.assertIn('lean detail', result['diagnostic'])

    def test_resolve_list_calls_from_the_tail_and_keep_byte_order(self):
        # Resolving later(x) opens first(x). The left byte uses that fact.
        # Resolving first(x) immediately would request eq before the second open.
        src = '''spec fn first(x: nat) -> u8 { if x == 0 { 3 } else { 5 } }
spec fn later(x: nat) -> u8 { if first(x) == 3 { 4 } else { 8 } }
spec fn bytes(a: u8, b: u8) -> [2]u8 { [a,b] }
extern "C" fn edge(out dst: [2]u8, x: vartime u64)
    ensures dst == [first(x), later(x)]
    stack(0)
{
    if x == 0 { dst[0] := 3 dst[1] := 4 return }
    dst[0] := 5
    dst[1] := 8
}
'''
        obj = self.src.with_suffix('.o')
        for arch in ('arm64', 'x86_64'):
            for form in ('[first(x), later(x)]', 'bytes(first(x),later(x))'):
                with self.subTest(arch=arch, form=form):
                    self.src.write_text(src.replace('[first(x), later(x)]', form))
                    report = ode_audit.pack_verified(str(self.src), str(obj), target=arch, fn_name='edge', verifier='both')
                    self.assertEqual(report['verdict'], 'shown')
                    # Replace the second open with a different step in the
                    # embedded evidence only. Both readers must stop.
                    cert = delivered.proof_of(obj)
                    order = b't open\nt open\n'
                    self.assertIn(order, cert)
                    bad = cert.replace(order, b't open\nt dead\n', 1)
                    obj.write_bytes(obj.read_bytes().replace(cert, bad, 1))
                    rejected = ode_audit.audit_binary(str(obj), verifier='both',
                        contract=report['contract_b32'])
                    for reader in ('odeverify', 'verify2'):
                        self.assertFalse(rejected['verifiers'][reader]['ok'])
            self.src.write_text(src.replace('dst[1] := 8', 'dst[1] := 4'))
            wrong = ode_tool.run_check(str(self.src), ['edge'], target=arch, verifier='both')
            self.assertEqual(wrong['stop_cause'], 'counterexample')

    def test_imported_lines_come_from_the_module_snapshot(self):
        helper = self.src.parent / 'values.ode'
        dep = '''fn pick(a: []vartime u8, k: vartime u64) -> vartime u64
    requires k < a.len ensures result == a[k] stack(0)
{
    let value = a[k]
    return value
}
'''
        caller = '''use lib = "values.ode"
extern "C" fn entry(a: []vartime u8) -> vartime u64
    requires a.len <= 32 ensures result == 0 stack(64)
{ // unrelated caller line
    return lib.pick(a,a.len)
}
'''
        for arch in ('arm64', 'x86_64'):
            helper.write_text(dep)
            caller = by_hash(helper.parent, caller)
            self.src.write_text(caller)
            parsed = ode_unified.parse_unified(caller, str(self.src), target=arch)
            helper.write_text('// later edit\n')
            _, infos = ode_tool.compile_source(str(self.src), ['entry'], target=arch, parsed=parsed)
            rows = [r for r in infos[0]['line_map'] if r['line'] == 4]
            self.assertTrue(rows)
            for row in rows:
                self.assertEqual(Path(row['file']).resolve(), helper.resolve())
                self.assertEqual(row['hl_src'].strip(), 'let value = a[k]')
            helper.write_text(dep)
            with self.assertRaises(ode_audit.PackProofError) as stop:
                ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                    fn_name='entry', target=arch, verifier='both')
            self.assertIn('values.ode, line 4 (`let value = a[k]`)', stop.exception.reason)
            self.assertNotIn('unrelated caller line', stop.exception.reason)
            helper.write_text('inline fn put(out o: [1]u8, x: u8) {\n    o[0] := x\n}\n')
            self.src.write_text(by_hash(helper.parent, '''use lib = "values.ode"
// Not a store.
extern "C" fn entry(out o: [1]u8, x: u8) ensures o == [x] stack(0) {
    lib.put(o,x)
}
'''))
            _, infos = ode_tool.compile_source(str(self.src), ['entry'], target=arch)
            self.assertEqual(infos[0]['line_map'][0]['hl_src'].strip(), 'lib.put(o,x)')

    def test_local_failure_is_not_a_missing_caller_section(self):
        self.src.write_text('fn inner(x:u64) -> u64 ensures result == x { return x+1 }\n'
                            'fn entry(x:u64) -> u64 ensures result == x { return inner(x) }\n')
        for arch in ('arm64', 'x86_64'):
            with self.subTest(arch=arch):
                r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                self.assertEqual(r['fn'], 'inner')
                self.assertNotIn('no proof section', r['diagnostic'])
                self.assertEqual(r['stop_cause'], 'counterexample')

    def test_nested_bindings_against_independent_contracts(self):
        scalar = '''spec fn get(x: nat) -> nat {
    let t = x + 1
    if x == 0 { let x = 8
        t + x } else { t }
}
extern "C" fn entry(x: vartime u64 in 0..64) -> vartime u64 ensures result == get(x) stack(0) {
    if x == 0 { return 9 }
    return x+1
}
'''
        chosen_shadow = '''spec fn value(a: nat) -> nat { let u = a + 1; if a == 0 { let v = 8; u + v } else { u } }
contract (a: vartime u64 in 0..64) -> vartime u64 { ensures result == value(a) stack(0) }
'''
        # The only let here is inside a conditional operand, not the outer block.
        branch = scalar.replace('let t = x + 1\n    if x == 0 { let x = 8\n        t + x } else { t }',
            '(if x == 0 { let t = x + 1\n        t + 8 } else { x + 1 })')
        chosen_branch = '''spec fn value(a: nat) -> nat { if a == 0 { let u = a + 1; u + 8 } else { a + 1 } }
contract (a: vartime u64 in 0..64) -> vartime u64 { ensures result == value(a) stack(0) }
'''
        array = '''spec fn cell(x: nat, k: nat) -> u8 {
    let t = x
    (t + k) % 256
}
spec fn get(x: nat) -> [8]u8 {
    [cell(x, i) for i in 0..8]
}
extern "C" fn entry(out o: [8]u8, i: vartime u64 in 0..64) ensures o == get(i) stack(0) {
    for j in 0..8 invariant o[0..j] == get(i)[0..j] { o[j] := (i+j)&255 }
}
'''
        wanted = '''spec fn elem(a: nat, b: nat) -> u8 { let u = a; (u + b) % 256 }
spec fn values(x: nat) -> [8]u8 { [elem(x, k) for k in 0..8] }
contract (out dst: [8]u8, a: vartime u64 in 0..64) { ensures dst == values(a) stack(0) }
'''
        for case, text, spec, bad in [('shadow', scalar, chosen_shadow, scalar.replace('return 9', 'return 17')),
                                      ('branch', branch, chosen_branch, branch.replace('return 9', 'return 10')),
                                      ('index', array, wanted, array.replace('i+j', 'j+j'))]:
            for arch in ('x86_64', 'arm64'):
                with self.subTest(case=case, arch=arch):
                    self.src.write_text(text)
                    expected = ode_canon.canonicalize(spec)['contract_id']
                    actual = ode_canon.canonicalize_file(str(self.src), 'entry', target=arch)
                    self.assertEqual(actual['contract_id'], expected, actual['canonical'])
                    r = ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                        fn_name='entry', verifier='both', target=arch)
                    self.assertEqual(r['contract_b32'], expected)
                    self.assertEqual(r['verdict'], 'shown')
                    self.src.write_text(bad)
                    r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertEqual(r['stop_cause'], 'counterexample', r)

    def test_another_export_cannot_change_the_first_contract(self):
        entry = '''spec fn values(x: nat) -> [8]u8 { [(x+i)%256 for i in 0..8] }
extern "C" fn entry(out o: [8]u8, x: vartime u64 in 0..64) ensures o == values(x) stack(0) {
    for j in 0..8 invariant o[0..j] == values(x)[0..j] { o[j] := (x+j)&255 }
}
'''
        extra = 'extern "C" fn other(x:u64) -> u64 ensures result == x stack(0) {return x}\n'
        for arch in ('x86_64', 'arm64'):
            expected = ode_canon.canonicalize_ode(entry, fn_name='entry', target=arch)['contract_id']
            for code in (entry + extra, extra + entry):
                with self.subTest(arch=arch, order=code[:10]):
                    self.src.write_text(code)
                    r = ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                        fn_name='entry', verifier='both', target=arch)
                    self.assertEqual(r['contract_b32'], expected)

    def test_private_byte_result_with_computed_argument(self):
        fill = '''spec fn octet(x: nat, i: nat) -> u8 { (x+i)%256 }
fn fill(out o: [8]u8, x: vartime u64 in 0..256)
    ensures o == [octet(x+1,i) for i in 0..8]
{
    for i in 0..8 invariant o[0..i] == [octet(x+1,j) for j in 0..i] {
        o[i] := (x+1+i)&255
    }
}
extern "C" fn entry(x: vartime u64 in 0..256, i: vartime u64 in 0..8) -> vartime u64
    ensures result == octet(x+1,i) stack(128)
{
    var tmp: [8]vartime u8
    fill(tmp,x)
    return tmp[i]
}
'''
        joined = fill.replace('    return tmp[i]', '''    var t: u64 := i
    if x < 2 { t := i }
    join invariant t == i
    return tmp[t]''')
        expected = ode_canon.canonicalize_ode(fill, fn_name='entry')['contract_id']
        for arch in ('arm64', 'x86_64'):
            for variant, text in [('read', fill), ('join', joined),
                                  ('constant', fill.replace('octet(x+1,i) stack', 'octet(x+1,3) stack').replace('tmp[i]', 'tmp[3]'))]:
                with self.subTest(arch=arch, variant=variant):
                    self.src.write_text(text)
                    report = ode_audit.pack_verified(str(self.src), str(self.src.with_suffix('.o')),
                        fn_name='entry', verifier='both', target=arch)
                    self.assertEqual(report['verdict'], 'shown')
                    if variant != 'constant':
                        self.assertEqual(report['contract_b32'], expected)
            for change in ('', 'fill(tmp,x)\n    tmp[0] := 0', 'if x < 2 { fill(tmp,x) }\n    join invariant i < 8'):
                with self.subTest(arch=arch, change=change):
                    self.src.write_text(fill.replace('fill(tmp,x)', change))
                    r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertNotEqual(r['verdict'], 'shown')

    def test_private_branch_element_and_plain_length_argument(self):
        src = '''spec fn at(a: []u8, n: nat, k: nat) -> nat { if k < n { a[k] } else { 0 } }
fn fill(out o: [8]u8, a: []vartime u8)
    ensures o == [if j < a.len { a[j] } else { 0 } for j in 0..8]
{
    for j in 0..8 invariant o[0..j] == [if k < a.len { a[k] } else { 0 } for k in 0..j] {
        if j < a.len { o[j] := a[j] } else { o[j] := 0 }
    }
}
extern "C" fn entry(a: []vartime u8, i: vartime u64 in 0..8) -> vartime u64
    ensures result == at(a,a.len,i) stack(128)
{
    var tmp: [8]vartime u8
    fill(tmp,a)
    return tmp[i]
}
'''
        plain = src
        for var in ('j', 'k'):
            plain = plain.replace('if '+var+' < a.len { a['+var+'] } else { 0 }', 'at(a,a.len,'+var+')')
        for arch in ('arm64', 'x86_64'):
            for style, text in [('direct', plain), ('conditional', src)]:
                with self.subTest(arch=arch, style=style):
                    parsed = ode_unified.parse_unified(text, str(self.src), target=arch)
                    self.assertEqual(any('__ode2_elem_fill' in d for d in parsed['spec_defs']), style == 'conditional')
                    self.src.write_text(text)
                    r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertEqual(r['verdict'], 'shown', r.get('diagnostic'))

    def test_frame_evidence_tracks_paths_instead_of_guessing_from_a_join(self):
        # Two ways to express the same function. The first join is inside
        # the branch that obtains x. The second has already returned on
        # the other path before obtaining x. Only the latter keeps the range.
        head = '''spec fn octet(x: nat, i: nat) -> u8 { (x+i)%256 }
fn fill(out o: [8]u8, x: vartime u64 in 0..256)
    ensures o == [octet(x,i) for i in 0..8]
{
    for i in 0..8 invariant o[0..i] == [octet(x,j) for j in 0..i] { o[i] := (x+i)&255 }
}
extern "C" fn entry(s: []vartime u8, i: vartime u64 in 0..8) -> vartime u64
    requires s.len <= 1
    ensures result == (if s.len == 0 { 0 } else { octet(s[0],i) }) stack(128)
{
'''
        body = '''    let x = s[0]
    var spare: [8]vartime u8
    var tmp: [8]vartime u8
    fill(out tmp,x)
    var t: u64 := i
    if x < 2 { t := i }
    join invariant t == i
    return tmp[t]
'''
        guarded = head + '    if s.len == 0 { return 0 }\n' + body + '}\n'
        nested = head + '    if s.len > 0 {\n' + body + '    }\n    return 0\n}\n'
        for arch in ('arm64', 'x86_64'):
            self.src.write_text(guarded)
            accepted = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
            self.assertEqual(accepted['verdict'], 'shown')
            for code, why in [(nested, 'join dropped the indexed range: an argument is outside'),
                              (guarded.replace('fill(out tmp,x)', ''), 'no indexed range at this slot')]:
                with self.subTest(arch=arch, why=why):
                    self.src.write_text(code)
                    r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertNotEqual(r['verdict'], 'shown')
                    msg = r['diagnostic']
                    self.assertIn('frame read: 1 byte', msg)
                    self.assertIn('local: `tmp[t]` in 8 bytes at [sp+', msg)
                    self.assertIn(why, msg)
                    self.assertNotIn('spare', msg)
                    self.assertNotIn('unroll', msg)
            # What a store leaves of the array stays known: so it is known, too, that this one makes the result wrong.
            self.src.write_text(guarded.replace('fill(out tmp,x)', 'fill(out tmp,x)\n    tmp[0] := 0'))
            r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
            self.assertEqual(r['verdict'], 'refused with a proof')

    def test_proof_path_does_not_inherit_a_sibling_write(self):
        src = '''fn fill(out o: [8]u8) ensures o == [0 for i in 0..8] {
    for i in 0..8 invariant o[0..i] == [0 for k in 0..i] { o[i] := 0 }
}
extern "C" fn entry(i: vartime u64 in 0..8) -> vartime u64 ensures result == 0 stack(64) {
    var tmp: [8]vartime u8
    fill(tmp)
    return tmp[i]
}
'''
        for arch in ('arm64', 'x86_64'):
            for cond in ('', 'i < 3', 'i >= 3'):
                with self.subTest(arch=arch, cond=cond):
                    code = src.replace('fill(tmp)', 'if '+cond+' { fill(tmp) return 0 }') if cond else src
                    self.src.write_text(code)
                    r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertEqual(r['verdict'], 'no proof found' if cond else 'shown')
                    if cond:
                        self.assertIn('local: `tmp[i]`', r['diagnostic'])
                        self.assertNotIn('call wrote cells', r['diagnostic'])

    def test_matching_a_span_does_not_establish_a_different_width(self):
        src = '''spec fn elem(x: nat, i: nat) -> nat { x }
fn fill(out o: [8]u8, x: vartime u64) ensures o == le_bytes(8,[elem(x,k) for k in 0..1]) {
    o.u64(0) := x
}
extern "C" fn entry(x: vartime u64) -> vartime u64 ensures result == (x%256) stack(64) {
    var tmp: [8]vartime u8
    fill(out tmp,x)
    return tmp[0]
}
'''
        for arch in ('arm64', 'x86_64'):
            self.src.write_text(src)
            r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
            self.assertEqual(r['verdict'], 'shown')
            self.src.write_text(src.replace('tmp[0]', 'tmp[1]'))
            self.assertEqual(ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')['verdict'], 'refused with a proof')
            # The full-width read takes the value that the call has written; the proof opens its definition where the read holds it.
            direct = src.replace('tmp[0]', 'tmp.u64(0) & 255')
            named = 'spec fn part(x:nat) -> nat { x%256 }\n' + direct.replace('(x%256)', 'part(x)')
            self.src.write_text(direct)
            direct_id = ode_canon.canonicalize_file(str(self.src), 'entry', target=arch)['contract_id']
            self.assertEqual(direct_id, 'gvgm2axf2lu3nd22bqpx427bbew2ckrcizicqck5sgrqcj7ffgua')
            r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
            self.assertEqual(r['verdict'], 'shown')
            self.src.write_text(direct.replace('& 255', '& 127'))             # x = 128: 0, where the contract says 128
            self.assertEqual(ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')['verdict'], 'refused with a proof')
            self.src.write_text(direct)
            _, direct_code = ode_tool.compile_source(str(self.src), ['entry'], target=arch)
            self.src.write_text(named)
            _, named_code = ode_tool.compile_source(str(self.src), ['entry'], target=arch)
            self.assertEqual([c['elf'] for c in direct_code], [c['elf'] for c in named_code])
            obj = self.src.with_suffix('.o')
            report = ode_audit.pack_verified(str(self.src), str(obj), target=arch, fn_name='entry', verifier='both')
            self.assertEqual(report['verdict'], 'shown')
            self.assertEqual(report['contract_b32'], 'ogyu2ldt5nntwtld7y6sol4qapahopbxnv6vvrbuv27nhlsbkuwq')
            wrong_id = ode_audit.audit_binary(str(obj), contract=direct_id, verifier='both')
            self.assertNotEqual(wrong_id['verdict'], 'shown')
            self.src.write_text(direct.replace('& 255', '& 127'))
            wrong = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
            self.assertEqual(wrong['stop_cause'], 'counterexample')

    def test_output_bound_reports_the_exact_request_and_record(self):
        plain = '''spec fn val(x: nat) -> nat { x }
record Val { hi: u64, }
fn give(out o: Val, x: u64 in 0..5) ensures o.hi == val(x), o.hi < 5 { o.hi := x }
extern "C" fn entry(out o: Val, x: u64 in 0..2) ensures o.hi == val(x), o.hi < 2 stack(64) {
    give(o,x)
}
'''
        src = '''spec fn val(x: nat, k: nat) -> nat decreases k { if k == 0 { x } else { val(x, k - 1) } }
record Val { hi: u64, }
fn give(out o: Val, x: u64 in 0..5, k: vartime u64) ensures o.hi == val(x, k), o.hi < 5 {
    var v: u64 := x
    for i in 0..k invariant v == val(x, i), v < 5 { }
    o.hi := v
}
extern "C" fn entry(out o: Val, x: u64 in 0..2, k: vartime u64) ensures o.hi == val(x, k), o.hi < 2 stack(64) {
    give(o, x, k)
}
'''
        for arch in ('arm64', 'x86_64'):
            # Where the definition opens directly, the tighter bound is shown.
            self.src.write_text(plain)
            self.assertEqual(ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')['verdict'], 'shown')
            for limit, verdict in [(2, 'no proof found'), (5, 'shown')]:
                with self.subTest(arch=arch, limit=limit):
                    self.src.write_text(src.replace('hi < 2', f'hi < {limit}'))
                    r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
                    self.assertEqual(r['verdict'], verdict)
                    if limit == 2:
                        self.assertIn('output field bound `o.u64(0) < 2`', r['diagnostic'])
                        self.assertIn('bound in the current output range: `o.u64(0) < 5`', r['diagnostic'])
                        self.assertNotIn('ensures result', r['diagnostic'])
            self.src.write_text(plain.replace('x: u64 in 0..2', 'x: u64 in 0..5'))
            r = ode_tool.run_check(str(self.src), ['entry'], target=arch, verifier='both')
            self.assertEqual(r['stop_cause'], 'counterexample')

    def test_syntax_and_role_at_the_source_boundary(self):
        pre = 'record P { end: u64, }\nfn take(p: P, s: []u8) -> u64 '
        body = ' ensures result == 0 { return 0 }\n'
        for code, why in [
            ('fn a() -> u64 ensures result == 1 { return 1\nfn b() -> u64' + body, 'close the block from line 1'),
            ('fn a(x: vartime u64) -> u64 ensures result == 0 { if x == 0 {return 0} else let v=0 return v }', 'the `else` block'),
            (pre + 'requires p.end < s.len' + body, '`s.len` is not constant'),
            (pre + 'requires p.end >= 6' + body, 'not an upper-bound clause'),
            (pre + 'ensures result == 0 { var q:P q.start := 0 return 0 }', '`q.start`: `P` has no field `start`'),
            (pre + 'ensures result == 0 { var q:[8]u8\n for i in 1..8 invariant q[1..9] == s[1..9] { q[i] := 0 } return 0 }',
             '`q[1..9] == s[1..9]`: `q` has 8 elements'),
        ]:
            for arch in ('arm64', 'x86_64'):
                with self.subTest(arch=arch, why=why), self.assertRaises(ode_unified.UnifiedErr) as caught:
                    ode_unified.parse_unified(code, 'example.ode', target=arch)
                self.assertIn(why, str(caught.exception))

    def test_join_and_loop_at_one_pc_do_not_swap_diagnostics(self):
        # The source join emits no instruction. Its first PC is also the
        # loop's, but its first clause is not the loop's first clause.
        loop = dict(line=6, instruction=12, kind='for', place_facts=[('maintains', 'n == (r+3)/4')])
        join = dict(line=5, instruction=12, place_facts=[('maintains', 'weight(x) >= 1')])
        info = dict(hl_meta={'joins': [join], 'loops': [loop], 'place_at': {12: ('loops', 0)}}, frame=None,
                    line_map=[dict(pc=8, line=6, lowered_index=12, file='input.ode', asm='cmp x1, 0', hl_src='for i in 0..n {')])
        reason = ('refused: a use of a definition can only be said to be equal to a number\n'
                  'obligation join-entry maintains idx=0 pc=8')
        text, _ = ode_tool.format_source_diagnostic({'f': info}, 8, 'f', reason, target='arm64')
        self.assertIn('weight(x) >= 1', text)
        self.assertNotIn('n == (r+3)/4', text)
        text, _ = ode_tool.format_source_diagnostic({'f': info}, 12, 'f', 'need entail\ngs 0 49:1', target='arm64')
        self.assertIn('nearest mapped line', text)
        self.assertNotIn('entry succeeded', text)

    def test_explain_the_actual_argument_convention(self):
        params = ', '.join(f'p{i}: u64' for i in range(9))
        priv = f'fn many({params}) -> u64 ensures result == p0 {{ return p0 }}\n'
        pub = f'extern "C" fn many({params}) -> u64 ensures result == p0 stack(0) {{ return p0 }}\n'
        for target in ('arm64', 'x86_64'):
            with self.subTest(target=target, abi='private'):
                self.src.write_text(priv)
                chosen, infos = ode_tool.compile_source(str(self.src), ['many'], target=target)
                self.assertEqual(chosen, target)
                self.assertEqual(len(infos), 1)
            with self.subTest(target=target, abi='c'):
                self.src.write_text(pub)
                with self.assertRaises(ode_unified.UnifiedErr) as caught:
                    ode_tool.compile_source(str(self.src), ['many'], target=target)
                self.assertIn('declared `extern "C"`', str(caught.exception))

    def test_selected_target_is_order_independent(self):
        for arch in ('arm64', 'x86_64'):
            self.src.write_text('fn f(x:u64) -> u64 ensures result == x { return x }\n'
                                'fn g(x:u64) -> u64 ensures result == x { for ' + arch + ' { return x } }\n')
            for names in (['g', 'f'], ['f', 'g']):
                chosen, infos = ode_tool.compile_source(str(self.src), names)
                self.assertEqual(chosen, arch)
                self.assertEqual([v['name'] for v in infos], names)
            with self.assertRaisesRegex(ode_unified.UnifiedErr, 'no implementation'):
                ode_tool.compile_source(str(self.src), ['g'], target='arm64' if arch == 'x86_64' else 'x86_64')

    def test_counts_do_not_build_query_text(self):
        counts = prove.SearchCounts.Attempts()
        session = prove.SearchAttempt(counts)
        # Neither proof nor reply should be inspected in count-only mode.
        session.answer(None, 1, None, 5)
        self.assertIsNone(session.events)
        self.assertEqual(session.queries, 1)

    def test_boundary_is_context_not_a_guess_about_the_goal(self):
        for arch in ('arm64','x86_64'):
            raw = 'need entail\ngs 0 4:1 5:-1\nobligation instruction prefix pc=7 run=0 boundary=0 46:1'
            msg, _ = ode_tool.format_source_diagnostic({}, 7, 'take', raw, target=arch)
            self.assertIn('context: active output prefix', msg)
            self.assertIn('cannot show:', msg)


if __name__ == '__main__':
    unittest.main()
