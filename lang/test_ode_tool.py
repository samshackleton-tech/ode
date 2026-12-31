#!/usr/bin/env python3
"""End-to-end CLI tests for `lang/ode_tool.py` on pure Ode 2.0 `.ode` and Accord `.acc` files."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOL = os.path.join(HERE, "ode_tool.py")
sys.path.insert(0, HERE)
import delivered
import ode_audit as audit
from elf_fixture import put_proof
from ode_canon import blake3_b32

ALL_ZERO_SRC = """spec fn zeros_from(a: []u8, i: nat) -> bool
    decreases a.len - i
{
    if i >= a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}

extern "C" fn all_zero(a: []vartime u8) -> vartime bool
    ensures result == zeros_from(a, 0)
    stack(0)
{
    for i in 0..a.len
        invariant zeros_from(a, i) == zeros_from(a, 0)
    {
        if a[i] != 0 { return false }
    }
    return true
}
"""

BUGGY_SRC = ALL_ZERO_SRC.replace("return false", "return true")


def id_of(path):
    return blake3_b32(Path(path).read_bytes())


def _accord(*args):
    return _run(*args, tool=os.path.join(os.path.dirname(TOOL), "accord_tool.py"))


def _run(*args, stdin_text=None, tool=TOOL):
    return subprocess.run(
        [sys.executable, tool, *args],
        input=stdin_text,
        capture_output=True,
        text=True,
    )


class TestOdeToolCLI(unittest.TestCase):
    def test_file_capacity_is_not_a_rejection_of_the_program(self):
        import contextlib, errno, io, ode_tool
        from unittest.mock import patch
        errors = io.StringIO()
        failure = OSError(errno.ENOSPC, 'No space left on device', 'tmp.head')
        with patch.object(ode_tool,'main',side_effect=failure), contextlib.redirect_stderr(errors):
            self.assertEqual(ode_tool._cli(), 2)
        self.assertIn('workspace storage exhausted', errors.getvalue())
        self.assertNotIn('Traceback',errors.getvalue())
        with patch.object(ode_tool,'main',side_effect=OSError(errno.EIO,'read failed')):
            with self.assertRaises(OSError):
                ode_tool._cli()

    def test_call_needs_a_declaration_even_when_the_arguments_fit(self):
        import odec, ode_unified
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'caller.ode'
            # y must survive the call. A leaf allocation would lose it.
            body = ('extern "C" fn caller(x: u64, y: u64) -> u64 '
                    'ensures result == x +% y stack(128) {\n'
                    '    let a = read_word(x)\n    return a +% y\n}\n')
            helper = 'extern "C" fn read_word(x: u64) -> u64 ensures result == x stack(0) { return x }\n'
            error = 'unknown function `read_word`'
            for target in ('arm64', 'x86_64'):
                # Include both sides of the six- and eight-register limits.
                for arity in range(10):
                    with self.subTest(target=target, arity=arity):
                        args = ', '.join(['x'] * arity)
                        path.write_text(body.replace('read_word(x)', f'read_word({args})'))
                        with self.assertRaisesRegex(ode_unified.UnifiedErr, error):
                            odec.compile_info(str(path), 'caller', target=target)
                with self.subTest(target=target, action='advise'):
                    path.write_text(body)
                    advice = _run('advise', str(path), '--target', target, '--asm')
                    self.assertNotEqual(advice.returncode, 0)
                    self.assertIn(error, advice.stderr + advice.stdout)
                with self.subTest(target=target, action='pack'):
                    path.write_text(helper + body)
                    complete = audit.pack_verified(str(path), str(path.with_suffix('.o')),
                                                   fn_name='caller', target=target, verifier='both')
                    self.assertEqual(complete['verdict'], 'shown')
                    self.assertEqual(complete['code']['functions'], 2)

    def test_stops_about_a_called_result_say_where_they_come_from(self):
        # Reduced from the tar header task: the end of a field that starts at byte 345.
        spec = ('spec fn terminator(s: []u8, p: nat, end: nat) -> nat\n'
                '    decreases end - p\n'
                '{ if p >= end || s[p] == 0 { p } else { terminator(s,p+1,end) } }\n')
        scan = ('    for j in 345..500\n        invariant terminator(s,345,500) == terminator(s,j,500)\n'
                '    {\n        if s[j] == 0 { return %s }\n    }\n    return %s\n}\n')
        entry = ('extern "C" fn plen(s: []vartime u8) -> vartime u64 in 0..156\n    requires s.len == 512\n'
                 '    ensures result == %s\n    stack(32)\n{\n%s}\n')
        helper = 'fn prelen(s: []vartime u8) -> vartime u64 in 0..%s\n    requires s.len == 512\n    ensures result == %s\n{\n'
        offset = 'terminator(s,345,500)-345'
        named = 'spec fn offset(s: []u8) -> nat { terminator(s,345,500)-345 }\n'
        cases = {
            # A tail call discharges the helper's `requires` semantically and matches its `returns`.
            'tail_inside': (spec + helper % ('156', offset) + scan % ('j-345', '155')
                            + entry % (offset, '    return prelen(s)\n'), None),
            # A non-tail call with arithmetic around the call in `ensures`: the caller must open it.
            'inside': (spec + helper % ('156', offset) + scan % ('j-345', '155')
                       + entry % (offset, '    let e = prelen(s)\n    let z = e ^ 1\n    return z ^ 1\n'),
                       "evaluating `prelen`'s `ensures` for this call"),
            # The callee returns the position and the caller subtracts: the result has no floor.
            'floor': (spec + helper % ('501', 'terminator(s,345,500)') + scan % ('j', '500')
                      + entry % (offset, '    let e = prelen(s)\n    return e - 345\n'),
                      'held from a call as `terminator(s, 345, 500)`'),
            # The same offset behind a name is taken by name.
            'named': (spec + named + helper % ('156', 'offset(s)') + scan % ('j-345', '155')
                      + entry % ('offset(s)', '    return prelen(s)\n'), None),
        }
        with tempfile.TemporaryDirectory() as td:
            for arch in ('x86_64', 'arm64'):
                for name, (text, expected) in cases.items():
                    with self.subTest(arch=arch, case=name):
                        src = Path(td) / f'{name}.ode'
                        src.write_text(text)
                        pack = _run('pack', str(src), '--target', arch, '--fn', 'plen', '--verifier', 'both',
                                    '--out', str(src.with_suffix('.o')))
                        report = pack.stdout + pack.stderr
                        if expected is None:
                            self.assertEqual(pack.returncode, 0, report)
                        else:
                            self.assertNotEqual(pack.returncode, 0)
                            self.assertIn(expected, report)

    def test_no_detached_proof_option(self):
        for tool, *cmd in ((_accord, 'verify', 'example.o', '--contract', 'a' * 52), (_accord, 'inspect', 'example.o'),
                           (_run, 'advise', 'example.ode'), (_run, 'pack', 'example.ode', '--out', 'example.o')):
            r = tool(*cmd, '--proof', 'other.proof')
            self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
            self.assertIn('arguments: --proof', r.stderr)

    def test_arch_selection_still_checks_the_profile(self):
        r = _run('advise', 'example.ode', '--arch', 'not-a-processor')
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn('--arch', r.stderr)
        self.assertIn('not-a-processor', r.stderr)
        self.assertIn('choose from', r.stderr)

    def test_source_commands_keep_the_requested_processor_models(self):
        src = str(Path(ROOT) / 'paper/examples/all_zero_hl.ode')
        with tempfile.TemporaryDirectory() as td:
            leaf = Path(td) / 'leaf.ode'
            leaf.write_text('extern "C" fn echo(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
            for target, models in [('arm64', ['apple_m', 'ampere1']),
                                   ('x86_64', ['zen5', 'zen4', 'zen3', 'icelake'])]:
                flags = ['--target', target, '--all-archs', '--trace']
                for cmd in [('advise', src), ('check', src, '--verifier', 'both'),
                            ('compare', src, str(leaf)), ('compare', src, str(leaf), '--verify')]:
                    with self.subTest(target=target, command=cmd, form='json'):
                        result = _run(*cmd, *flags, '--json')
                        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                        rep = json.loads(result.stdout)
                        loop = (rep['a'] if cmd[0] == 'compare' else rep)['static']['loops'][0]
                        self.assertEqual([p['arch'] for p in loop['all_archs'] or []], models)
                        if cmd[0] == 'compare':
                            whole = rep['b']['static']['whole_all_archs']
                            self.assertEqual([p['arch'] for p in whole or []], models)
                    with self.subTest(target=target, command=cmd, form='text'):
                        result = _run(*cmd, *flags)
                        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                        for model in models:
                            self.assertIn(model, result.stdout)
                        if cmd[0] == 'compare':
                            self.assertIn('A loop 0', result.stdout)
                            self.assertIn('B call', result.stdout)
                            self.assertIn('path incl. callees', result.stdout)
                with self.subTest(target=target, form='default'):
                    result = _run('compare', src, str(leaf), '--target', target, '--json')
                    self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                    rep = json.loads(result.stdout)
                    self.assertIsNone(rep['a']['static']['loops'][0]['all_archs'])
                    self.assertIsNone(rep['a']['memory'])
                    self.assertIsNone(rep['b']['static']['whole_all_archs'])

    def test_compare_reports_limits_separately_from_proof(self):
        src = str(Path(ROOT) / 'paper/examples/all_zero_hl.ode')
        with tempfile.TemporaryDirectory() as td:
            leaf = Path(td) / 'leaf.ode'
            leaf.write_text('extern "C" fn echo(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
            for target in ('arm64', 'x86_64'):
                for extra in ([], ['--verify']):
                    with self.subTest(target=target, verify=bool(extra)):
                        flags = ['--target', target, '--max-bytes', '16', *extra]
                        result = _run('compare', str(leaf), src, *flags, '--json')
                        self.assertEqual(result.returncode, 2, result.stderr)
                        rep = json.loads(result.stdout)
                        self.assertEqual(rep['a']['budget_errors'], [])
                        self.assertIn('max_bytes=16', rep['b']['budget_errors'][0])
                        if extra:
                            self.assertEqual([rep[k]['verdict'] for k in ('a', 'b')], ['shown', 'shown'])
                        result = _run('compare', src, str(leaf), *flags)
                        self.assertEqual(result.returncode, 2, result.stderr)
                        self.assertIn('A: budget exceeded', result.stdout)
                        self.assertNotIn('B: budget exceeded', result.stdout)
                        self.assertEqual(_run('compare', str(leaf), str(leaf), *flags).returncode, 0)
                with self.subTest(target=target, proof='failed'):
                    wrong = Path(td) / 'wrong.ode'
                    wrong.write_text(BUGGY_SRC)
                    result = _run('compare', src, str(wrong), '--target', target, '--verify', '--max-bytes', '1', '--json')
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertNotEqual(json.loads(result.stdout)['b']['verdict'], 'shown')

    def _audit_trace_permission(self, path, site):
        # Vary only the permission in the embedded helper contract.
        cid = audit.ode_canon.canonicalize_ode(path.read_text(), fn_name='pass')['contract_id']
        obj = path.with_suffix('.o')
        evidence = delivered.proof_of(obj)
        self.assertEqual(evidence.count(b'\nhidden item\n'), 1)
        for rc, data in enumerate((evidence, evidence.replace(b'\nhidden item\n', b'\n'))):
            put_proof(obj, data)
            r = _accord('verify', str(obj), '--json',
                     '--contract', cid, '--verifier', 'both')
            self.assertEqual(r.returncode, rc, r.stderr)
            reply = json.loads(r.stdout)
            self.assertEqual(reply['code']['functions'], 2)
            engines = reply['verifiers']
            self.assertEqual(set(engines), {'lean', 'rust'})
            for v in engines.values():
                self.assertEqual(v['returncode'], rc, v)
                if rc:
                    self.assertIn('accord_' + cid, v['output'])
                    self.assertIn('may depend on values kept out of the trace', v['output'])
            if rc:
                self.assertIn(f'at a {site},', engines['lean']['output'])

    def test_shift_hint_gives_a_valid_numeric_equation(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'shift.ode'
            for target in ('x86_64', 'arm64'):
                for op, expr in [('<<', 'x * 2'), ('>>', 'x / 2')]:
                    with self.subTest(target=target, op=op):
                        source = (f'extern "C" fn shift(x: u64, k: u64) -> u64 requires k == 1, x <= 127\n'
                                  f'    ensures result == x {op} k stack(0) {{ return x {op} 1 }}\n')
                        path.write_text(source)
                        out = path.with_suffix('.o')
                        r = _run('pack', str(path), '--target', target, '--fn', 'shift',
                                 '--verifier', 'both', '--out', str(out))
                        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                        self.assertIn(f'`{expr}`', r.stdout + r.stderr)
                        path.write_text(source.replace(f'x {op} k', expr))
                        got = audit.pack_verified(str(path), str(out), target=target, verifier='both')
                        self.assertEqual(got['verdict'], 'shown')

    def test_secondary_probe_limit_is_not_a_refusal(self):
        from unittest.mock import patch
        # Only keep violates echo's precondition; the caller gets a shorter probe.
        source = '''fn echo(x: u64) -> u64 requires x <= 10 ensures result == x stack(0) { return x }
fn keep(x: u64) -> u64 ensures result == x stack(32) {
    return echo(x)
}
extern "C" fn entry(x: u64) -> u64 ensures result == x stack(128) {
    let y = keep(x)
    return y
}
'''
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                file = Path(td) / 'keep.ode'
                def run(text):
                    file.write_text(text)
                    return audit.pack_verified(str(file), str(file.with_suffix('.o')), fn_name='entry', target=arch, verifier='both')
                with patch.dict(os.environ, ODE_PROOF_CACHE='0', ODE_PROVE_EXTRA_MAX_ASKS='1'):
                    with self.assertRaises(audit.PackProofError) as stopped:
                        run(source)
                    self.assertEqual(stopped.exception.fn_sym, 'keep')
                    self.assertEqual(stopped.exception.also_failures, [])
                    self.assertEqual(run(source.replace('requires x <= 10 ', ''))['verdict'], 'shown')
                # An actual refusal in the caller must still be reported.
                both = source.replace('return y', 'return echo(y)')
                with self.assertRaises(audit.PackProofError) as stopped:
                    run(both)
                self.assertEqual([r['fn_sym'] for r in stopped.exception.also_failures], ['entry'])

    def test_call_trace_hint(self):
        # Only the second argument conflicts, even though both allow
        # a trace dependence in the helper. Its body uses no branch.
        src = '''fn copy(first: vartime u64, item: vartime u64) -> u64
    ensures result == item
    stack(0)
{
    return item
}

extern "C" fn pass(other: vartime u64, value: u64) -> u64
    ensures result == value
    stack(16)
{
    BODY
}
'''
        for arch in ('x86_64', 'arm64'):
            for site, body in [('call', 'let answer: u64 = copy(other, value)\n    return answer'),
                               ('tail call', 'return copy(other, value)')]:
                program = src.replace('BODY', body)
                for change, text in [('conflict', program),
                                     ('helper', program.replace('item: vartime u64', 'item: u64')),
                                     ('caller', program.replace('value: u64', 'value: vartime u64'))]:
                    with self.subTest(arch=arch, site=site, change=change), tempfile.TemporaryDirectory() as td:
                        path = Path(td) / 'pass.ode'
                        with path.open('w') as f:
                            f.write(text)
                        r = _run('pack', str(path), '--target', arch, '--fn', 'pass', '--verifier', 'both',
                                 '--out', str(path.with_suffix('.o')))
                        msg = r.stdout + r.stderr
                        if change != 'conflict':
                            self.assertEqual(r.returncode, 0, msg)
                            if change == 'helper':
                                self._audit_trace_permission(path, site)
                            continue
                        self.assertEqual(r.returncode, 2, msg)
                        self.assertIn('cannot pass value kept out of the trace to `vartime` parameter `item` of `copy`', msg)
                        self.assertNotIn('`first`', msg)

    def test_loop_assumption_is_not_the_measure(self):
        src = """extern "C" fn head_case(n: vartime u64) -> vartime u64
    requires n <= 8
    ensures result == (if n == 0 { 0 } else { 1 })
    stack(0)
{
    var i: vartime u64 := 0
    var j: vartime u64 := 0
    while i < n
        invariant i <= n, j == (if i == 0 { 0 } else { 1 })
        decreases n - i
    {
        j := 1
        i := i + 1
    }
    return j
}
"""
        joined = """extern "C" fn head_case(n: vartime u64) -> vartime u64
    ensures result == (if n == 0 { 0 } else { 1 })
    stack(0)
{
    var j: vartime u64 := 0
    if n != 0 { j := 1 }
    join invariant j <= 1, j == (if n == 0 { 0 } else { 1 })
    return j
}"""
        fact = "j == (if i == 0 { 0 } else { 1 })"
        missing_bound = src.replace("i <= n, " + fact, "j <= 1")
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "head_case.ode"
            for arch in ("x86_64", "arm64"):
                for text in (src, joined, missing_bound):
                    with path.open("w", encoding="utf-8") as f:
                        f.write(text)
                    r = _run("pack", str(path), "--fn", "head_case", "--target", arch,
                             "--verifier", "both", "--out", str(path.with_suffix(".o")))
                    msg = r.stdout + r.stderr
                    self.assertEqual(r.returncode, 1, msg)
                    self.assertNotIn("maintains", msg)
                    if text == src:
                        self.assertIn("while assuming `invariant` `" + fact + "`", msg)
                        self.assertIn("guard has not run", msg)
                        self.assertNotIn("must be >= 0", msg)
                    elif text == joined:
                        self.assertIn("head_case.ode:7, pc", msg)
                        self.assertNotIn("| return j", msg)
                        self.assertIn("`join` at line 7", msg)
                        self.assertIn("while assuming `invariant` `j == (if n == 0 { 0 } else { 1 })`", msg)
                    else:
                        self.assertIn("`decreases n - i` must be >= 0", msg)
                        self.assertNotIn("while assuming", msg)

    def test_proof_view_uses_the_supplied_derivation(self):
        src = '''spec fn bump(x: nat, c: nat) -> nat {
    if c == 0 { x } else { x + 19 }
}
extern "C" fn adjust(x: u64 in 0..2251799813685248, c: u64 in 0..2) -> u64
    ensures result == bump(x, c)
    stack(0)
{
    return x + c * 19
}
'''
        cid = 'mmwcm22uha5wbb3xglervncijufe7lsv3zch52hoxdkez5ncimfa'
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                path = Path(td) / 'adjust.ode'
                obj = path.with_suffix('.o')
                with path.open('w') as f:
                    f.write(src)
                pack = _run('pack', str(path), '--target', arch, '--verifier', 'both',
                            '--out', str(obj))
                self.assertEqual(pack.returncode, 0, pack.stdout + pack.stderr)
                path.unlink()  # Neither presentation nor replay needs source.
                original = delivered.proof_of(obj).decode()
                # Move the physical line numbers without changing the proof items.
                bundle = '\n\n' + original
                put_proof(obj, bundle.encode())
                cmd = ['verify', str(obj), '--steps', '--target', arch, '--json']
                def view(*args, rc=0):
                    full = [*args] if '--contract' in args else ['--contract', cid, *args]
                    run = _accord(*cmd, *full)
                    self.assertEqual(run.returncode, rc, run.stdout + run.stderr)
                    return json.loads(run.stdout)
                report = view('--contract', cid)
                self.assertEqual(report['chosen'], cid)
                for flag in ('--all-archs', '--trace'):
                    bad = _accord(*cmd, '--contract', cid, flag)
                    self.assertEqual(bad.returncode, 2, bad.stdout + bad.stderr)
                bad_adv = _run('advise', str(obj))
                self.assertEqual(bad_adv.returncode, 2, bad_adv.stdout + bad_adv.stderr)
                self.assertIn('source only', bad_adv.stderr)
                index, = report['functions']
                def count_q_steps(text):
                    total = 0
                    for ln in text.splitlines():
                        if ln.startswith('q '):
                            if ' | ' in ln:
                                total += len(ln.split(' | ', 1)[1].split()) // 5
                            else:
                                total += max(0, len(ln.split()) - 2)
                    return total
                self.assertEqual(index['steps'], count_q_steps(original))
                self.assertEqual(index['items'], sum(1 for ln in original.splitlines()
                                                     if ln.split()[:1] in (['t'], ['k'], ['q'], ['clear'])))
                split, = index['split_lines']
                self.assertEqual(bundle.splitlines()[split-1], 't split')
                cut = view('--line', str(split+1), '--asm')
                self.assertEqual(cut['chosen'], cid)
                self.assertEqual(cut['detail']['request'], 'need spec')
                self.assertEqual(cut['detail']['instruction'], '.ret')
                self.assertEqual(len(cut['detail']['cases']), 2)
                self.assertEqual(cut['detail']['first'], split)
                node, = index['cases']
                self.assertEqual(node['line'], split)
                self.assertEqual(node['pc'], cut['detail']['pc'])
                records = bundle.splitlines()
                first = split + 1  # zero-based index just past k
                second = records.index('t open 0', first+1)
                self.assertEqual([(a['first'], a['last']) for a in node['arms']],
                                 [(first+1, second), (second+1, len(records))])
                self.assertFalse(any(a['follows_before_split'] for a in node['arms']))
                first_q = next(i for i, row in enumerate(records, 1) if row.startswith('q '))
                hit = view('--line', str(first_q))['detail']
                self.assertEqual((hit['first'], hit['last']), (first_q, first_q))
                self.assertEqual(hit['derivation'][1]['reason'], 'negated goal')
                self.assertEqual(hit['derivation'][-1]['fact'], '-1 >= 0')
                self.assertEqual(hit['derivation'][0]['reason'], 'also an entry fact')
                self.assertFalse(hit['case_path'])
                # Repeat the question inside the first case, padding only
                # the first child with a blank line. Neither tag count nor
                # midpoint tells us where it ends. Keep row defs once so
                # row IDs in the sibling arm stay unchanged.
                left_all = records[first:second]
                left_d = [ln for ln in left_all if ln.startswith('d ')]
                left = [ln for ln in left_all if not ln.startswith('d ')]
                longer = left.copy()
                longer.insert(1, '')
                nested = records[:first-2] + left_d + records[first-2:first] + records[first-2:first] + longer + left + records[second:]
                put_proof(obj, ('\n'.join(nested) + '\n').encode())
                outer_split = split + len(left_d)
                inner_first = outer_split + 3
                later = outer_split + 3 + len(longer) + len(left) + 1
                probe = view('--line', str(later))
                outer, = probe['functions'][0]['cases']
                inner = outer['arms'][0]['split']
                self.assertEqual(inner['arms'][0]['last'], outer_split + 3 + len(longer))
                self.assertTrue(inner['arms'][0]['follows_before_split'])
                self.assertFalse(inner['arms'][1]['follows_before_split'])
                self.assertEqual(outer['arms'][1]['first'], later)
                self.assertEqual([(c['line'], c['side']) for c in probe['detail']['case_path']], [(outer_split, 2)])
                inside = view('--line', str(inner['arms'][0]['first']))['detail']
                self.assertEqual([(c['line'], c['side']) for c in inside['case_path']],
                                 [(outer_split, 1), (outer_split+2, 1)])
                # Leading decimal zeros do not change the row or its local
                # index. Header offsets must still count CRLF as one line.
                zeros = '0' * 4301
                padded = bundle.replace(' | 0 18 ', ' | ' + zeros + ' 18 ', 1)
                padded = padded.replace('d -1 ', 'd -' + zeros + '1 ', 1)
                put_proof(obj, padded.replace('\n', '\r\n').encode())
                self.assertEqual(view('--line', str(first_q))['detail'], hit)
                wrong = view('--contract', 'a' * 52, rc=1)
                self.assertNotIn('functions', wrong)
                self.assertIn(f"the contract in this file is {cid}, and not {'a' * 52}", str(wrong['errors']))
                bad = bundle.replace(' | 0 18 1 1 1', ' | 0 0 1 1 1', 1)
                self.assertNotEqual(bundle, bad)
                put_proof(obj, bad.encode())
                result = view('--line', str(first_q), rc=1)
                self.assertNotIn('detail', result)
                self.assertIn('arithmetic', str(result['errors']))

    def test_optional_split_with_empty_arms(self):
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                src = Path(td) / 'id.ode'
                obj = src.with_suffix('.o')
                with src.open('w') as f:
                    f.write('extern "C" fn identity(x: u64) -> u64 ensures result == x stack(0) { return x }')
                pack = _run('pack', str(src), '--target', arch, '--verifier', 'both',
                            '--out', str(obj), '--json')
                self.assertEqual(pack.returncode, 0, pack.stderr + pack.stdout)
                cid = json.loads(pack.stdout)['contract_b32']
                header = delivered.proof_of(obj)
                put_proof(obj, header + b'd 0 0:-1\nd 0\nt split\nk 0\nt split\nk 1\n')
                run = _accord('verify', str(obj), '--contract', cid, '--line', '7', '--json')
                self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
                report = json.loads(run.stdout)
                outer, = report['functions'][0]['cases']
                left, right = outer['arms']
                self.assertNotIn('value', left)  # not a bit
                self.assertEqual((left['first'], left['last']), (7, 8))
                self.assertIsNone(right['first'])
                self.assertTrue(all(a['first'] is None for a in left['split']['arms']))
                detail = report['detail']
                self.assertEqual(detail['instruction'], '.ret')
                self.assertEqual(detail['request'], 'prefix replay needed no more items')
                self.assertIsNone(detail['prefix_pc'])
                # At depth eight a leaf consumes no items. The next tag
                # starts its parent's sibling arm, not a ninth level.
                for count in (9, 255, 256):
                    put_proof(obj, header + b'd 0\n' + b't split\nk 0\n' * count)
                    run = _accord('verify', str(obj), '--contract', cid, '--line', '20', '--json')
                    if count == 256:
                        self.assertEqual(run.returncode, 1, run.stdout[:120] + run.stderr)
                        self.assertIn('more than is asked', run.stdout)
                        self.assertNotIn('detail', json.loads(run.stdout))
                        continue
                    self.assertEqual(run.returncode, 0, run.stderr)
                    report = json.loads(run.stdout)
                    level = report['functions'][0]['cases']
                    widths = []
                    while level:
                        widths.append(len(level))
                        level = [a['split'] for node in level for a in node['arms'] if 'split' in a]
                    self.assertEqual(widths, [1] * 7 + [2] if count == 9 else [2**i for i in range(8)])
                    path = report['detail']['case_path']
                    self.assertEqual([c['line'] for c in path], list(range(4, 18, 2)))
                    self.assertEqual([c['side'] for c in path], [1] * 6 + [2])

    def test_01_hash_canon_advise_check_pack_audit_spec_test_refute(self):
        with tempfile.TemporaryDirectory(prefix="odetool2_") as td:
            src_p = Path(td) / "all_zero.ode"
            src_p.write_text(ALL_ZERO_SRC, encoding="utf-8")
            bad_p = Path(td) / "bad.ode"
            bad_p.write_text(BUGGY_SRC, encoding="utf-8")

            # 1. hash
            rh = _run("hash", str(src_p))
            self.assertEqual(rh.returncode, 0, rh.stderr)
            self.assertRegex(rh.stdout.split()[0], r"^[a-z2-7]{52}$")

            # 2. id (--json, --out-dir, --glossary-out)
            g_p = Path(td) / "glossary.json"
            rc = _accord("id", str(src_p), "--fn", "all_zero", "--target", "x86_64",
                      "--out-dir", td, "--glossary-out", str(g_p), "--json")
            self.assertEqual(rc.returncode, 0, rc.stderr)
            cdata = json.loads(rc.stdout)
            cid = cdata["contract_id"]
            self.assertRegex(cid, r"^[a-z2-7]{52}$")
            acc_p = Path(cdata["acc_path"])
            self.assertTrue(acc_p.is_file())
            self.assertTrue(acc_p.name.endswith(".acc"))

            # 3. eval on both .ode and canonical .acc + glossary
            rs1 = _accord("eval", str(src_p), "--call", "zeros_from", "--arg", "[0, 0, 0]", "--arg", "0")
            self.assertEqual(rs1.returncode, 0, rs1.stderr)
            self.assertIs(json.loads(rs1.stdout), True)
            rs2 = _accord("eval", str(acc_p), "--glossary", str(g_p),
                       "--call", "zeros_from", "--arg", "[0, 7, 0]", "--arg", "0")
            self.assertEqual(rs2.returncode, 0, rs2.stderr)
            self.assertIs(json.loads(rs2.stdout), False)

            # 4. advise --asm --target x86_64 and arm64
            for arch in ("x86_64", "arm64"):
                ra = _run("advise", str(src_p), "--target", arch, "--asm")
                self.assertEqual(ra.returncode, 0, f"{arch}: {ra.stderr}")
                self.assertIn("all_zero", ra.stdout)

            # 5. check
            rk = _run("check", str(src_p), "--target", "x86_64")
            self.assertEqual(rk.returncode, 0, rk.stdout + rk.stderr)
            self.assertIn("shown:", rk.stdout)

            # 6. pack, then verify (both ISAs, both verifiers)
            vmode = "both"
            cids = {}
            for arch in ("x86_64", "arm64"):
                out_o = Path(td) / f"az_{arch}.o"
                out_p = Path(td) / f"az_{arch}.proof"
                rp = _run("pack", str(src_p), "--fn", "all_zero", "--target", arch,
                          "--out", str(out_o), "--verifier", vmode, "--json")
                self.assertEqual(rp.returncode, 0, f"{arch}: {rp.stdout}\n{rp.stderr}")
                pdata = json.loads(rp.stdout)
                self.assertEqual(pdata["verdict"], "shown")
                self.assertFalse(out_p.exists())
                self.assertEqual(pdata["proof_bytes"], len(delivered.proof_of(out_o)))
                cids[arch] = pdata["contract_b32"]

                rau = _accord("verify", str(out_o),
                           "--contract", cid, "--show-contract", "--glossary", str(g_p),
                           "--verifier", vmode)
                self.assertEqual(rau.returncode, 0, rau.stdout + rau.stderr)
                self.assertIn("shown", rau.stdout)
                self.assertIn("zeros_from", rau.stdout)
            self.assertEqual(cids["x86_64"], cid)
            self.assertEqual(cids["arm64"], cid)

            # 7. refute catches buggy implementation without invoking Lean
            rref = _run("refute", str(bad_p), "--target", "x86_64", "--json")
            self.assertEqual(rref.returncode, 1, rref.stdout + rref.stderr)

            # 8. compare
            rcmp = _run("compare", str(src_p), str(src_p), "--fn", "all_zero", "--target", "x86_64")
            self.assertEqual(rcmp.returncode, 0, rcmp.stderr)

            # 9. serve (persistent JSON-lines worker)
            req_line = json.dumps({"cmd": "advise", "source": str(src_p), "fn": "all_zero", "target": "x86_64"}) + "\n"
            rsrv = _run("serve", stdin_text=req_line)
            self.assertEqual(rsrv.returncode, 0, rsrv.stderr)
            resp = json.loads(rsrv.stdout.strip())
            self.assertTrue(resp["ok"], resp)
            self.assertIsNone(resp['result']['static']['loops'][0]['all_archs'])
            queries = [dict(cmd='advise', source=str(src_p), target='arm64', all_archs=True),
                       dict(cmd='check', source=str(src_p), target='arm64', all_archs=True, verifier='both')]
            worker = _run('serve', stdin_text=''.join(json.dumps(q) + '\n' for q in queries))
            self.assertEqual(worker.returncode, 0, worker.stderr)
            replies = [json.loads(line) for line in worker.stdout.splitlines()]
            self.assertEqual(len(replies), len(queries))
            for reply in replies:
                self.assertTrue(reply['ok'], reply)
                models = reply['result']['static']['loops'][0]['all_archs']
                self.assertEqual([entry['arch'] for entry in models], ['apple_m', 'ampere1'])

    def test_path_condition_attribution_on_proof_failure(self):
        match_src = '''spec fn pick_spec(tag: nat, x: nat) -> nat {
    if tag == 10 { 1 } else if tag == 20 { 2 } else if tag == 30 { if x < 60 { x } else { 0 } } else { 3 }
}
extern "C" fn pick(tag: vartime u64 in 0..100, x: vartime u64 in 0..100) -> vartime u64 in 0..51
    ensures result == pick_spec(tag, x)
    stack(0)
{
    case tag {
        10 => { return 1 }
        20 => { return 2 }
        30 => {
            if x < 60 { return x }
            return 0
        }
        else { return 3 }
    }
}
'''
        loop_src = '''spec fn want(n: nat) -> nat { n }
extern "C" fn scan(a: []vartime u8, n: vartime u64 in 0..100) -> vartime u64 in 0..100
    requires n <= a.len
    ensures result == want(n)
    stack(0)
{
    if n == 0 { return 0 }
    var i: vartime u64 := 0
    while i < n
        invariant i <= n
        decreases n - i
    {
        if a[i] == 42 {
            if i > 5 { return i + 10 }
        }
        i := i + 1
    }
    return i
}
'''
        join_merge_src = '''spec fn want(tag: nat, x: nat) -> nat { if tag == 0 { 1 } else if tag == 1 { x + 20 } else { 2 } }
extern "C" fn merge_bad(tag: vartime u64 in 0..10, x: vartime u64 in 0..50) -> vartime u64 in 0..51
    ensures result == want(tag, x)
    stack(0)
{
    var acc: vartime u64 := 0
    if tag == 0 {
        acc := 1
    } else if tag == 1 {
        acc := x + 20
    } else {
        acc := 2
    }
    join invariant acc <= 50, acc == want(tag, x)
    return acc
}
'''
        straight_src = '''spec fn want(x: nat) -> nat { x }
extern "C" fn flat_bad(x: vartime u64 in 0..100) -> vartime u64 in 0..51
    ensures result == want(x)
    stack(0)
{
    return x
}
'''
        with tempfile.TemporaryDirectory() as td:
            for arch in ('x86_64', 'arm64'):
                reg0 = 'x0(tag)' if arch == 'arm64' else 'rdi(tag)'
                reg1 = 'x1(x)' if arch == 'arm64' else 'rsi(x)'
                with self.subTest(arch=arch, case='match_neq_and_branch'):
                    p = Path(td) / f'match_{arch}.ode'
                    p.write_text(match_src)
                    r = _run('check', str(p), '--target', arch)
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertIn('path to this obligation:', r.stdout)
                    self.assertIn(f'{reg0} >= 11', r.stdout)
                    self.assertIn(f'{reg0} >= 21', r.stdout)
                    self.assertIn(f'{reg0} == 30', r.stdout)
                    self.assertIn(f'{reg1} <= 59', r.stdout)
                    # Also directly exercise `path-neq` (`t neq 0`) end-to-end from `odeprove --locate`.
                    import ode_tool, ode_unified, odec, prove, statement
                    inf = odec.compile_info(str(p), 'pick', target=arch)
                    st_p = Path(td) / f'neq_{arch}.statement'
                    pf_p = Path(td) / f'neq_{arch}.proof'
                    obj_p = Path(td) / f'neq_{arch}.o'
                    obj_p.write_bytes(inf['elf'])
                    spec_txt = ode_unified.extract_spec(
                        ode_unified.parse_unified(p.read_text(), src=str(p), target=arch),
                        target_key=arch, fn_name='pick', include_calling=True, src=str(p),
                    )[0]
                    statement.write_records(st_p, statement.statement(spec_txt, [(str(obj_p), 'pick')]))
                    statement.write_records(pf_p, ['for pick', 't live', 't neq 0', 't open 0', 't eq'])
                    _, _, loc_msg = prove.locate(str(st_p), str(pf_p), only_fn='pick')
                    self.assertIn('path-neq ', loc_msg, loc_msg)
                    clean, pinfo = ode_tool._parse_path_meta(loc_msg)
                    self.assertNotIn('path-neq ', clean)
                    notes = ode_tool._format_path_notes(pinfo, 'arm64' if arch == 'arm64' else 'x86-64', inf, None)
                    self.assertTrue(any('!= 10' in ln for ln in notes), notes)
                with self.subTest(arch=arch, case='loop_head_resets_pre_loop_branch'):
                    p = Path(td) / f'loop_{arch}.ode'
                    p.write_text(loop_src)
                    r = _run('check', str(p), '--target', arch)
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertIn('path to this obligation:', r.stdout)
                    self.assertIn('from loop head at line 9', r.stdout)
                    self.assertIn('`if a[i] == 42 {`', r.stdout)
                    self.assertIn('`if i > 5 { return i + 10 }`', r.stdout)
                    self.assertNotIn('if n == 0', r.stdout)
                with self.subTest(arch=arch, case='join_merge_arm'):
                    p = Path(td) / f'join_{arch}.ode'
                    p.write_text(join_merge_src)
                    r = _run('check', str(p), '--target', arch)
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertIn('path to this obligation:', r.stdout)
                    self.assertIn(f'{reg0} == 1', r.stdout)
                    self.assertIn('join line 14', r.stdout)
                with self.subTest(arch=arch, case='straight_line_no_path_noise'):
                    p = Path(td) / f'flat_{arch}.ode'
                    p.write_text(straight_src)
                    r = _run('check', str(p), '--target', arch)
                    self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
                    self.assertNotIn('path to this obligation:', r.stdout)

    def test_declarative_filter_exec_and_canon_to_exec(self):
        # 1. Exact reproduction of real executable .acc contract + canon on `executable { ... }`.
        decode_lib = Path(ROOT) / 'examples' / 'decode' / 'orders' / 'jx7ucugaeruoonzgg4dkrvn6gtzivrlhobtkszhjj3ix63ylkajq.acc'
        decode_exec = Path(ROOT) / 'examples' / 'decode' / 'carol_arm64_decode.acc'
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            gen_exec = td_p / 'gen_exec.acc'
            r = _accord('id', str(decode_lib), '--to-exec', '--max-stdin', '1769472',
                     '--stack', '1777664', '--out', str(gen_exec))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(gen_exec.read_bytes(), decode_exec.read_bytes())
            r2 = _accord('id', str(decode_exec), '--json')
            self.assertEqual(r2.returncode, 0, r2.stdout + r2.stderr)
            self.assertEqual(json.loads(r2.stdout)['canonical'].encode('utf-8'), decode_exec.read_bytes())

            # 2. Pure helper `fn` canonicalization + full 3-party CLI filter executable on both ISAs.
            src = td_p / 'zero_filter.ode'
            src.write_text('''spec fn all_zero_from(s: []u8, i: nat) -> nat
    decreases s.len - i
{
    if i >= s.len { 1 }
    else if s[i] != 0 { 0 }
    else { all_zero_from(s, i + 1) }
}

spec fn verdict_byte(s: []u8, k: nat) -> u8 {
    if k == 1 { 10 } else if all_zero_from(s, 0) == 1 { 49 } else { 48 }
}

spec fn verdict_out(s: []u8) -> [2]u8 {
    [verdict_byte(s, j) for j in 0..2]
}

fn helper_is_zero(s: []vartime u8) -> vartime u64 in 0..2
    requires s.len <= 70000
    ensures result == all_zero_from(s, 0)
    stack(0)
{
    var i: vartime u64 := 0
    while i < s.len
        invariant i <= s.len
        invariant all_zero_from(s, 0) == all_zero_from(s, i)
        decreases s.len - i
    {
        if s[i] != 0 { return 0 }
        i := i + 1
    }
    return 1
}

extern "C" fn zero_verdict(out dst: [2]vartime u8, s: []vartime u8)
    requires s.len <= 70000
    ensures dst == verdict_out(s)
    stack(64)
{
    let ok = helper_is_zero(s)
    if ok == 1 {
        dst[0] := 49
        dst[1] := 10
    } else {
        dst[0] := 48
        dst[1] := 10
    }
}
''')
            # Derive standalone .acc from private helper `fn`.
            r_h = _accord('id', str(src), '--fn', 'helper_is_zero', '--json')
            self.assertEqual(r_h.returncode, 0, r_h.stdout + r_h.stderr)
            self.assertIn('contract (a0: []vartime u8) -> vartime u64 in 0..2', json.loads(r_h.stdout)['canonical'])

            # Derive library .acc and executable .acc.
            orders = td_p / 'orders'
            r_l = _accord('id', str(src), '--fn', 'zero_verdict', '--out-dir', str(orders))
            self.assertEqual(r_l.returncode, 0, r_l.stdout + r_l.stderr)
            lib_acc = next(orders.glob('*.acc'))
            carol = td_p / 'carol.acc'
            r_e = _accord('id', str(lib_acc), '--to-exec', '--out', str(carol))
            self.assertEqual(r_e.returncode, 0, r_e.stdout + r_e.stderr)

            # Negative controls: --max-stdin exceeding library bound, and undersized stack.
            r_big = _accord('id', str(lib_acc), '--to-exec', '--max-stdin', '70001')
            self.assertNotEqual(r_big.returncode, 0)
            self.assertIn('exceeds library contract limit', r_big.stderr + r_big.stdout)
            bad_carol = td_p / 'bad_stack.acc'
            _accord('id', str(lib_acc), '--to-exec', '--stack', '1024', '--out', str(bad_carol))
            r_st = _run('build-runner', '--requires', id_of(lib_acc), '--store', str(orders), '--store', td,
                        '--contract', id_of(bad_carol), '--target', 'x86-64', '--out', str(td_p / 'bad.o'))
            self.assertNotEqual(r_st.returncode, 0)
            self.assertIn('too small', r_st.stderr + r_st.stdout)

            # Full Bob -> Alice -> Carol 3-party CLI build on BOTH x86-64 and arm64!
            for tgt, arch in (('x86-64', 'x86_64'), ('arm64', 'arm64')):
                runner = td_p / f'runner_{arch}.o'
                alice_o = td_p / f'alice_{arch}.o'
                exe = td_p / f'zero_check_{arch}'
                rb = _run('build-runner', '--requires', id_of(lib_acc), '--store', str(orders), '--store', td,
                          '--contract', id_of(carol), '--target', tgt, '--out', str(runner))
                self.assertEqual(rb.returncode, 0, rb.stdout + rb.stderr)
                ra = _run('pack', str(src), '--fn', 'zero_verdict', '--target', arch,
                          '--verifier', 'both', '--out', str(alice_o))
                self.assertEqual(ra.returncode, 0, ra.stdout + ra.stderr)
                rc = _accord('link', str(runner), str(alice_o), '--out', str(exe))
                self.assertEqual(rc.returncode, 0, rc.stdout + rc.stderr)
                self.assertIn('VERDICT:           shown', rc.stdout)

            # Live native Linux x86-64 execution on 0 B, 100 B, mismatch, exact 70000 B, and 70001 B fail-stop.
            import platform
            if platform.system() == 'Linux' and platform.machine() in ('x86_64', 'AMD64'):
                exe_x86 = td_p / 'zero_check_x86_64'
                exe_x86.chmod(0o755)
                for data, want_rc, want_out in [
                    (b'', 0, b'1\n'),
                    (b'\x00' * 100, 0, b'1\n'),
                    (b'\x00' * 50 + b'x' + b'\x00' * 49, 0, b'0\n'),
                    (b'\x00' * 70000, 0, b'1\n'),
                    (b'\x00' * 70001, 1, b''),
                ]:
                    p = subprocess.run([str(exe_x86)], input=data, capture_output=True)
                    self.assertEqual((p.returncode, p.stdout), (want_rc, want_out), len(data))

    def test_synthesized_spec_strips_trace_and_exec_read_parity(self):
        """Synthesized `spec fn`s strip `vartime` from parameter types, and neither verifier takes it there."""
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            src = td_p / 'tag1.ode'
            src.write_text('''
spec fn first_is_a(s: []u8) -> u8 {
    if s.len >= 1 && s[0] == 97 { 1 } else { 0 }
}

extern "C" fn tag_first(out dst: [1]vartime u8, s: []vartime u8)
    requires s.len <= 1024
    ensures dst == [first_is_a(s) for i in 0..1]
    stack(64)
{
    if s.len >= 1 {
        let b: vartime u64 = s[0]
        if b == 97 {
            dst[0] := 1
            return
        }
    }
    dst[0] := 0
}
''')
            orders = td_p / 'orders'
            r_l = _accord('id', str(src), '--fn', 'tag_first', '--out-dir', str(orders))
            self.assertEqual(r_l.returncode, 0, r_l.stdout + r_l.stderr)
            lib_acc = next(orders.glob('*.acc'))
            lib_txt = lib_acc.read_text()
            self.assertIn('ensures a0 == [f0(a1) for v0 in 0..1]', lib_txt)
            self.assertNotIn('vartime u8)', lib_txt.split('contract ')[0])

            carol = td_p / 'carol.acc'
            r_e = _accord('id', str(lib_acc), '--to-exec', '--out', str(carol))
            self.assertEqual(r_e.returncode, 0, r_e.stdout + r_e.stderr)

            for tgt, arch in (('x86-64', 'x86_64'), ('arm64', 'arm64')):
                runner = td_p / f'runner_{arch}.o'
                alice_o = td_p / f'alice_{arch}.o'
                exe = td_p / f'tag_{arch}'
                rb = _run('build-runner', '--requires', id_of(lib_acc), '--store', str(orders), '--store', td,
                          '--contract', id_of(carol), '--target', tgt, '--verifier', 'both', '--out', str(runner))
                self.assertEqual(rb.returncode, 0, rb.stdout + rb.stderr)
                ra = _run('pack', str(src), '--fn', 'tag_first', '--target', arch,
                          '--verifier', 'both', '--out', str(alice_o))
                self.assertEqual(ra.returncode, 0, ra.stdout + ra.stderr)
                rc = _accord('link', str(runner), str(alice_o), '--verifier', 'both', '--out', str(exe))
                self.assertEqual(rc.returncode, 0, rc.stdout + rc.stderr)
                self.assertIn('VERDICT:           shown', rc.stdout)

            # Both verifiers refuse `vartime` inside a mode-neutral `spec fn` parameter type.
            other = td_p / 'vartime.acc'
            other.write_text(carol.read_text().replace('spec fn f0(a0: []u8)', 'spec fn f0(a0: []vartime u8)', 1))
            for exe in (audit._find_lean(), *audit._find_rust()):
                self.assertEqual(subprocess.run([exe, '--read', carol], capture_output=True).returncode, 0)
                r = subprocess.run([exe, '--read', other], capture_output=True, text=True)
                self.assertEqual(r.returncode, 1, r)
                self.assertIn('vartime', r.stdout)

    def test_cli_audit_mandatory_contract_inspect_source_only_advise_and_no_presets(self):
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / 'id.ode'
            obj = Path(td) / 'id.o'
            src.write_text('extern "C" fn id_fn(x: u64) -> u64 ensures result == x stack(0) { return x }\n')
            # 1. `pack` defaults to `--verifier both`.
            rp = _run('pack', str(src), '--target', 'arm64', '--out', str(obj), '--json')
            self.assertEqual(rp.returncode, 0, rp.stdout + rp.stderr)
            pdata = json.loads(rp.stdout)
            self.assertEqual(set(pdata['verifiers']), {'lean', 'rust'})
            cid = pdata['contract_b32']

            # 2. `verify` without `--contract` is refused (exit 2).
            r_no_cid = _accord('verify', str(obj))
            self.assertEqual(r_no_cid.returncode, 2, r_no_cid.stdout + r_no_cid.stderr)
            self.assertIn('--contract', r_no_cid.stderr)

            # 3. `verify` with `--contract ID` defaults to `--verifier both`.
            r_aud = _accord('verify', str(obj), '--contract', cid, '--json')
            self.assertEqual(r_aud.returncode, 0, r_aud.stdout + r_aud.stderr)
            adata = json.loads(r_aud.stdout)
            self.assertEqual(set(adata['verifiers']), {'lean', 'rust'})
            self.assertEqual(adata['verdict'], 'shown')

            # 4. `inspect` is read-only (no verifiers run, no verdict).
            r_ins = _accord('inspect', str(obj), '--show-contract')
            self.assertEqual(r_ins.returncode, 0, r_ins.stdout + r_ins.stderr)
            self.assertIn('not verified', r_ins.stdout)
            self.assertIn(cid, r_ins.stdout)
            self.assertNotIn('VERDICT:', r_ins.stdout)
            r_ins_j = _accord('inspect', str(obj), '--json')
            self.assertEqual(r_ins_j.returncode, 0, r_ins_j.stdout + r_ins_j.stderr)
            idata = json.loads(r_ins_j.stdout)
            self.assertEqual(idata['contract_b32'], cid)
            self.assertNotIn('verdict', idata)
            self.assertNotIn('verifiers', idata)

            # 5. `verify --line` without `--contract` is refused.
            r_ins_bad = _accord('verify', str(obj), '--line', '1')
            self.assertEqual(r_ins_bad.returncode, 2, r_ins_bad.stdout + r_ins_bad.stderr)
            self.assertIn('--contract', r_ins_bad.stderr)

            # 6. `advise` is source-only (refuses ELF objects).
            r_adv_bin = _run('advise', str(obj))
            self.assertEqual(r_adv_bin.returncode, 2, r_adv_bin.stdout + r_adv_bin.stderr)
            self.assertIn('inspect', r_adv_bin.stderr)

            # 7. A reader's commands are `accord`'s alone; `build-exec` and `--preset` are gone from `./ode`.
            for cmd in ('audit', 'canon', 'inspect', 'link', 'spec-test'):
                self.assertEqual(_run(cmd, '--help').returncode, 2)
            self.assertEqual(_run('build-exec', '--help').returncode, 2)
            self.assertEqual(_run('build-runner', '--preset', 'b3stdin-1k').returncode, 2)


if __name__ == "__main__":
    unittest.main()
