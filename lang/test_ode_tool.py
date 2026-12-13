#!/usr/bin/env python3
"""End-to-end CLI tests for `lang/ode_tool.py` on pure Ode 2.0 `.ode` and `.ocl` files."""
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
VERIFY2_BIN = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")

ALL_ZERO_SRC = """\
spec fn zeros_from(a: &[u8], i: nat) -> bool
    requires i <= a.len
    decreases a.len - i
{
    if i == a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}

extern "C" fn all_zero(a: &[trace u8]) -> trace bool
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


def _run(*args, stdin_text=None):
    return subprocess.run(
        [sys.executable, TOOL, *args],
        input=stdin_text,
        capture_output=True,
        text=True,
    )


class TestOdeToolCLI(unittest.TestCase):
    def test_audit_requires_a_certificate_argument(self):
        r = _run('audit', 'example.o', '--verifier', 'both')
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn('--proof', r.stderr)
        self.assertIn('required', r.stderr)

    def test_arch_selection_still_checks_the_profile(self):
        r = _run('advise', 'example.ode', '--arch', 'not-a-processor')
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn('--arch', r.stderr)
        self.assertIn('not-a-processor', r.stderr)
        self.assertIn('choose from', r.stderr)

    def _audit_trace_permission(self, path, site):
        # Keep the object, caller contract and proof steps. Vary only
        # the permission in the helper contract inside the proof file.
        cid = 'vgybx6kxkovtbdhxg43cuayqs2t5ds4lkbbkrmccinc7oqabhvwa'
        with path.with_suffix('.proof').open('rb') as f:
            evidence = f.read()
        self.assertEqual(evidence.count(b'item: u64'), 1)
        proof = path.with_name('offered.proof')
        for rc, data in enumerate((evidence, evidence.replace(b'item: u64', b'item: trace u64'))):
            with proof.open('wb') as f:
                f.write(data)
            r = _run('audit', str(path.with_suffix('.o')), '--proof', str(proof), '--json',
                     '--expect-contract', cid, '--verifier', 'both')
            self.assertEqual(r.returncode, rc, r.stderr)
            reply = json.loads(r.stdout)
            self.assertEqual(reply['coverage']['functions'], 2)
            engines = reply['verifiers']
            self.assertEqual(set(engines), {'odeverify', 'verify2'})
            for v in engines.values():
                self.assertEqual(v['returncode'], rc, v)
                if rc:
                    self.assertIn('ode_' + cid, v['output'])
                    self.assertIn('may depend on values kept out of the trace', v['output'])
            if rc:
                self.assertIn(f'at a {site},', engines['odeverify']['output'])

    def test_call_trace_hint(self):
        # Only the second argument conflicts, even though both allow
        # a trace dependence in the helper. Its body uses no branch.
        src = '''fn copy(first: trace u64, item: trace u64) -> u64
    ensures result == item
    stack(0)
{
    return item
}

extern "C" fn pass(other: trace u64, value: u64) -> u64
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
                                     ('helper', program.replace('item: trace u64', 'item: u64')),
                                     ('caller', program.replace('value: u64', 'value: trace u64'))]:
                    with self.subTest(arch=arch, site=site, change=change), tempfile.TemporaryDirectory() as td:
                        path = Path(td) / 'pass.ode'
                        with path.open('w') as f:
                            f.write(text)
                        r = _run('pack', str(path), '--target', arch, '--fn', 'pass', '--c-abi', '--verifier', 'both',
                                 '--out', str(path.with_suffix('.o')), '--proof', str(path.with_suffix('.proof')))
                        msg = r.stdout + r.stderr
                        if change != 'conflict':
                            self.assertEqual(r.returncode, 0, msg)
                            if change == 'helper':
                                self._audit_trace_permission(path, site)
                            continue
                        self.assertEqual(r.returncode, 1, msg)
                        self.assertIn(f'at a {site},', msg)
                        self.assertIn('hint: `copy` marks `item` as `trace`', msg)
                        self.assertIn('Pass only a value the caller allows to affect the trace', msg)
                        self.assertNotIn('`first`', msg)
                        self.assertNotIn('shows in the trace', msg)

    def test_loop_assumption_is_not_the_measure(self):
        src = """extern "C" fn head_case(n: trace u64) -> trace u64
    requires n <= 8
    ensures result == (if n == 0 { 0 } else { 1 })
    stack(0)
{
    var i: trace u64 := 0
    var j: trace u64 := 0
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
        joined = """extern "C" fn head_case(n: trace u64) -> trace u64
    ensures result == (if n == 0 { 0 } else { 1 })
    stack(0)
{
    var j: trace u64 := 0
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
                    r = _run("pack", str(path), "--c-abi", "--fn", "head_case", "--target", arch,
                             "--verifier", "both", "--out", str(path.with_suffix(".o")),
                             "--proof", str(path.with_suffix(".proof")))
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
extern "C" fn adjust(x: u64<0..2251799813685248>, c: u64<0..2>) -> u64
    ensures result == bump(x, c)
    stack(0)
{
    return x + c * 19
}
'''
        cid = '3hijdakng7wwqpplkc2q75pkksnc3ttyb7cgtirtjbvu33tcjr3q'
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                path = Path(td) / 'adjust.ode'
                obj, pf = path.with_suffix('.o'), path.with_suffix('.proof')
                with path.open('w') as f:
                    f.write(src)
                pack = _run('pack', str(path), '--target', arch, '--c-abi', '--verifier', 'both',
                            '--out', str(obj), '--proof', str(pf))
                self.assertEqual(pack.returncode, 0, pack.stdout + pack.stderr)
                path.unlink()  # Neither presentation nor replay needs source.
                with pf.open() as f:
                    original = f.read()
                # Move the physical line numbers without changing the proof items.
                bundle = '=== ode-helpers ===\norder: ode_' + cid + '\n=== ode-proof ===\n' + original
                with pf.open('w') as f:
                    f.write(bundle)
                cmd = ['advise', str(obj), '--proof', str(pf), '--target', arch, '--json']
                def view(*args, rc=0):
                    run = _run(*cmd, *args)
                    self.assertEqual(run.returncode, rc, run.stdout + run.stderr)
                    return json.loads(run.stdout)
                report = view('--expect-contract', cid)
                self.assertEqual(report['expect_contract'], cid)
                index, = report['functions']
                self.assertEqual(index['steps'], original.count('\ns '))
                self.assertEqual(index['items'], sum(original.count('\n' + k) for k in ('t ', 'k ', 'q')))
                split, = index['split_lines']
                self.assertEqual(bundle.splitlines()[split-1], 't split')
                cut = view('--line', str(split+1), '--asm')
                self.assertIsNone(cut['expect_contract'])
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
                hit = view('--line', '7')['detail']
                self.assertEqual((hit['first'], hit['last']), (5, 8))
                self.assertEqual(hit['derivation'][1]['reason'], 'negated goal')
                self.assertEqual(hit['derivation'][-1]['fact'], '-1 >= 0')
                self.assertEqual(hit['derivation'][0]['reason'], 'also an entry fact')
                self.assertFalse(hit['case_path'])
                # Repeat the question inside the first case, padding only
                # the first child with a duplicate premise. Neither the
                # number of tags nor the midpoint tells us where it ends.
                left = records[first:second]
                longer = left.copy()
                pos = next(i for i, row in enumerate(left) if row.startswith('s '))
                longer.insert(pos, left[pos-1])
                nested = records[:first] + records[first-2:first] + longer + left + records[second:]
                with pf.open('w') as f:
                    f.write('\n'.join(nested) + '\n')
                later = first + 2 + len(longer) + len(left) + 1
                probe = view('--line', str(later))
                outer, = probe['functions'][0]['cases']
                inner = outer['arms'][0]['split']
                self.assertEqual(inner['arms'][0]['last'], first + 2 + len(longer))
                self.assertTrue(inner['arms'][0]['follows_before_split'])
                self.assertFalse(inner['arms'][1]['follows_before_split'])
                self.assertEqual(outer['arms'][1]['first'], later)
                self.assertEqual([(c['line'], c['side']) for c in probe['detail']['case_path']], [(split, 2)])
                inside = view('--line', str(inner['arms'][0]['first']))['detail']
                self.assertEqual([(c['line'], c['side']) for c in inside['case_path']],
                                 [(split, 1), (split+2, 1)])
                # Leading decimal zeros do not change the row or its local
                # index. Header offsets must still count CRLF as one line.
                zeros = '0' * 4301
                padded = bundle.replace('s 0 18 ', 's ' + zeros + ' 18 ', 1)
                padded = padded.replace('r -1 ', 'r -' + zeros + '1 ', 1)
                with pf.open('wb') as f:
                    f.write(padded.replace('\n', '\r\n').encode())
                self.assertEqual(view('--line', '7')['detail'], hit)
                wrong = view('--expect-contract', 'a' * 52, rc=1)
                self.assertNotIn('functions', wrong)
                self.assertIn('contract hash mismatch', str(wrong['errors']))
                bad = bundle.replace('\ns 0 18 1 1 1\n', '\ns 0 0 1 1 1\n', 1)
                self.assertNotEqual(bundle, bad)
                with pf.open('w') as f:
                    f.write(bad)
                result = view('--line', '7', rc=1)
                self.assertNotIn('detail', result)
                self.assertIn('arithmetic', str(result['errors']))

    def test_optional_split_with_empty_arms(self):
        for arch in ('x86_64', 'arm64'):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as td:
                src = Path(td) / 'id.ode'
                obj, pf = src.with_suffix('.o'), src.with_suffix('.proof')
                with src.open('w') as f:
                    f.write('extern "C" fn identity(x: u64) -> u64 ensures result == x stack(0) { return x }')
                pack = _run('pack', str(src), '--target', arch, '--c-abi', '--verifier', 'both',
                            '--out', str(obj), '--proof', str(pf))
                self.assertEqual(pack.returncode, 0, pack.stderr + pack.stdout)
                with pf.open('a') as f:
                    f.write('t split\nk 0 -1\nt split\nk 0\n')
                run = _run('advise', str(obj), '--proof', str(pf), '--line', '4', '--json')
                self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
                report = json.loads(run.stdout)
                outer, = report['functions'][0]['cases']
                left, right = outer['arms']
                self.assertNotIn('value', left)  # not a bit
                self.assertEqual((left['first'], left['last']), (4, 5))
                self.assertIsNone(right['first'])
                self.assertTrue(all(a['first'] is None for a in left['split']['arms']))
                detail = report['detail']
                self.assertEqual(detail['instruction'], '.ret')
                self.assertEqual(detail['request'], 'prefix replay needed no more items')
                self.assertIsNone(detail['prefix_pc'])
                # At depth eight a leaf consumes no items. The next tag
                # starts its parent's sibling arm, not a ninth level.
                with pf.open() as f:
                    header = f.readline()
                for count in (9, 255, 256):
                    with pf.open('w') as f:
                        f.write(header + 't split\nk 0\n' * count)
                    run = _run('advise', str(obj), '--proof', str(pf), '--line', '18', '--json')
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
                    self.assertEqual([c['line'] for c in path], list(range(2, 16, 2)))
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

            # 2. canon (--json, --out-dir, --glossary-out)
            g_p = Path(td) / "glossary.json"
            rc = _run("canon", str(src_p), "--fn", "all_zero", "--target", "x86_64",
                      "--out-dir", td, "--glossary-out", str(g_p), "--json")
            self.assertEqual(rc.returncode, 0, rc.stderr)
            cdata = json.loads(rc.stdout)
            cid = cdata["contract_id"]
            self.assertRegex(cid, r"^[a-z2-7]{52}$")
            ocl_p = Path(cdata["ocl_path"])
            self.assertTrue(ocl_p.is_file())

            # 3. spec-test on both .ode and canonical .ocl + glossary
            rs1 = _run("spec-test", str(src_p), "--call", "zeros_from", "--arg", "[0, 0, 0]", "--arg", "0")
            self.assertEqual(rs1.returncode, 0, rs1.stderr)
            self.assertEqual(json.loads(rs1.stdout), 1)
            rs2 = _run("spec-test", str(ocl_p), "--glossary", str(g_p),
                       "--call", "zeros_from", "--arg", "[0, 7, 0]", "--arg", "0")
            self.assertEqual(rs2.returncode, 0, rs2.stderr)
            self.assertEqual(json.loads(rs2.stdout), 0)

            # 4. advise --asm --target x86_64 and arm64
            for arch in ("x86_64", "arm64"):
                ra = _run("advise", str(src_p), "--target", arch, "--asm")
                self.assertEqual(ra.returncode, 0, f"{arch}: {ra.stderr}")
                self.assertIn("all_zero", ra.stdout)

            # 5. check
            rk = _run("check", str(src_p), "--target", "x86_64")
            self.assertEqual(rk.returncode, 0, rk.stdout + rk.stderr)
            self.assertIn("shown:", rk.stdout)

            # 6. pack + audit (both ISAs, both verifiers if verify2 built)
            vmode = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"
            cids = {}
            for arch in ("x86_64", "arm64"):
                out_o = Path(td) / f"az_{arch}.o"
                out_p = Path(td) / f"az_{arch}.proof"
                rp = _run("pack", str(src_p), "--fn", "all_zero", "--target", arch,
                          "--out", str(out_o), "--proof", str(out_p), "--verifier", vmode, "--json")
                self.assertEqual(rp.returncode, 0, f"{arch}: {rp.stdout}\n{rp.stderr}")
                pdata = json.loads(rp.stdout)
                self.assertEqual(pdata["verdict"], "shown")
                cids[arch] = pdata["contract_b32"]

                rau = _run("audit", str(out_o), "--proof", str(out_p),
                           "--expect-contract", cid, "--show-contract", "--glossary", str(g_p),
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


if __name__ == "__main__":
    unittest.main()
