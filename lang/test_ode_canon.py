#!/usr/bin/env python3
"""Tests for Ode 2.0 nameless `.acc` canonicalization, BLAKE3-256 contract IDs,
alpha-equivalence, dead-definition pruning, glossary rendering, and pre-2.0 refusal."""
import os
import sys
import re
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode_audit
import ode_canon
import ode_unified
import ode as kcheck_ode
from delivered import File


class TestOdeCanon(unittest.TestCase):
    def test_01_alpha_equivalence_and_idempotence(self):
        s1 = """
// First author's names and comments
const SCALE: u64 = 3
spec fn unused_helper(z: nat) -> nat { z + 99 }
spec fn scaled_sum(xs: []u8, i: nat) -> nat
    decreases xs.len - i
{
    if i >= xs.len { 0 } else { xs[i] * SCALE + scaled_sum(xs, i + 1) }
}
contract my_sum(buf: []vartime u8) -> vartime u64 {
    ensures result == scaled_sum(buf, 0)
    stack(0)
}
"""
        s2 = """
const K: u64 = 3
spec fn g(p: []u8, k: nat) -> nat
    decreases p.len - k
{
    if k >= p.len { 0 } else { p[k] * K + g(p, k + 1) }
}
contract other_name(input: []vartime u8) -> vartime u64 {
    ensures result == g(input, 0)
    stack(0)
}
"""
        c1 = ode_canon.canonicalize(s1)
        c2 = ode_canon.canonicalize(s2)
        self.assertEqual(c1["contract_id"], c2["contract_id"])
        self.assertEqual(c1["canonical"], c2["canonical"])
        self.assertEqual(c1["symbol"], f"accord_{c1['contract_id']}")
        self.assertRegex(c1["contract_id"], r"^[a-z2-7]{52}$")
        self.assertNotIn("unused_helper", c1["canonical"])
        self.assertNotIn("SCALE", c1["canonical"])
        self.assertIn("const C0: u64 = 3", c1["canonical"])
        self.assertIn("spec fn f0(", c1["canonical"])
        self.assertEqual(ode_canon.contract_id(c1["canonical"].encode()), c1["contract_id"])

        # Idempotent second pass
        c1b = ode_canon.canonicalize(c1["canonical"])
        self.assertEqual(c1b["contract_id"], c1["contract_id"])
        self.assertEqual(c1b["canonical"], c1["canonical"])

        # Glossary rendering restores author names without altering contract ID
        rendered = ode_canon.render_with_glossary(c1["canonical"], c1["glossary"])
        self.assertIn("scaled_sum", rendered)
        self.assertIn("SCALE", rendered)
        self.assertIn("buf", rendered)

    def test_02_canonical_acc_roundtrips_through_spec_evaluator(self):
        s = """
spec fn zeros(a: []u8, i: nat) -> bool
    decreases a.len - i
{
    if i >= a.len { true }
    else if a[i] != 0 { false }
    else { zeros(a, i + 1) }
}
contract az(a: []vartime u8) -> vartime bool {
    ensures result == zeros(a, 0)
    stack(0)
}
"""
        c = ode_canon.canonicalize(s)
        bound = ode_canon.bind_symbol(c["canonical"], c["symbol"])
        sp = kcheck_ode.Spec(bound)
        self.assertEqual(sp.call(kcheck_ode.Numbers(), "f0", [0, 0, 0], 0), 1)
        self.assertEqual(sp.call(kcheck_ode.Numbers(), "f0", [0, 1, 0], 0), 0)
        self.assertIn(c["symbol"], sp.contracts)

    def test_03_calling_and_registers_refused_in_standalone_acc(self):
        calling_acc = """
contract f(a: u64) -> u64 {
    ensures result == a
    stack(0)
    calling { args(a = rdi) ret(rax) }
}
"""
        c = ode_canon.canonicalize(calling_acc)
        self.assertNotIn("calling", c["canonical"])
        self.assertNotIn("rdi", c["canonical"])

    def test_only_the_canonical_text_has_an_id(self):
        sum_of = """spec fn f1(a0: nat) -> nat
{
    a0 + 1
}

spec fn f0(a0: []u8, a1: nat) -> nat
    decreases a0.len - a1
{
    if a1 >= a0.len { 0 } else { f1(a0[a1]) + f0(a0, a1 + 1) }
}

"""
        function = sum_of + "contract (a0: []vartime u8) -> vartime u64 {\n    ensures result == f0(a0, 0)\n    stack(0)\n}\n"
        program = sum_of + "executable {\n    requires stdin.len <= 99\n    ensures stdout == [f0(stdin, 0) % 256]\n    stack(4096)\n}\n"
        for text, form in ((function, ode_canon.canonicalize), (program, ode_canon.canonicalize_exec)):
            right = form(text)["canonical"]
            cid = ode_canon.contract_id(right.encode())
            self.assertEqual(cid, ode_canon.blake3_b32(right.encode()))
            one, two, promise = right.split("\n\n")
            for other in (right.replace("f1", "next"), right.replace("a1", "at"), "// a note\n" + right, right.replace("\n", "\r\n"), right[:-1],
                          right.replace("a0 + 1", "(a0 + 1)"), "\n\n".join((two, one, promise))):
                with self.subTest(other=other), self.assertRaisesRegex(ValueError, f"not in canonical form.*{cid}"):
                    self.assertNotEqual(ode_canon.blake3_b32(other.encode()), cid)
                    ode_canon.contract_id(other.encode())
        for text in (b"", b"\xff", b"executable {", b"contract", program.encode() + program.encode()):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "not a contract"):
                ode_canon.contract_id(text)

    def test_the_tools_refuse_a_file_whose_contract_misleads(self):
        """Names that somebody chose, or a type that is not so. The verifiers read the text as it is: it has this hash, and the code keeps what it says."""
        source = 'spec fn twice(x: nat) -> nat { 2 * x }\nextern "C" fn f(x: u64) -> u64 requires x < 100 ensures result == twice(x) stack(0) { return x + x }\n'
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "f.ode").write_text(source)
            r = ode_audit.pack_verified(f"{tmp}/f.ode", f"{tmp}/f.o", target="arm64", verifier="both")
            self.assertEqual(r["verdict"], "shown", r["errors"])
            file = File.of(Path(tmp, "f.o").read_bytes()); was = file.functions[0].name
            for old, new, why in ((b"f0", b"twice", f"has the ID {r['contract_b32']}"), (b"(a0: nat) -> nat", b"(a0: nat) -> u8", "`f0`: the result can be any number, and `u8` ends at 255")):
                with self.subTest(new):
                    text = file.contract.replace(old, new); self.assertNotEqual(text, file.contract)
                    symbol = ode_canon.accord_symbol(ode_canon.blake3_b32(text)); cid = symbol.removeprefix("accord_")
                    proof = file.proof.replace(old, new).replace(was.encode(), symbol.encode())
                    data = replace(file, contract=text, functions=(file.functions[0].renamed({was: symbol}),), proof=proof).bytes()
                    self.assertEqual({k: v["ok"] for k, v in ode_audit.ask(data, cid, verifier="both").items()}, {"odeverify": True, "verify2": True})
                    for chosen in (None, cid):
                        report = ode_audit.audit(data, chosen, verifier="both")
                        self.assertEqual((report["verdict"], report["verifiers"]), ("refused", {}))
                        self.assertIn(why, report["errors"][0])
                    Path(tmp, "chosen.acc").write_bytes(text)
                    with self.assertRaisesRegex(ValueError, "chosen.acc: .*" + re.escape(why)): ode_canon.contracts_by_id([cid], [tmp])

    def test_standalone_contract_never_drops_an_import(self):
        plain = 'contract (x: u64) -> u64 { ensures result == x stack(0) }'
        digest = ode_canon.canonicalize(plain)['contract_id']
        text = f'use other = "{digest}"\n' + plain
        with self.assertRaisesRegex(ValueError, 'use.*standalone'):
            ode_canon.canonicalize(text)
        with self.assertRaisesRegex(kcheck_ode.Err, 'use.*standalone'):
            kcheck_ode.Spec(text)

    def test_duplicate_definitions_never_change_the_order(self):
        # The canonicalizer must not allow the second definition to take
        # the place of the first before either contract reader sees it.
        constant = 'contract (n: u64) -> u64 { ensures result == K stack(0) }'
        function = 'contract (n: u64) -> u64 { ensures result == f(n) stack(0) }'
        answer = 'contract (n: u64) -> u64 { ensures result == n stack(0) }'
        for source in (
            'const K:u64 = 0\nconst K:u64 = 1\n' + constant,
            'spec fn f(x:nat) -> nat { 0 }\nspec fn f(x:nat) -> nat { x }\n' + function,
            answer + '\n' + answer.replace('== n', '== 0'),
            answer + '\n' + answer.replace('contract (', 'contract __ode_nameless__('),
            answer.replace('n: u64', 'n: u64, n: u64'),
        ):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, 'duplicate'):
                ode_canon.canonicalize(source)
            with self.subTest(source=source), self.assertRaisesRegex(kcheck_ode.Err, 'duplicate'):
                kcheck_ode.Spec(source)

    def test_single_stack_and_measure_before_canonicalization(self):
        # Neither a semicolon nor a second batch of clauses makes a new
        # contract. A repeated term must not silently replace the first.
        for name, clauses in [('stack', 'stack(0) stack(8)'),
                              ('stack', 'stack(8 + 8 * n); stack(0)'),
                              ('decreases', 'decreases n; stack(0) decreases n')]:
            src = 'contract (n: vartime u64) -> u64 { ensures result == n ' + clauses + ' }'
            with self.subTest(clauses=clauses), self.assertRaisesRegex(ValueError, name):
                ode_canon.canonicalize(src)
            with self.subTest(clauses=clauses), self.assertRaisesRegex(kcheck_ode.Err, name):
                kcheck_ode.Spec(src)
        recursive = '''spec fn f(n: nat) -> nat decreases n decreases 0 { n }
contract (n:u64) -> u64 { ensures result == f(n) stack(0) }'''
        with self.assertRaisesRegex(ValueError, 'decreases'):
            ode_canon.canonicalize(recursive)

    def test_every_function_here_compiles_for_some_machine(self):
        """What no machine's compiler accepts was never proved, whatever its file says. Records of old experiments keep the syntax of their day."""
        root = Path(__file__).resolve().parent.parent
        files = [p for d in ("examples", "std", "paper/examples") for p in sorted((root / d).rglob("*.ode"))]
        self.assertGreater(len(files), 60)
        count = 0
        for path in files:
            src_text = path.read_text(encoding="utf-8")
            by_target = {}
            for target in ("x86_64", "arm64"):
                try:
                    by_target[target] = ode_unified.parse_unified(src_text, src=str(path), stores=[root / "examples/gate"], target=target)
                except ValueError as exc:
                    by_target[target] = str(exc)
            any_ok = next((v for v in by_target.values() if isinstance(v, dict)), None)
            self.assertIsNotNone(any_ok, f"{path}: {by_target}")
            for fn in any_ok["root_fns"]:
                refusals = []
                for target in ("x86_64", "arm64"):
                    p_t = by_target[target]
                    if not isinstance(p_t, dict):
                        refusals.append(f"{target}: {p_t}")
                        continue
                    try:
                        ode_unified.extract_spec(p_t, target_key=target, fn_name=fn["name"], src=str(path))
                    except ValueError as exc:
                        refusals.append(f"{target}: {exc}")
                with self.subTest(file=str(path.relative_to(root)), function=fn["name"]):
                    self.assertLess(len(refusals), 2, "\n".join(refusals))
                count += 1
        self.assertGreater(count, 600)

    def test_04_pre_2_0_acc_rejected(self):
        for bad in (
            "def f(x) { x + 1 }\ncontract c(a: number) { returns f(a)\n stack 0 }",
            "contract c(a: n bytes, n: number) { returns 0\n trace depends on a, n\n stack 0 }",
            "layout L 8 { a: number at 0 }\ncontract c(p: L) { returns 0\n stack 0 }",
        ):
            with self.assertRaises(ValueError):
                ode_canon.canonicalize(bad)


if __name__ == "__main__":
    unittest.main()
