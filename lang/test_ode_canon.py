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
        for text in (function, program):
            right = ode_canon.canonicalize(text)["canonical"]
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
                    self.assertEqual({k: v["ok"] for k, v in ode_audit.ask(data, cid, verifier="both").items()}, {"lean": True, "rust": True})
                    report = ode_audit.audit(data, cid, verifier="both")
                    self.assertEqual((report["verdict"], report["verifiers"]), ("refused", {}))
                    self.assertIn(why, report["errors"][0])
                    no_cid = ode_audit.audit(data, None, verifier="both")
                    self.assertEqual((no_cid["verdict"], no_cid["verifiers"]), ("refused", {}))
                    self.assertIn("explicit 52-character", no_cid["errors"][0])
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
                    by_target[target] = ode_unified.parse_unified(src_text, src=str(path), stores=[root / "examples/gate", root / "examples/b3stdin/fast"], target=target)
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

    def test_05_merkle_order_independence_dedup_and_normalizations(self):
        # 1. Clause order, `&&` splitting, `true` elision, `>`/`>=` -> `<`/`<=`,
        # `..=` -> `..`, full-range -> bare `uW`, and definition order all yield the SAME ID.
        a = """
const B: u64 = 20
const A: u64 = 10
spec fn inc(x: nat) -> nat { x + A }
spec fn inc_dup(y: nat) -> nat { y + A }
spec fn dbl(x: nat) -> nat { x * 2 + B }
contract f(x: u64 in 0..=255, y: u64 in ..=9, z: u64) -> u64 {
    requires z >= 5 && x > 1 && true
    requires y < 10
    ensures result == inc(x) + dbl(y) + inc_dup(x)
    stack(0)
}
"""
        b = """
const K1: u64 = 10
const K2: u64 = 10
const K3: u64 = 20
spec fn q(n: nat) -> nat { n * 2 + K3 }
spec fn p(m: nat) -> nat { m + K2 }
contract g(u: u64 in 0..256, v: u64 in 0..10, w: u64) -> u64 {
    requires v < 10
    requires 1 < u
    requires 5 <= w
    ensures result == p(u) + q(v) + p(u)
    stack(0)
}
"""
        ca, cb = ode_canon.canonicalize(a), ode_canon.canonicalize(b)
        self.assertEqual(ca["contract_id"], cb["contract_id"])
        self.assertEqual(ca["canonical"], cb["canonical"])
        # Identical `const`s (`K1`, `K2`) and `spec fn`s (`inc`, `inc_dup`) deduplicate cleanly.
        self.assertEqual(ca["canonical"].count("spec fn f"), 2)
        self.assertEqual(cb["canonical"].count("const C"), 2)
        self.assertIn("a0: u64 in 0..256, a1: u64 in 0..10, a2: u64", ca["canonical"])
        self.assertIn("requires 1 < a0", ca["canonical"])
        self.assertIn("requires 5 <= a2", ca["canonical"])

        # 2. `disjoint` permutation and N-ary expansion normalize to sorted pairwise calls.
        dj1 = "contract (out a: [4]u8, b: [4]u8, c: [4]u8) { requires disjoint(c, a, b, 1) ensures a == b stack(0) }"
        dj2 = "contract (out a: [4]u8, b: [4]u8, c: [4]u8) { requires disjoint(b, a, 1), disjoint(c, a, 1), disjoint(c, b, 1) ensures a == b stack(0) }"
        self.assertEqual(ode_canon.canonicalize(dj1)["contract_id"], ode_canon.canonicalize(dj2)["contract_id"])

        # 3. Per-clause `v0` reset makes clause ordering independent of comprehension binders.
        comp1 = """
contract (out a: [4]u8, out b: [4]u8, x: u64 in 0..256) {
    ensures a == [u8((i + x) % 256) for i in 0..4]
    ensures b == [u8((j * 2 + x) % 256) for j in 0..4]
    stack(0)
}
"""
        comp2 = """
contract (out a: [4]u8, out b: [4]u8, x: u64 in 0..256) {
    ensures b == [u8((k * 2 + x) % 256) for k in 0..4]
    ensures a == [u8((m + x) % 256) for m in 0..4]
    stack(0)
}
"""
        self.assertEqual(ode_canon.canonicalize(comp1)["contract_id"], ode_canon.canonicalize(comp2)["contract_id"])

    def test_06_ast_glossary_render_preserves_local_scopes_and_fields(self):
        src = """
spec fn helper(item: []u8) -> nat {
    let a0 = item.len
    a0 + 1
}
contract (msg: []u8) -> u64 {
    ensures result == helper(msg)
    stack(0)
}
"""
        c = ode_canon.canonicalize(src)
        rendered = ode_canon.render_with_glossary(c["canonical"], c["glossary"])
        self.assertIn("spec fn helper(item: []u8)", rendered)
        self.assertIn("item.len", rendered)
        self.assertIn("contract (msg: []u8)", rendered)
        # Local `v0` inside `helper` must stay `v0` (not corrupted into `msg`).
        self.assertIn("let v0 = item.len", rendered)

    def test_07_exec_contract_from_lib_fails_stop_on_untranslatable_clauses(self):
        for bad, pat in (
            ("contract (out d: [4]u8, x: []u8) -> u64 { requires x.len <= 16 ensures d == [0,0,0,0], result == 0 stack(0) }", "void 2-parameter"),
            ("contract (out d: [4]u8, x: []u8) { requires x.len <= 16, x.len >= 4 ensures d == [0,0,0,0] stack(0) }", "cannot translate library precondition"),
            ("contract (out d: [4]u8, x: []u8) { requires x.len <= 16 ensures d == [0,0,0,0], d[0] < 10 stack(0) }", "cannot translate extra postcondition"),
            ("contract (out d: [4]u8, x: []u8) { requires x.len <= 16 ensures d == [0,0,0,0] stack(16 + x.len) }", "constant `stack"),
        ):
            with self.subTest(pat=pat), self.assertRaisesRegex(ValueError, pat):
                ode_canon.exec_contract_from_lib(bad)

    def test_08_find_by_hash_fast_path_and_no_stale_cache(self):
        c1 = ode_canon.canonicalize("contract (x: u64) -> u64 { ensures result == x stack(0) }")
        c2 = ode_canon.canonicalize("contract (x: u64) -> u64 { ensures result == x + 1 stack(0) }")
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / f"{c1['contract_id']}.acc"
            p.write_text(c1["canonical"], encoding="utf-8")
            hit = ode_canon.find_by_hash(c1["contract_id"], ".acc", [td])
            self.assertIsNotNone(hit)
            self.assertEqual(hit[0], str(p))
            # Overwrite same path immediately (same mtime second): must reflect new bytes with no stale cache.
            p.write_text(c2["canonical"], encoding="utf-8")
            self.assertIsNone(ode_canon.find_by_hash(c1["contract_id"], ".acc", [td]))
            self.assertIsNotNone(ode_canon.find_by_hash(c2["contract_id"], ".acc", [td]))

    def test_09_ode_fit_independent_and_rotr_shift_bounds_and_meaning_byte_views(self):
        import ode_fit, meaning
        # `ode_fit` does not import `meaning` (breaks the circular import).
        self.assertNotIn("meaning", ode_fit.__dict__)
        # `>>>` shift count > bit width is refused by `ode_fit`.
        with self.assertRaisesRegex(ValueError, "shift"):
            ode_canon.canonicalize("spec fn f(x: u32) -> u32 { x >>> 33 }\ncontract (x: u64 in 0..4294967296) -> u32 { ensures result == f(x) stack(0) }")
        with self.assertRaisesRegex(ValueError, "shift"):
            ode_canon.canonicalize("spec fn f(x: u64) -> u64 { x >>> 65 }\ncontract (x: u64) -> u64 { ensures result == f(x) stack(0) }")
        # Valid 32-bit (`0..=32`) and 64-bit (`0..=64`) `>>>` both pass `ode_fit`.
        ode_canon.canonicalize("spec fn f(x: u32) -> u32 { x >>> 7 }\ncontract (x: u64 in 0..4294967296) -> u32 { ensures result == f(x) stack(0) }")
        ode_canon.canonicalize("spec fn f(x: u32) -> u32 { x >>> 32 }\ncontract (x: u64 in 0..4294967296) -> u32 { ensures result == f(x) stack(0) }")
        ode_canon.canonicalize("spec fn f(x: u64) -> u64 { x >>> 19 }\ncontract (x: u64) -> u64 { ensures result == f(x) stack(0) }")
        ode_canon.canonicalize("spec fn f(x: u64) -> u64 { x >>> 64 }\ncontract (x: u64) -> u64 { ensures result == f(x) stack(0) }")
        # `meaning.py` evaluates little-endian byte views `a.u16(i)` / `a.u32(i)` / `a.u64(i)`.
        acc = ode_canon.canonicalize(
            "spec fn rd(a: [8]u8) -> nat { a.u16(0) + a.u32(0) + a.u64(0) }\n"
            "contract (a: [8]u8) -> u64 { ensures result == u64(rd(a)) stack(0) }"
        )["canonical"]
        ev = meaning.Meaning(acc)
        bs = [1, 2, 0, 0, 0, 0, 0, 0]
        self.assertEqual(ev.call("f0", [(("array", 8, 8), bs)])[1], 3 * (1 + 2 * 256))

    def test_a_contract_has_one_id_wherever_it_is_written(self):
        """In a file of its own and at a function in Ode source: a buyer writes the one, and a supplier the other."""
        defs = "spec fn small(x: u64) -> bool { x < 3 }\nspec fn pair(x: u8) -> [2]u8 { [x, x] }\nspec fn low(a: []u8) -> u64 { a.u64(0) }\n"
        for given, promise, body in (
            ("(a: []vartime u8) -> vartime bool", "result == (a.len < 5)", "return a.len < 5"),
            ("(x: u64) -> bool", "result == small(x)", "return x < 3"),
            ("(x: u64, y: u64 in 0..2) -> bool", "result == !(x < 3 && y == 1)", "return x >= 3"),
            *((f"(out o: [8]{t}, x: [8]{t})", "o == [x[i] ^ 1 for i in 0..8]", "for i in 0..8 { o[i] := x[i] ^ 1 }") for t in ("u8", "u32", "u64")),
            ("(mut o: [8]u8)", "o == [old(o)[i] ^ 1 for i in 0..8]", "for i in 0..8 { o[i] := o[i] ^ 1 }"),
            ("(out o: [2]u8, x: u64 in 0..256)", "o == [x, 3]", "o[0] := x\n    o[1] := 3"),
            ("(out o: [2]u64, x: u64)", "o == [x, 3]", "o[0] := x\n    o[1] := 3"),
            ("(out o: [16]u8, x: [2]u64)", "o == le_bytes(8, [x[i] for i in 0..2])", "o.u64(0) := x[0]\n    o.u64(8) := x[1]"),
            ("(out o: [2]u8, x: u64 in 0..256)", "o == pair(x)", "o[0] := x\n    o[1] := x"),
            *(("(x: u64 in 0..256) -> u8", f"result <= {n}", "return 7") for n in (0, 7, 200, 255, 256, 2 ** 32)),
            ("(x: u64 in 0..256) -> u8 in 0..50", "result < 40, result < 100 || x == 3", "return 7"),
            ("(a: [16]u8) -> u64", "result == a.u64(8)", "return a.u64(8)"),
            ("(a: [16]u8, o: vartime u64) -> u64", "result == low(a[o..o + 8])", "return a.u64(o)"),
        ):
            with self.subTest(given, promise=promise):
                alone = ode_canon.canonicalize(f"{defs}contract {given} {{\n    ensures {promise}\n    stack(0)\n}}\n")
                there = ode_canon.canonicalize_ode(f'{defs}extern "C" fn f{given}\n    ensures {promise}\n    stack(0)\n{{\n    {body}\n}}\n', target="x86_64")
                self.assertEqual(there["canonical"], alone["canonical"])

    def test_what_is_said_in_one_way(self):
        """Two texts that differ only in how they are written have one ID; and each canonical text is its own."""
        pre = "spec fn g(a: []u8, x: u64) -> u64 { %s }\ncontract (a: []u8, x: u64) -> u64 { ensures result == g(a, x) stack(0) }"
        for one, other in (
            ("if x > 5 { 1 } else { if x > 3 { 2 } else { 3 } }", "if 5 < x { 1 } else if 3 < x { 2 } else { 3 }"),
            ("if x > 5 { 1 } else { let y = x\n if y > 3 { 2 } else { 3 } }", None),
            ("[a[i] for i in 0..a.len][1..][0]", "[a[i] for i in 0..a.len][1..[a[j] for j in 0..a.len].len][0]"),
        ):
            with self.subTest(one):
                text = ode_canon.canonicalize(pre % one)["canonical"]
                self.assertEqual(ode_canon.canonicalize(text)["canonical"], text)
                if other: self.assertEqual(ode_canon.canonicalize(pre % other)["canonical"], text)
        kept = ode_canon.canonicalize("contract (x: { y: { z: u64 in 1..9 | z < 5 } | y < 4 }) -> u64 { ensures result == x stack(0) }")["canonical"]
        self.assertIn("(a0: { v1: { v0: u64 in 1..9 | v0 < 5 } | v1 < 4 })", kept)
        for text, why in (("contract (x: usize) -> u64 { ensures result == x stack(0) }", "a contract has no type `usize`"),
                          ("contract (x: u64) -> u64 { ensures result == x needs() stack(0) }", "`needs()` names nothing")):
            with self.subTest(text): self.assertRaisesRegex(ValueError, re.escape(why), ode_canon.canonicalize, text)

    def test_10_glossary_renames_const_in_param_type_and_avoids_collisions(self):
        c = ode_canon.canonicalize(
            "const N: nat = 4\n"
            "spec fn first(xs: [N]u8) -> u8 { xs[0] }\n"
            "spec fn second(xs: [N]u8) -> u8 { xs[1] }\n"
            "contract (buf: [N]u8) -> u8 { ensures result == first(buf) + second(buf) stack(0) }\n"
        )
        # Normal glossary must rename `C0` inside `spec fn` parameter type `[C0]u8` too.
        rendered = ode_canon.render_with_glossary(c["canonical"], c["glossary"])
        self.assertIn("const N: nat = 4", rendered)
        self.assertNotIn("[C0]u8", rendered)
        self.assertIn("[N]u8", rendered)
        # Adversarial glossary mapping `f0 -> f1` must not collide with unrenamed `f1`.
        safe = ode_canon.render_with_glossary(c["canonical"], {"f0": "f1"})
        self.assertEqual(ode_canon.canonicalize(safe)["canonical"], c["canonical"])


if __name__ == "__main__":
    unittest.main()
