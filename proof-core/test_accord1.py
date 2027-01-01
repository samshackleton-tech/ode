"""The two verifiers on files that keep contracts of Accord 1: what they have to refuse.

A proof brings the contract that it is about, in terms of its own, and the maker of a file may have written anything there. So each
of these files has a proof that says something else than the chosen contract, in one place. The proof that follows is the right one
for the contract that was asked about. What is tested is that each verifier finds the difference, and says so."""
import os
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "lang")]

import accord1
import built
import delivered
import ode_audit

SAMPLES = os.path.join(ROOT, "paper", "examples", "accord-language")
OTHER = "refused: the proof is about another contract than the one that was chosen"
RUST = os.path.join(HERE, "verify2-rs", "target", "release", "accord-verify-rust")
FALSE = {  # what the restated contract says, and what it says here instead
    "find": [
        ("nothing of the element at the result", "    ensures a0.len <= result || a0[result] == u8(a1)\n", ""),
        ("nothing of the elements before it", "    ensures f0(a0, u8(a1), result) == 1\n", ""),
        ("nothing of its size", "    ensures result <= a0.len\n", ""),
        ("1 where an element is the byte", "{ f0(a0, a1, a2 - 1) } else { 0 }", "{ f0(a0, a1, a2 - 1) } else { 1 }"),
        ("1 where there is no element", "else if a0.len <= a2 - 1 { 0 }", "else if a0.len <= a2 - 1 { 1 }"),
        ("only the last element", "{ f0(a0, a1, a2 - 1) }", "{ 1 }"),
        ("not the first element", "if a2 <= 0 { 1 }", "if a2 <= 1 { 1 }"),
        ("equal instead of different", "a0[a2 - 1] != a1", "a0[a2 - 1] == a1"),
        ("always the first element", "a0[a2 - 1] != a1", "a0[0] != a1"),
        ("the whole register", "ensures f0(a0, u8(a1), result)", "ensures f0(a0, a1, result)"),
        ("the first half", "f0(a0, u8(a1), result) == 1", "f0(a0, u8(a1), result / 2) == 1"),
        ("that it does not hold", "f0(a0, u8(a1), result) == 1", "f0(a0, u8(a1), result) == 0"),
        ("that all of the register may show", "a1: u64) ->", "a1: vartime u64) ->"),
        ("more stack", "stack(0)", "stack(8)"),
        ("a demand on the caller", "-> u64 {\n", "-> u64 {\n    requires a0.len <= 100\n"),
        ("`or` for `and`", "ensures result <= a0.len", "ensures result <= a0.len || result == 7"),
        ("every other element", "a0, a1, a2 - 1) }", "a0, a1, a2 - 2) }"),
    ],
    "add_into": [
        ("the other array twice", "old(a0)[v0] + a1[v0]", "a1[v0] + a1[v0]"),
        ("the elements the other way round", "a1[v0])", "a1[7 - v0])"),
        ("sixteen bits of each", "u32(old", "u16(old"),
        ("that the other array may show", "a1: [8]u32)", "a1: [8]vartime u32)"),
    ],
    "choose": [
        ("the other one", "{ a2[v0] } else { a3[v0] }", "{ a3[v0] } else { a2[v0] }"),
        ("the one where the flag is 0", "u8(a1) == 1", "u8(a1) == 0"),
        ("always the first", "{ a3[v0] }", "{ a2[v0] }"),
        ("that the flag is 1", "u8(a1) <= 1", "u8(a1) == 1"),
        ("that the flag may show", "a1: u64,", "a1: vartime u64,"),
    ],
    "quarter_round": [
        ("another turn", ">>> 16", ">>> 15"),
        ("two words the other way round", "[v4, v7, v6, v5]", "[v4, v6, v7, v5]"),
        ("another word", "u32(v1 ^ v4)", "u32(v3 ^ v4)"),
        ("another element", "a0[3] ^ v0", "a0[2] ^ v0"),
        ("that the array may show", "(mut a0: [4]u32)", "(mut a0: [4]vartime u32)"),
    ],
}


def identity(name):
    with open(os.path.join(SAMPLES, name + ".acc"), encoding="utf-8") as f: return accord1.ident(f.read())


@unittest.skipUnless(os.path.isfile(os.path.join(HERE, ".lake", "build", "bin", "odeprove")) and os.path.isfile(RUST), "the prover (odeprove) or accord-verify-rust is not built here")
class Files(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built.built("accord-verify-lean")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.files = {}
        for name in FALSE:
            path = os.path.join(cls.tmp.name, name)
            res = ode_audit.pack_verified(os.path.join(SAMPLES, name + ".ode"), path, target="x86_64", stores=[SAMPLES], verifier="both")
            assert res["verdict"] == "shown", res["errors"]
            with open(path, "rb") as f: cls.files[name] = delivered.File.of(f.read())

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def says(self, file, cid, *words):
        """Of a file with these parts each verifier says this: words that its answer begins with, and others that are in it."""
        for name, said in ode_audit.ask(file.bytes(), cid, verifier="both").items():
            self.assertTrue(said["output"].startswith(words[0]) and all(w in said["output"] for w in words), f"{name}: {said['output']}")

    def about(self, name, restated):
        """The file `name`, with a proof about this contract instead of the restated one."""
        file = self.files[name]
        was = accord1.behind(file)
        head = f"restated {was.contract.decode().count(chr(10))}\n{was.contract.decode()}"
        proof = file.proof.decode()
        self.assertTrue(proof.startswith(head))
        return replace(file, proof=(f"restated {restated.count(chr(10))}\n{restated}" + proof[len(head):]).encode())

    def test_a_proof_about_something_else(self):
        for name, changes in FALSE.items():
            was = accord1.behind(self.files[name]).contract.decode()
            self.says(self.about(name, was), identity(name), "shown")
            for what, a, b in changes:
                with self.subTest(contract=name, says=what):
                    self.assertGreaterEqual(was.count(a), 1)
                    self.says(self.about(name, was.replace(a, b, 1)), identity(name), OTHER)
            for other in FALSE:
                if other != name:
                    with self.subTest(contract=name, says=other):
                        self.says(self.about(name, accord1.behind(self.files[other]).contract.decode()), identity(name), OTHER)

    def test_what_asks_less_of_the_caller_is_right(self):
        # (The proof does not hold then: it uses what was asked. But it is about a contract that says all that the chosen one says.)
        was = accord1.behind(self.files["choose"]).contract.decode()
        less = self.about("choose", was.replace("    requires u8(a1) <= 1\n", "", 1))
        for name, said in ode_audit.ask(less.bytes(), identity("choose"), verifier="both").items():
            self.assertTrue(said["output"].startswith("refused: ") and said["output"] != OTHER, f"{name}: {said['output']}")

    def test_another_contract_or_another_text(self):
        file, cid = self.files["find"], identity("find")
        self.says(file, identity("choose"), "refused: the contract in this file is " + cid)
        text = file.contract.decode()
        self.says(replace(file, contract=text.replace("ensures ( r <= len ( p0 ) )\n", "").encode()), cid, "refused: the contract in this file is ")
        self.says(replace(file, contract=(text + "\naccord 1\ndefinition\n= 1\n").encode()), cid, "shown")  # (one that it does not use)

    def test_a_definition_under_another_hash(self):
        file, cid = self.files["quarter_round"], identity("quarter_round")
        text = file.contract.decode()
        self.assertEqual(text.count(", 16 )"), 1)
        self.says(replace(file, contract=text.replace(", 16 )", ", 15 )").encode()), cid, "refused: ", "another hash")
        at = text.index("\n\naccord 1\ndefinition")
        self.says(replace(file, contract=(text[:at] + "\n").encode()), cid, "refused: ", "names nothing that came with the contract")

    def test_no_program_and_no_other_name(self):
        file, cid = self.files["find"], identity("find")
        for name in ("_start", "find"):
            self.says(replace(file, functions=(replace(file.functions[-1], name=name),)), cid, "refused: ")

    def test_one_bit_of_the_code(self):
        file, cid = self.files["find"], identity("find")
        code = file.functions[-1].code
        for i in range(0, 8 * len(code), 7):
            changed = bytearray(code); changed[i // 8] ^= 1 << i % 8
            self.says(replace(file, functions=(replace(file.functions[-1], code=bytes(changed)),)), cid, "refused: ")


if __name__ == "__main__":
    unittest.main()
