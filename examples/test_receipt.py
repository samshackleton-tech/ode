"""What `receipt.py` refuses, tried on a contract that anybody understands: the function returns 42.

    python3 examples/test_receipt.py

Build both verifiers and `Receipt` first. A receipt has to be about the contract that was chosen, and to rest on nothing but Lean itself: neither on an axiom
of its own nor on a gap, nor on what the kernel of Lean has not seen, not even in a file that it imports.
"""
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "lang"), str(HERE)]
import ode_audit
import receipt

ANSWER = """\
extern "C" fn answer(x: vartime u64 in 0..100) -> vartime u64
    ensures result == 42
    stack(0)
{
    return 42
}
"""

MEANING = """\
import Receipt
namespace Answer
open Ode

def order (arm : Bool) : Contract :=
  { arm64 := arm, args := [("a0", .number)], returns := some (.num 42), bounds := [("a0", 100)], stack := 0 }

theorem says {arm : Bool} {defs : List Def} {s s' : State} (post : (order arm).post defs s s') : s'.reg 0 = 42 :=
  Int.ofNat.inj (Val.int.inj ((post.2.2.2.2.1 (.num 42) rfl).unique (Value.num (by decide))))

def receive := Receipt.function order (fun _ => true) (fun _ _ s' => s'.reg 0 = 42) fun _ _ post => says post

end Answer
receipts Answer.receive
"""

# A false theorem that Lean does not show to its kernel. `#print axioms` says that it rests on none.
UNSEEN = """\
set_option debug.skipKernelTC true in
open Lean Elab Command in
run_cmd liftCoreM do addDecl (.thmDecl { name := `Answer.mine, levelParams := [], type := .forallE `p (.sort .zero) (.bvar 0) .default, value := .lam `p (.sort .zero) (.const ``True.intro []) .default })
"""


class Receipts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="receipt_")))
        (cls.tmp / "answer.ode").write_text(ANSWER)
        cls.objects = []
        for arch in ("x86_64", "arm64"):
            cls.objects.append(cls.tmp / f"answer.{arch}.o")
            made = ode_audit.pack_verified(str(cls.tmp / "answer.ode"), str(cls.objects[-1]), target=arch, c_abi=True, verifier="both")
            assert made["verdict"] == "shown", made
            cls.cid = made["contract_b32"]

    def lean(self, name, text):
        (self.tmp / f"{name}.lean").write_text(text)
        return self.tmp / f"{name}.lean"

    def test_a_good_one(self):
        source = self.lean("Good", MEANING)
        self.assertEqual([r["means"] for r in receipt.receive(source, self.cid, *self.objects)], [["Answer.receive"]] * 2)
        self.assertEqual(receipt.controls(source, self.objects[0].read_bytes()), 4)         # the stack, the limit of x, a feature, the trace

    def test_another_contract(self):
        with self.assertRaisesRegex(ValueError, "Answer.receive: another order"):
            receipt.receive(self.lean("Other", MEANING.replace('("a0", 100)', '("a0", 99)')), self.cid, *self.objects)
        with self.assertRaisesRegex(ValueError, "the contract in this file is"):
            receipt.receive(self.lean("Good", MEANING), "a" * 52, *self.objects)

    def test_what_it_rests_on(self):
        proof = "\n  " + MEANING.split(" :=\n  Int.ofNat")[1].split("\n")[0].join(["Int.ofNat", ""])
        self.assertIn(proof, MEANING)
        for what, text, message in (
                ("Axiom", MEANING.replace("theorem says", "axiom mine : ∀ p : Prop, p\ntheorem says").replace(proof, " mine _"), "rests on Answer.mine"),
                ("Gap", MEANING.replace(proof, " sorry"), "uses `sorry`"),
                ("Wrong", MEANING.replace("s'.reg 0 = 42", "s'.reg 0 = 41"), r"Wrong.lean:9:\d+: error"),
                ("Unseen", MEANING.replace("import Receipt\n", "import Receipt\nimport Lean\n").replace("theorem says", UNSEEN + "theorem says").replace(proof, " mine _"), "leanchecker found a problem"),
                ("Silent", MEANING.replace("receipts Answer.receive\n", ""), "Silent.lean")):
            with self.subTest(what), self.assertRaisesRegex(RuntimeError, message):
                receipt.receive(self.lean(what, text), self.cid, self.objects[0])

    def test_what_it_imports(self):
        for what, text, message in (("Lemma", "theorem lemma_ : True := by sorry\n", "Lemma.lean"), ("Ground", "axiom ground : ∀ p : Prop, p\n", "rests on ground")):
            self.lean(what, text)
            use = MEANING.replace("import Receipt\n", f"import Receipt\nimport {what}\n")
            if what == "Ground": use = use.replace("fun _ _ post => says post", "fun _ _ _ => ground _")
            with self.subTest(what), self.assertRaisesRegex(RuntimeError, message):
                receipt.receive(self.lean("Uses" + what, use), self.cid, self.objects[0])


if __name__ == "__main__":
    unittest.main()
