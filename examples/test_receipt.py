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
import ode_canon
import receipt

ANSWER = """\
extern "C" fn answer(x: vartime u64 in 0..100) -> vartime u64
    ensures result == 42
    stack(0)
{
    return 42
}
"""

PROOF = "Receipt.returns post rfl (InLean.Is.of_value fun _ => InLean.num_ rfl)"
MEANING = f"""\
import Receipt
import InLean
namespace Answer
open Ode

definitions_of (include_str "answer.acc")

theorem says {{arm : Bool}} {{s s' : State}} (post : (order arm).post text s s') : s'.reg 0 = 42 :=
  {PROOF}

def receive := Receipt.function order text (fun _ _ s' => s'.reg 0 = 42) fun _ post => says post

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
        text = ode_canon.canonicalize_file(str(cls.tmp / "answer.ode"), contract_name="answer")["canonical"]
        for name, limit in (("answer", "0..100"), ("other", "0..99")): (cls.tmp / f"{name}.acc").write_text(text.replace("0..100", limit))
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
            receipt.receive(self.lean("Other", MEANING.replace("answer.acc", "other.acc")), self.cid, *self.objects)
        with self.assertRaisesRegex(ValueError, "the contract in this file is"):
            receipt.receive(self.lean("Good", MEANING), "a" * 52, *self.objects)

    def test_what_it_rests_on(self):
        for what, text, message in (
                ("Axiom", MEANING.replace("theorem says", "axiom mine : ∀ p : Prop, p\ntheorem says").replace(PROOF, "mine _"), "rests on Answer.mine"),
                ("Gap", MEANING.replace(PROOF, "sorry"), "uses `sorry`"),
                ("Wrong", MEANING.replace("s'.reg 0 = 42", "s'.reg 0 = 41"), r"Wrong.lean:\d+:\d+: error"),
                ("Unseen", MEANING.replace("theorem says", UNSEEN + "theorem says").replace(PROOF, "mine _"), "leanchecker found a problem"),
                ("Silent", MEANING.replace("receipts Answer.receive\n", ""), "Silent.lean")):
            with self.subTest(what), self.assertRaisesRegex(RuntimeError, message):
                receipt.receive(self.lean(what, text), self.cid, self.objects[0])

    def test_what_it_imports(self):
        for what, text, message in (("Lemma", "theorem lemma_ : True := by sorry\n", "Lemma.lean"), ("Ground", "axiom ground : ∀ p : Prop, p\n", "rests on ground")):
            self.lean(what, text)
            use = MEANING.replace("import Receipt\n", f"import Receipt\nimport {what}\n")
            if what == "Ground": use = use.replace("fun _ post => says post", "fun _ _ => ground _")
            with self.subTest(what), self.assertRaisesRegex(RuntimeError, message):
                receipt.receive(self.lean("Uses" + what, use), self.cid, self.objects[0])


if __name__ == "__main__":
    unittest.main()
