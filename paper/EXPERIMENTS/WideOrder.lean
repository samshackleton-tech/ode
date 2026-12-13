import LawOrder

/-! Fix the storage range for the new caller. Keep the byte bounds
on inputs, readout and the external result. The proof can give a map by
writing the same positive divisor in the three places that use it. -/
namespace WideOrder
open Ode SessionOrder

abbrev width := 65536

def project (k : Nat) (z : SExpr) := SExpr.bin "%" z (.num k)

private def kept (k : Nat) (z : SExpr) := SExpr.bin "==" (project k z) z

def fixStart (k : Nat) := kept k (initial (.name "x"))

def next (k : Nat) := absorb (project k (.name "s")) (.name "b")

def readFeed (k : Nat) := SExpr.bin "==" (answer (next k))
  (.bin "^" (answer (project k (.name "s"))) (.name "b"))

def fixFeed (k : Nat) := kept k (next k)

def requiresMap (n k : Nat) (a b : Fn) : Bool :=
  decide (0 < k ∧ k ≤ n) && EntryFacts.present a.checks LawOrder.startLaw &&
  EntryFacts.present a.checks (fixStart k) && EntryFacts.present b.checks (readFeed k) &&
  EntryFacts.present b.checks (fixFeed k)

private def offered : SExpr → Option Nat
  | .bin "==" (.bin "%" _ (.num k)) _ => some k.toNat
  | _ => none

/-- Look only at literals already in the evidence. There need not
be a unique map. One choice must meet all four demands. -/
def present (n : Nat) (a b : Fn) : Bool :=
  a.checks.any fun c => c.facts.any fun e =>
    match offered e with
    | some k => requiresMap n k a b
    | none => false

theorem common (n : Nat) (a b : Fn) : present n a b = true ↔ ∃ k, requiresMap n k a b = true := by
  constructor
  · intro h
    obtain ⟨c,_,inC⟩ := List.any_eq_true.mp h
    obtain ⟨e,_,ok⟩ := List.any_eq_true.mp inC
    split at ok
    · exact ⟨_,ok⟩
    · contradiction
  · rintro ⟨k,h⟩
    have facts := h
    simp only [requiresMap, Bool.and_eq_true] at facts
    obtain ⟨c,member,taken⟩ := List.any_eq_true.mp facts.1.1.2
    rw [Bool.and_eq_true] at taken
    refine List.any_eq_true.mpr ⟨c,member,List.any_eq_true.mpr ⟨fixStart k, of_decide_eq_true taken.2,?_⟩⟩
    change requiresMap n k a b = true
    exact h

end WideOrder

#print axioms WideOrder.common
