import BitClient

/-! A consequence of a scalar service is itself an entry promise. Change
the domain and the result expression, keeping the machine profile: one
word in and one out, zero stack, no data pieces or definitions, and no
dependence of the trace on the input. -/

namespace BitPromise
open Ode BitClient
open ContractFirst (input)
open HelperDelivery (start High Execution)

variable {arm : Bool} {w : List Program} {p : Program} {s t : State}
  {n m x : Nat} {name : String} {e d : SExpr} {r : Choice}

abbrev AtWord (e : SExpr) (x y : Nat) :=
  Value [] [("a0", .int x)] e (.int y)

def Agree (n : Nat) (e d : SExpr) :=
  ∀ x, x < n → x < M64 → ∃ y, AtWord e x y ∧ AtWord d x y

abbrev Gives (w : List Program) (arm : Bool) (name : String) (m : Nat) (e : SExpr) :=
  Selected.Entry w [] [] name (scalar arm m 0 e)

private theorem pre : (scalar arm n 0 e).pre p s ↔
    s.rip = p.base ∧ (∀ k, s.reg k < M64) ∧ s.reg RSP + (if arm then 0 else 8) < M64 ∧
    p.fits ∧ input arm s < n ∧ s.reg RSP % (if arm then 16 else 8) = 0 := by
  have reg : (scalar arm n 0 e).regOf "a0" = some (if arm then 0 else 7) := by cases arm <;> rfl
  have regn : (scalar arm n 0 e).regions = [] := by cases arm <;> rfl
  have outs : (scalar arm n 0 e).outs = [] := by cases arm <;> rfl
  have fx : (scalar arm n 0 e).fixeds = [] := by cases arm <;> rfl
  have vs : (scalar arm n 0 e).valArrays = [] := by cases arm <;> rfl
  simp only [Contract.pre, Contract.tableAt, regn, outs, fx, vs]
  simp [Contract.slot, Contract.stackAt, scalar, input] at reg ⊢
  simp [reg]
  exact fun _ _ => Iff.rfl

private theorem widen (small : n ≤ m) (h : (scalar arm n 0 d).pre p s) :
    (scalar arm m 0 e).pre p s := by
  obtain ⟨pc, regs, top, fit, bound, align⟩ := pre.mp h
  exact pre.mpr ⟨pc, regs, top, fit, Nat.lt_of_lt_of_le bound small, align⟩

private theorem result (h : (scalar arm n 0 e).post [] s t) : AtWord e (input arm s) (t.reg 0) := by
  have value := h.2.2.2.2.1 _ rfl
  cases arm <;> exact value

private theorem convert (same : Agree n e d) (legal : (scalar arm n 0 d).pre p s)
    (h : (scalar arm m 0 e).post [] s t) : (scalar arm n 0 d).post [] s t := by
  obtain ⟨_, regs, _, _, bound, _⟩ := pre.mp legal
  obtain ⟨y, old, now⟩ := same (input arm s) bound (regs _)
  have eq : t.reg 0 = y := Int.ofNat_inj.mp (Val.int.inj ((result h).unique old))
  obtain ⟨pc, sp, saved, mem, _, small, _, vec, below, outs⟩ := h
  refine ⟨pc, sp, saved, mem, ?_, small, ?_, vec, below, outs⟩
  · intro a ha
    cases ha
    rw [← eq] at now
    cases arm <;> exact now
  · simp [scalar]

/-- Restrict the inputs and change the expression used to state the result.
The supplier's instructions and proof do not enter this implication. -/
theorem restrict (offers : Gives w arm name m e) (small : n ≤ m) (same : Agree n e d) :
    Gives w arm name n d := by
  obtain ⟨q, found, fit, guard, meets, quiet, _⟩ := offers
  refine ⟨q, found, fit, guard, ?_, ?_, by simp [scalar]⟩
  · intro s loaded clear legal
    have post := fun t => convert (m := m) (t := t) same legal
    cases arm <;> exact runsPlain_mono post (meets s loaded clear (widen small legal))
  · intro a b la ca pa lb cb pb sameTrace
    cases arm <;> exact quiet a b la ca (widen small pa) lb cb (widen small pb) sameTrace

private theorem available (high : High w) (fit : p.fits) (below : x < n) (word : x < M64) :
    let s := start arm p x
    Loaded [] s ∧ (scalar arm n 0 d).clear w [] s ∧ (scalar arm n 0 d).pre p s := by
  refine ⟨by simp [Loaded], ?_, pre.mpr ⟨rfl, ?_, ?_, fit, ?_, ?_⟩⟩
  · intro a h
    have above : 4096 ≤ a := by
      rcases h with data | ⟨q, mem, _, _, _, _⟩
      · simp [inPieces] at data
      · have := high q mem; omega
    have outs : (scalar arm n 0 d).outs = [] := by cases arm <;> rfl
    have room : (scalar arm n 0 d).stackAt (start arm p x) = 0 := rfl
    simp only [Contract.inFrame, Contract.inOut, room, outs]
    cases arm <;> simp [Contract.slot, start, scalar] <;> omega
  · intro r
    simp only [start, M64] at word ⊢
    repeat' first | split | omega
  · cases arm <;> exact (show 2048 < M64 by decide)
  · rwa [(HelperDelivery.site _ _ _).1]
  · rw [(HelperDelivery.site _ _ _).2.2.1]; cases arm <;> decide

/-- Here every argument in the intersection has a legal entry.
Both promises must describe the register at the same return. -/
theorem overlap (high : High w) (offers : Gives w arm name m e)
    (also : Gives w arm name n d) : Agree (min m n) e d := by
  obtain ⟨q, h, _, _, first, _⟩ := offers
  obtain ⟨p, hit, fit, _, second, _⟩ := also
  have : p = q := Option.some.inj (hit.symm.trans h)
  subst q
  intro x below word
  obtain ⟨loaded, clear, legal⟩ := available (d := d) (arm := arm) high fit below word
  obtain ⟨s, post, run⟩ := Reduction.returns (second _ loaded clear (widen (Nat.min_le_right m n) legal))
  have can : (scalar arm m 0 e).clear w [] (start arm p x) := by cases arm <;> exact clear
  obtain ⟨t, out, eq⟩ := runsPlain_endsP (first _ loaded can (widen (Nat.min_le_left m n) legal)) run
  have same := congrArg (fun u : State => u.reg 0) eq
  change s.reg 0 = t.reg 0 at same
  have arg := (HelperDelivery.site arm p x).1
  refine ⟨s.reg 0, ?_, ?_⟩
  · rw [same]; simpa only [arg] using result out
  · simpa only [arg] using result post

theorem smaller (high : High w) (offers : Gives w arm name m e) (small : n ≤ m) :
    Gives w arm name n d ↔ Agree n e d := by
  refine ⟨fun h => ?_, restrict offers small⟩
  simpa only [Nat.min_eq_right small] using overlap high offers h

abbrev identity : SExpr := .name "a0"

/-- At 1 a receiver sees a tagged zero. If it understands that tag,
it sends 0 back. Otherwise it fixes 1 but sends 1 back at 2. -/
def limit (r : Choice) : Nat := if flag r false then 1 else 2

private theorem atLimit (r : Choice) : AtWord (receiverExpr r) (limit r) (limit r - 1) := by
  cases r <;> exact ⟨4, rfl⟩

theorem identity_range (r : Choice) (n : Nat) : Agree n (receiverExpr r) identity ↔ n ≤ limit r := by
  constructor
  · intro same
    apply Nat.le_of_not_gt
    intro bigger
    obtain ⟨y, a, b⟩ := same (limit r) bigger (by cases r <;> decide)
    have id : AtWord identity (limit r) (limit r) := ⟨1, rfl⟩
    have eq : limit r - 1 = limit r :=
      Int.ofNat_inj.mp (Val.int.inj (((atLimit r).unique a).trans (b.unique id)))
    cases r <;> exact absurd eq (by decide)
  · intro enough x small _
    have lt := Nat.lt_of_lt_of_le small enough
    refine ⟨x, ?_, ⟨1, rfl⟩⟩
    cases r <;> simp [limit, flag] at lt
    all_goals
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> first | exact ⟨4, rfl⟩ | omega

/-- This describes every prefix on which the receiver supplies identity,
even if the proposed bound reaches beyond the receiver's own domain. -/
theorem supplies (high : High w) (offers : Selected.Entry w [] [] name (read arm r)) :
    Gives w arm name n identity ↔ n ≤ limit r := by
  have bound : limit r ≤ 2 := by cases r <;> decide
  constructor
  · intro other
    have := (identity_range r _).mp (overlap high offers other)
    omega
  · intro h
    exact (smaller high offers (by omega : n ≤ 4)).mpr ((identity_range r n).mpr h)

/-- Every implementation of the commission has a legal contrary return
at the first input outside that prefix. -/
theorem outside (high : High w) (offers : Selected.Entry w [] [] name (read arm r)) :
    ∃ p, findProgram w name = some p ∧
      let s := start arm p (limit r)
      Loaded [] s ∧ (read arm r).clear w [] s ∧ (read arm r).pre p s ∧
      ∃ t, Execution w arm p (limit r) t ∧ t.reg 0 = limit r - 1 := by
  obtain ⟨q, found, fit, _, meets, _⟩ := offers
  obtain ⟨load, clear, legal⟩ := available (d := receiverExpr r) (arm := arm) high fit
    (by cases r <;> decide : limit r < 4) (by cases r <;> decide)
  obtain ⟨t, post, run⟩ := Reduction.returns (meets _ load clear legal)
  have value := result post
  rw [(HelperDelivery.site _ _ _).1] at value
  refine ⟨q, found, load, clear, legal, t.plain, run, ?_⟩
  exact Int.ofNat_inj.mp (Val.int.inj (value.unique (atLimit r)))

/-- The caller works with a single promise, not the receiver formula,
and no promise at all from the sender. -/
theorem client {b : Fn} (spec : b.contract = echo arm) (link : Linked w [b])
    (offer : Gives w arm name 2 identity)
    (proof : verdictFrom [] [] [(name, scalar arm 2 0 identity)] [b] = none) :
    ∃ p, findProgram w b.name = some p ∧ Service w arm p := by
  have promised : ∀ k c, [(name, scalar arm 2 0 identity)].lookup k = some c →
      Selected.Entry w [] [] k c := by
    intro k c h
    rw [List.lookup_cons] at h
    split at h
    next eq =>
      have : k = name := by simpa using eq
      cases h
      rw [this]; exact offer
    next => cases h
  obtain ⟨p, hit, fit, _, ok, trace, _⟩ := Selected.provide promised link proof
    (List.mem_singleton_self b) (Selected.same _ _)
  rw [spec] at ok trace
  exact ⟨p, hit, fit, ok, trace⟩

/-- Proof items cannot restore two distinct calls. -/
theorem different {b f : Fn} {o : Order} (diff : o.first ≠ o.second)
    (twice : b.code.filterMap (fun i => callTarget i.2) = [name, name])
    (code : f.code = b.code) : ¬Trial o f := by
  intro original
  have calls := original.calls
  rw [code, twice] at calls
  simp at calls
  exact diff (calls.1.symm.trans calls.2)

end BitPromise

#print axioms BitPromise.restrict
#print axioms BitPromise.overlap
#print axioms BitPromise.smaller
#print axioms BitPromise.identity_range
#print axioms BitPromise.supplies
#print axioms BitPromise.outside
#print axioms BitPromise.client
#print axioms BitPromise.different
