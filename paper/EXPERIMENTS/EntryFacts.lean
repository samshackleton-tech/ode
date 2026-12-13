import SoundTop

/-! A proof can say more than the return contract. Recover a fact
chosen by the recipient at the entry to a verified routine. The check
must use the original argument environment and run before instruction
zero. A fact anywhere in the proof is not enough. -/
namespace EntryFacts
open Ode

def present (checks : List Check) (wanted : SExpr) : Bool :=
  checks.any fun c => c.pc == 0 && c.names.isEmpty && c.frameVars.isEmpty &&
    decide (wanted ∈ c.facts)

variable {ctx : Ctx} {p : Program} {s : State} {e : SExpr} {items : Items}

/-- Trace steps can change the marks. They preserve the interpretation
of the symbolic state needed for the entry assertion. -/
private theorem cleared (E : Setting ctx p s) :
    ∀ n {x y : Sym} {xs ys : Items} {ρ : Nat → Int},
      symClears ctx 0 n x xs = .ok (y,ys) → Holds ctx s ρ x s → WF ctx x →
      Holds ctx s ρ y s ∧ WF ctx y
  | 0, _, _, _, _, _, pass, h, wf => by
    simp only [symClears] at pass
    cases V.pure_ok pass; exact ⟨h,wf⟩
  | n+1, _, _, _, _, _, pass, h, wf => by
    simp only [symClears] at pass
    obtain ⟨tag,_,_,rest⟩ := V.bind_ok pass
    cases tag with
    | none => cases V.pure_ok rest; exact ⟨h,wf⟩
    | some pair =>
      obtain ⟨r,expr⟩ := pair
      obtain ⟨_,_,step,tail⟩ := V.bind_ok rest
      obtain ⟨_,_,eq,_⟩ := symRevealReg_sound E step h wf
      rw [eq] at tail
      exact cleared E n tail (h.q _) (wf.q _)

private theorem checked (E : Setting ctx p s) {x : Sym} {ρ : Nat → Int} {r : Unit × Items}
    (ok : runChecks ctx 0 x items = .ok r) (h : Holds ctx s ρ x s) (wf : WF ctx x)
    (atZero : present ctx.checks e = true) : Asserts ctx.defs (ctx.contract.env s) e := by
  obtain ⟨c,member,yes⟩ := List.any_eq_true.mp atZero
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at yes
  obtain ⟨⟨⟨pc,names⟩,slots⟩,fact⟩ := yes
  unfold runChecks at ok
  obtain ⟨xs,_,step⟩ := each_mem ok c (List.mem_filter.mpr ⟨member,beq_iff_eq.mpr pc⟩)
  unfold runCheck at step
  split at step
  · exact (refuse_ok step).elim
  obtain ⟨_,_,done,_⟩ := V.bind_ok step
  have env : checkEnv ctx c x = symEnv ctx.contract := by simp [checkEnv,localEnv,names,slots]
  rw [env] at done
  obtain ⟨ρ',advanced,all⟩ := establish_all E _ _ done h wf
    ((symEnv_bounded ctx.contract).mono wf.regs) (symEnv_valid ctx s ρ ctx.contract)
  rw [semEnv_symEnv ctx s ρ' advanced.holds.entry] at all
  exact all e fact

private theorem first (E : Setting ctx p s) {n : Nat} {r : List JoinEntry × Items}
    (pass : explore ctx (n+1) true (entrySym ctx) [] [] [] (entrySym ctx) 0 items = .ok r)
    (atZero : present ctx.checks e = true) : Asserts ctx.defs (ctx.contract.env s) e := by
  cases found : ctx.code.lookup 0 <;> simp only [explore,found] at pass
  · exact (refuse_ok pass).elim
  obtain ⟨x,_,lead,rest⟩ := V.bind_ok pass
  obtain ⟨_,_,ok,_⟩ := V.bind_ok rest
  obtain ⟨ρ,h,wf⟩ := entry_holds E
  obtain ⟨h',wf'⟩ := cleared E CLEARS lead h wf
  exact checked E ok h' wf' atZero

variable {proof : List Item} {world : List Program}

/-- A verdict for a single routine suffices. There is no assumption
about the services owed at other names, or the result of a call. -/
theorem before (ok : verdict ctx proof = none) (atZero : present ctx.checks e = true)
    (body : p.code = ctx.code) (loaded : Loaded ctx.pieces s)
    (clear : ctx.contract.clear world ctx.pieces s) (pre : ctx.contract.pre p s) :
    Asserts ctx.defs (ctx.contract.env s) e := by
  let s' : State := { s with marks := {} }
  have quiet : ctx.contract.quietAt s' := by
    refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    unfold Contract.backQuiet; split
    · rfl
    · intro _ _; rfl
  have E : Setting ctx p s' :=
    ⟨body, pre, quiet, loaded, fun _ _ _ _ _ => rfl,
      fun a ha => ⟨(clear a (Or.inl ha)).1, (clear a (Or.inl ha)).2.1⟩⟩
  have pass : verdictOne ctx proof = none := by
    unfold verdict at ok
    split at ok
    · contradiction
    · assumption
  obtain ⟨_,_,_,_,verified⟩ := verdictOne_ok pass
  unfold verify at verified
  obtain ⟨_,_,start,_⟩ := V.bind_ok verified
  have fact := first (n := PATH - 1) E start atZero
  have same : ctx.contract.env s' = ctx.contract.env s := envIn_with_marks ctx.contract s {} _ _
  rw [same] at fact
  exact fact

/-- The same conclusion from the actual ordered replay. Use the
context of the function where the recipient demands the assertion. -/
theorem extract {pieces : List Piece} {defs : List Def} {done : List (String × Contract)}
    {fs : List Fn} {f : Fn} (ok : verdictFrom pieces defs done fs = none) (mem : f ∈ fs)
    (atZero : present f.checks e = true) (body : p.code = f.code)
    (loaded : Loaded pieces s) (clear : f.contract.clear world pieces s)
    (legal : f.contract.pre p s) : Asserts defs (f.contract.env s) e := by
  induction fs generalizing done with
  | nil => cases mem
  | cons g gs ih =>
    simp only [verdictFrom] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    next head =>
      rcases List.mem_cons.mp mem with rfl | later
      · exact before head atZero body loaded clear legal
      · exact ih ok later

end EntryFacts

#print axioms EntryFacts.before
#print axioms EntryFacts.extract
