import Plain

/-! Find the first direct call in a plain execution. No event is added
to the trace: these are statements about the existing transitions. -/
namespace FirstCall
open Ode

variable {w : List Program} {p q : Program} {s t v : State} {i : Instr}
  {dep name : String} {goal : State → Instr → Prop} {k n : Nat}

/-- Every assignment to the fields an instruction leaves free reaches the
call after exactly k ordinary steps. The goal can inspect the entry state
of the called program using afterCallP. -/
def Forces (p : Program) (dep : String) (goal : State → Instr → Prop) : Nat → State → Prop
  | 0, s => ∃ i, p.fetch s.rip = some i ∧ callTarget i = some dep ∧ goal s i
  | k+1, s => ∃ i, p.fetch s.rip = some i ∧ callTarget i = none ∧ tailTarget i = none ∧
      ∀ u, ∃ v, execP Perm.all p i u s = some (.next v) ∧ Forces p dep goal k v

/-- One particular sequence of steps with no intervening call or return. -/
def Steps (p : Program) : Nat → State → State → Prop
  | 0, s, t => s = t
  | n+1, s, t => ∃ i u v, p.fetch s.rip = some i ∧ callTarget i = none ∧ tailTarget i = none ∧
      execP Perm.all p i u s = some (.next v) ∧ Steps p n v t

theorem only (plan : Forces p dep goal k s) (steps : Steps p n s v)
    (fetch : p.fetch v.rip = some i) (call : callTarget i = some name) :
    n = k ∧ name = dep ∧ goal v i := by
  induction k generalizing n s with
  | zero =>
    obtain ⟨j, hf, hc, seen⟩ := plan
    cases n with
    | zero =>
      have eq : s = v := steps
      rw [eq, fetch] at hf
      cases hf
      exact ⟨rfl, Option.some.inj (call.symm.trans hc), eq ▸ seen⟩
    | succ n =>
      obtain ⟨_, _, _, hit, no, _⟩ := steps
      rw [hf] at hit; cases hit; rw [hc] at no; cases no
  | succ k ih =>
    obtain ⟨j, hf, hc, _, go⟩ := plan
    cases n with
    | zero =>
      have eq : s = v := steps
      rw [eq, fetch] at hf; cases hf; rw [call] at hc; cases hc
    | succ n =>
      obtain ⟨_, u, a, hit, _, _, ran, rest⟩ := steps
      rw [hf] at hit; cases hit
      obtain ⟨_, step, more⟩ := go u
      rw [ran] at step; cases step
      exact ⟨congrArg Nat.succ (ih more rest).1, (ih more rest).2⟩

private theorem notStep (call : callTarget i = some dep) (u : Nat → Nat) :
    execP Perm.all p i u s = none := by
  unfold callTarget at call
  split at call
  next _ h => simp [execP, h, execAllP, execStmt]
  next _ _ h => simp [execP, h, execAllP, execStmt]
  next => cases call

/-- A complete execution actually enters q. Its final state comes from
the caller continuing from the supplier's very return state. -/
theorem entered (plan : Forces p dep goal k s) (target : findProgram w dep = some q)
    (done : EndsP w p s t) :
    ∃ a i r, Steps p k s a ∧ p.fetch a.rip = some i ∧ callTarget i = some dep ∧ goal a i ∧
      EndsP w q (afterCallP p q i a) r ∧ EndsP w p r t := by
  induction k generalizing s with
  | zero =>
    obtain ⟨j, hf, hc, seen⟩ := plan
    cases done with
    | ret _ _ _ u _ hit run | step _ _ _ u _ _ hit run _ =>
      rw [hf] at hit; cases hit
      rw [notStep hc] at run; cases run
    | call _ _ _ _ _ r _ hit call found inside rest =>
      rw [hf] at hit; cases hit
      rw [hc] at call; cases call
      rw [target] at found; cases found
      exact ⟨s, j, r, rfl, hf, hc, seen, inside, rest⟩
    | tail _ _ _ _ _ _ hit tail _ _ =>
      rw [hf] at hit; cases hit
      rw [tailTarget_not_call tail] at hc; cases hc
  | succ k ih =>
    obtain ⟨j, hf, hc, ht, go⟩ := plan
    cases done with
    | ret _ _ _ u _ hit run =>
      rw [hf] at hit; cases hit
      obtain ⟨_, step, _⟩ := go u
      rw [step] at run; cases run
    | step _ _ _ u _ _ hit run rest =>
      rw [hf] at hit; cases hit
      obtain ⟨_, step, more⟩ := go u
      rw [run] at step; cases step
      obtain ⟨b, i, r, after, tail⟩ := ih more rest
      exact ⟨b, i, r, ⟨j, u, _, hf, hc, ht, run, after⟩, tail⟩
    | call _ _ _ _ _ _ _ hit call _ _ _ =>
      rw [hf] at hit; cases hit; rw [hc] at call; cases call
    | tail _ _ _ _ _ _ hit tail _ _ =>
      rw [hf] at hit; cases hit; rw [ht] at tail; cases tail

/-- Conversely, attach the two runs to the steps before the call. -/
theorem complete {r : State} (steps : Steps p k s v) (fetch : p.fetch v.rip = some i)
    (call : callTarget i = some dep) (target : findProgram w dep = some q)
    (inside : EndsP w q (afterCallP p q i v) r) (rest : EndsP w p r t) : EndsP w p s t := by
  induction k generalizing s with
  | zero =>
    have eq : s = v := steps
    exact eq.symm ▸ EndsP.call p v i dep q r t fetch call target inside rest
  | succ k ih =>
    obtain ⟨j, u, a, hit, _, _, next, later⟩ := steps
    exact .step p s j u a t hit next (ih later)

end FirstCall

#print axioms FirstCall.only
#print axioms FirstCall.entered
#print axioms FirstCall.complete
