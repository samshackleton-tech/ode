import SoundTop

/-! Carry the actual execution of a called program into the proof of
its continuation. Knowing the numerical postcondition alone does not
identify the trace of a call. -/
namespace CallRuns
open Ode

variable {w : List Program} {p q : Program} {perm inner : Perm}
  {s t : State} {Q R : State → Prop} {i : Instr}

/-- Strengthen a functional run with a witness that the result can
actually occur. The inner and outer executions share one return state. -/
theorem actual (h : RunsPlain w perm p Q s) :
    RunsPlain w perm p (fun t => Q t ∧ EndsP w p s.plain t.plain) s := by
  induction h with
  | step perm p Q s i hf safe _ ret ih =>
    refine RunsPlain.step _ _ _ _ i hf safe ?_ ?_
    · intro u a did
      apply runsPlain_mono _ (ih u a did)
      rintro t ⟨ok, rest⟩
      exact ⟨ok, .step p _ i u a.plain _ hf (by rw [exec_plain, exec_all did]; rfl) rest⟩
    · intro u t did
      exact ⟨ret u t did, .ret p _ i u _ hf (by rw [exec_plain, exec_all did]; rfl)⟩
  | call perm p Q s i name q inner R kept hf call found slot rd wr _ saved _ inside after =>
    refine RunsPlain.call perm p _ s i name q inner _ kept hf call found slot rd wr inside
      (fun a h => saved a h.1) ?_
    rintro a ⟨ha, run⟩
    apply runsPlain_mono _ (after a ha)
    rintro t ⟨ok, rest⟩
    rw [← afterCallP_plain] at run
    exact ⟨ok, .call p _ i name q a.plain _ hf call found run rest⟩
  | tail perm p Q s i name q inner hf call found rd wr _ ih =>
    apply RunsPlain.tail perm p _ s i name q inner hf call found rd wr
    apply runsPlain_mono _ ih
    rintro t ⟨ok, run⟩
    exact ⟨ok, .tail p _ i name q _ hf call found run⟩

/-- Only the final state without marks is of interest to the client. -/
abbrev Run (w : List Program) (perm : Perm) (p : Program) (Q : State → Prop) (s : State) :=
  RunsPlain w perm p (fun t => Q t.plain) s

theorem characterize : Run w perm p Q s ↔
    RunsPlain w perm p (fun _ => True) s ∧ (∀ t, EndsP w p s.plain t → Q t) := by
  constructor
  · intro h
    refine ⟨runsPlain_mono (fun _ _ => trivial) h, ?_⟩
    intro t run
    obtain ⟨_, ok, rfl⟩ := runsPlain_endsP h run
    exact ok
  · rintro ⟨h, all⟩
    apply runsPlain_mono _ (actual h)
    rintro t ⟨_, occurred⟩
    exact all t.plain occurred

theorem same (h : Run w perm p Q s) (eq : s.plain = t.plain) : Run w perm p Q t :=
  runsPlain_of_plain (fun _ _ e ok => e ▸ ok) h t eq

theorem instruction (fetch : p.fetch s.rip = some i)
    (each : ∀ u, ∃ o, execP perm p i u s.plain = some o ∧
      match o with
      | .next a => Run w perm p Q a
      | .returned t => Q t) : Run w perm p Q s := by
  apply RunsPlain.step _ _ _ _ i fetch
  · intro u did
    obtain ⟨_, e, _⟩ := each u
    rw [exec_plain, did] at e
    cases e
  · intro u a did
    obtain ⟨_, e, more⟩ := each u
    rw [exec_plain, did, Option.map_some] at e
    cases e
    exact same (s := a.plain) more rfl
  · intro u t did
    obtain ⟨_, e, ended⟩ := each u
    rw [exec_plain, did, Option.map_some] at e
    cases e
    exact ended

theorem invoke {name : String} (fetch : p.fetch s.rip = some i)
    (site : callTarget i = some name) (found : findProgram w name = some q)
    (slot : callLink i = none → 8 ≤ s.reg RSP ∧ allowed perm.write (s.reg RSP - 8) 8 = true)
    (rd : ∀ a, inner.read a = true → perm.read a = true)
    (wr : ∀ a, inner.write a = true → perm.write a = true)
    (run : RunsPlain w inner q R (afterCall p q i s))
    (saved : ∀ r, R r → ∀ k ∈ keptAt i, r.reg k = s.reg k)
    (resume : ∀ r, R r → EndsP w q (afterCall p q i s).plain r.plain → Run w perm p Q r) :
    Run w perm p Q s := by
  refine RunsPlain.call perm p _ s i name q inner _ (keptAt i) fetch site found slot rd wr
    (actual run) (fun r h => saved r h.1) ?_
  rintro r ⟨ok, h⟩
  exact same (resume r ok h) rfl

/-- The instructions reached by advancing to each row's next address. -/
def Has (p : Program) : Nat → List Instr → Prop
  | _, [] => True
  | a, i :: rest => p.fetch a = some i ∧ Has p (p.base + i.next) rest

/-- One choice function per instruction, one choice per statement. -/
abbrev Choices := Nat → Nat → Nat

def put (u : Nat → Nat) (us : Choices) : Choices
  | 0 => u
  | j+1 => us j

def advance (p : Program) (perm : Perm) (i : Instr) (s : State) (u : Nat → Nat) : Option State :=
  match execP perm p i u s.plain with
  | some (.next t) => if t.rip = p.base + i.next then some t else none
  | _ => none

def line (p : Program) (perm : Perm) : List Instr → State → Choices → Option State
  | [], s, _ => some s
  | i :: rest, s, us => (advance p perm i s (us 0)).bind fun t =>
      line p perm rest t (fun j => us (j+1))

/-- A proof about a consecutive list of instructions is enough for every
way the machine may run those instructions. No fixed choice is assumed. -/
theorem segment {rows : List Instr} (code : Has p s.rip rows)
    (all : ∀ us, ∃ t, line p perm rows s us = some t ∧ Run w perm p Q t) :
    Run w perm p Q s := by
  induction rows generalizing s with
  | nil =>
    obtain ⟨t, done, run⟩ := all (fun _ _ => 0)
    cases Option.some.inj done
    exact run
  | cons i rest ih =>
    apply instruction (i := i) code.1
    intro u
    have any (us : Choices) := all (put u us)
    obtain ⟨_, path, _⟩ := any (fun _ _ => 0)
    simp only [line, put] at path
    obtain ⟨t, step, _⟩ := Option.bind_eq_some_iff.mp path
    have ok : execP perm p i u s.plain = some (.next t) ∧ t.rip = p.base + i.next := by
      unfold advance at step
      split at step
      next v did =>
        split at step
        · cases step; exact ⟨did, by assumption⟩
        · cases step
      next => cases step
    refine ⟨.next t, ok.1, ih (by rw [ok.2]; exact code.2) ?_⟩
    intro us
    simpa only [line, put, step, Option.bind_some] using any us

end CallRuns

#print axioms CallRuns.actual
#print axioms CallRuns.characterize
#print axioms CallRuns.instruction
#print axioms CallRuns.invoke
#print axioms CallRuns.segment
