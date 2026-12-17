import AccordDouble

/-! Prove each premise of the schedule theorem from the decoded
equations. The two schedules now have the same mathematical result
on every legal call. -/
namespace AccordBlake
open Ode AccordTree

abbrev Shape (ds : List Def) (wide : Bool) := BaseShape ds wide ∧ (wide = true → Layout ds)

theorem partsOfPlain {ds : List Def} {wide : Bool} {data : List Nat}
    (shape : Shape ds wide) (bytes : Bytes data) (legal : data.length < 2^64) :
    Parts ds wide data (operations data) CV.value where
  small := shortValue shape.1 bytes
  leaf p n r fits _ := leafValue shape.1.2.1 bytes legal fits r
  merge a b r := mergeValue shape.1.2.1.1 a b (rootFlag r + 4) (by cases r <;> decide)
  group h := groupPart (shape.2 h) bytes legal
  double h := doublePart (shape.2 h) bytes legal

def Stores (arm : Bool) (initial final : State) (out : List Nat) : Prop :=
  out.length = 32 ∧ ∀ i (ok : i < out.length),
    (final.mem (initial.reg (if arm then 0 else 7) + i)).val = out[i]

private theorem outputValue {arm : Bool} {initial final : State} {cv : CV}
    (written : Written arm initial final cv.value) : Stores arm initial final (serialize cv) := by
  obtain ⟨ws,bs,same,_,repr,count,wrote⟩ := written
  have words := congrArg (List.map number) (Val.list.inj same)
  simp [List.map_map,Function.comp_def,number] at words
  subst ws
  have packed : (serialize cv).map (fun n : Nat => Val.int n) = wordBytes cv.words := rfl
  have bytes := congrArg (List.map number) (repr.trans packed.symm)
  simp [List.map_map,Function.comp_def,number] at bytes
  subst bs
  exact ⟨count,wrote⟩

/-- All legal inputs at all placements implementing the decoded job.
The result is the mathematical hash, not a condition on other equations. -/
def Computes (job : Job) (name : String) (arm wide : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (order arm wide).clear world job.pieces initial →
      (order arm wide).pre pr initial →
      RunsPlain world ((order arm wide).perm job.pieces initial) pr (fun final =>
        (order arm wide).post job.defs initial final ∧
        Stores arm initial final (digest (source arm initial))) initial

theorem computes {job : Job} {name : String} {arm wide : Bool} (shape : Shape job.defs wide)
    (checked : Scheduled job name arm wide) : Computes job name arm wide := by
  intro world link
  obtain ⟨pr,find,run⟩ := checked world link
  refine ⟨pr,find,?_⟩
  intro initial loaded clear pre
  have bytes : Bytes (source arm initial) := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact Fin.isLt _
  have size : (source arm initial).length = initial.reg 2 := by simp [source]
  have bounded : (source arm initial).length < 2^64 := by rw [size]; exact pre.2.1 2
  apply runsPlain_mono _ (run initial loaded clear pre)
  intro final result
  have matchBytes := result.2 CV _ _ (partsOfPlain shape bytes bounded)
  refine ⟨result.1,?_⟩
  unfold digest
  rw [size]
  exact outputValue matchBytes

#print axioms partsOfPlain
#print axioms computes
end AccordBlake
