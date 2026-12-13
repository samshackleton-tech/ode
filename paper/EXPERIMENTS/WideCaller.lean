import WideOrder
import LawCalls
import SessionProtocol

/-! A wider storage order for the very same caller instructions. The
caller does not know the operation bodies or what map the proof uses. -/
namespace WideCaller
open Ode SessionOrder LawOrder LawCalls OneAnswer
open WideOrder (width)

def context (arm : Bool) (d : Bodies) (f : Features) : Ctx :=
  { ctx d arm f with callees := roles arm width }

/-- A short expression for the prefix before the first call. The
kernel equality in middle, not this computation alone, checks it
against the actual instruction lookup, successors and proof cursor. -/
private def before (c : Ctx) : List (Nat × Instr) → Sym → V Sym
  | [], s => pure s
  | (_,i)::rest, s => do
    let [(t,_)] ← symNext c s i | refuse "not straight-line code"
    before c rest t

private def prefixSize (arm : Bool) := if arm then 4 else 3

private def lead (arm : Bool) := prefixSize arm + 1

private def resume (c : Ctx) (arm mark : Bool) (m : Nat) : V (List JoinEntry) := do
  let s ← before c (c.code.take (prefixSize arm)) (entrySym c)
  let k := start arm width
  let t ← symCall c s "start" k
  let u := { t with q := afterCallQ mark k (quietAtCall s k) none }
  explore c m true u [] [] [] u (if arm then 20 else 18)

private def flag (arm : Bool) := (localGoal arm).traceClean (initial (.name "a"))

/-- The unknown remaining budget keeps this equality local. Even a
mismatch at the cut need not compare two deep computations. -/
private theorem middle : ∀ (arm : Bool) (d : Bodies) (f : Features) (m : Nat),
    explore (context arm d f) (m + lead arm) true (entrySym (context arm d f)) [] [] []
      (entrySym (context arm d f)) 0 (Items.ofList []) =
      resume (context arm d f) arm (flag arm) m (Items.ofList []) := by
  intro arm; cases arm <;> kernel_refl

/-- Either value of the result mark lets verification continue. -/
private theorem finish : ∀ (arm mark : Bool) (d : Bodies) (f : Features),
    resume (context arm d f) arm mark (PATH - lead arm) (Items.ofList []) = .ok ([],Items.ofList []) := by
  intro arm mark; cases arm <;> cases mark <;> kernel_refl

/-- The header naming the client is sufficient for arbitrary bodies,
with the new range on the three operations. -/
theorem parametric (arm : Bool) (d : Bodies) (f : Features) :
    verdictFrom [] (dictionary d) (roles arm width) [client arm f] = none := by
  let c := context arm d f
  have go := (middle arm d f (PATH - lead arm)).trans (finish arm (flag arm) d f)
  rw [Nat.sub_add_cancel (by cases arm <;> decide : lead arm ≤ PATH)] at go
  have verified : verify c (Items.ofList []) = .ok ((), Items.ofList []) := by
    simp only [c, verify, bind, V.bind, go]; rfl
  have one : verdictOne c [] = none := by
    unfold verdictOne
    rw [verified]
    cases arm <;> rfl
  have pass : verdict c [] = none := by simp only [verdict,one]; rfl
  unfold verdictFrom
  simp only [client, c, context, ctx, localGoal, scalar, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte] at pass ⊢
  rw [pass]; rfl

variable {w : List Program} {d : Bodies} {arm : Bool} {f : Features}

theorem conditional (supply : Supplied w d arm width) (link : Linked w [client arm f]) :
    Selected.Entry w [] (dictionary d) "client" (localGoal arm) :=
  Selected.provide supply link (parametric arm d f) (List.mem_singleton_self _)
    (Selected.same _ _)

open SessionProtocol (argRegs plan)

theorem planned : ∀ (arm : Bool) (d : Bodies) (f : Features),
    CallDiary.rows (context arm d f) (argRegs arm) (code arm).length
      (entrySym (context arm d f)) 0 = some (plan arm) := by
  intro arm; cases arm <;> kernel_refl

open Ode.Arithmetic
open SessionMeaning (Inputs ra rb ready)
open SessionProtocol (schedule response)
open CallDiary (Turn Records Served)

variable {p : Program} {s t : State} {a b c : B} {log : List (Turn Nat)}

/-- Every call has the required service at its actual arguments. Its
result is passed on in full. No premise about the checksum is used. -/
theorem arguments (supply : Supplied w d arm width) (body : p.code = code arm)
    (clear : (order arm).clear w [] s) (pre : (order arm).pre p s)
    (inputs : Inputs arm s a b c) (seen : Records w p (argRegs arm) s.plain t log)
    (f : Features) :
    (∀ v ∈ log, Served w (context arm d f) (argRegs arm) v) ∧
      ∃ x y z, log = schedule a.toNat b.toNat c.toNat x y z (t.reg 0) := by
  let k := context arm d f
  have provides : CalleesMeet w k := by
    intro n j h
    obtain ⟨q,found,fit,_,meet,_⟩ := supply n j h
    exact ⟨q,found,fit,meet⟩
  have small : ra arm < k.nreg ∧ rb arm < k.nreg ∧ 2 < k.nreg := by
    rw [show k.nreg = if arm then 32 else 16 from rfl]
    cases arm <;> decide
  have readable : CallDiary.Readable k (argRegs arm) := by
    intro n r m
    have mem : r = ra arm ∨ r = rb arm := by unfold argRegs at m; split at m <;> simp_all
    rcases mem with rfl | rfl
    · exact ⟨small.1,by cases arm <;> constructor <;> decide⟩
    · exact ⟨small.2.1,by cases arm <;> constructor <;> decide⟩
  have apart : (localGoal arm).clear w [] s := by cases arm <;> exact clear
  have legal := (ready false arm p s).mpr ((ready true arm p s).mp pre)
  have loaded : Loaded [] s := by simp [Loaded]
  obtain ⟨valid,δ,entry,all,last⟩ :=
    CallDiary.actual body provides readable (planned arm d f) loaded apart legal seen
  refine ⟨valid,CallDiary.eval δ (response arm 1),CallDiary.eval δ (response arm 2),
    CallDiary.eval δ (response arm 3),?_⟩
  rw [all,last]
  simp only [schedule,List.map,CallDiary.values,CallDiary.eval,ev_var,
    entry _ small.1, entry _ small.2.1, entry _ small.2.2, Int.toNat_natCast,
    inputs.1,inputs.2.1,inputs.2.2]

end WideCaller

#print axioms WideCaller.parametric
#print axioms WideCaller.conditional
#print axioms WideCaller.planned
#print axioms WideCaller.arguments
