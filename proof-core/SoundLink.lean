import SoundTop
import SoundExec

/-! A runner proof is conditional on the contracts of its calls. A complete
library verdict and the bindings in the final world discharge that condition.
The proof uses function-relative instruction offsets, not the eventual entry
address. ELF extraction, relocation and decoding are separate obligations. -/
namespace Ode.SoundExec

open ExecVerify

/-- Replaying a proof of the same decoded code at a different load address
asks exactly the same questions. In particular the calls must still name
the same functions, and every instruction and branch must be present. -/
theorem sameRunner {defs : List Def} {features : List (String × List String)}
    {spec : ExecSpec} {calls : List (String × Contract)} {before after : Program} {ep : ExecProof}
    (same : after.code = before.code) :
    verifyExec defs features spec calls after ep = verifyExec defs features spec calls before ep := by
  unfold verifyExec
  rw [same]

/-- The recipient chooses the executable contract. The caller may have
been checked before any of the implementations existed. Each contract it
used must occur, under its exact binding, among the functions checked in
the delivered world. The library can contain other private functions. -/
theorem linkRunner
    {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {arm : Bool} {expected embedded : ByteArray} {defs extra : List Def} {spec : ExecSpec}
    {calls : List (String × Contract)} {before after : Program} {ep : ExecProof} {fs : List Fn}
    (parse : ExecRead.parseExecOcl arm expected = .ok (defs,spec))
    (order : expected == embedded) (closed : closedDefs defs spec.outExpr = true)
    (caller : verifyExec (defs ++ extra) features spec calls before ep = .ok ())
    (same : after.code = before.code)
    (supplied : ∀ c ∈ calls, ∃ f ∈ fs, (f.name, f.contract) = c)
    (place : Linked world fs) (library : verdictAll pieces (defs ++ extra) fs = none) :
    MeetsExec world pieces spec defs after := by
  apply verifyExecBytes_sound_closed parse order closed _ ((sameRunner same).trans caller)
  intro name c hc
  obtain ⟨f, mem, eq⟩ := supplied (name, c) hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨p, find, meet⟩ := verify_all_sound world pieces (defs ++ extra) fs place library f mem
  obtain ⟨q, atQ, _, fit⟩ := place f mem
  rw [find] at atQ
  cases atQ
  exact ⟨p, find, fit, meet⟩

end Ode.SoundExec
