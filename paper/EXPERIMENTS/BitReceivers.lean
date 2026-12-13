import BitDelivery
import BitPromise

/-! Reconsider the programs with two calls to the same operation. The common
argument asks just for identity on bits. For a full delivery, keep both
original supplier contracts, with all the arithmetic they entail. -/
namespace BitReceivers
open Ode BitClient
open BitPromise (Gives identity)
open BitDelivery (Leaf Possible matchesFiles physical slots twice)
open HelperDelivery (High Execution readJob confirm)
open Reduction (placedOK imageAt binds binds_iff)

variable {o : Order} {w : List Program} {p : Program} {b l r f : Fn}
  {name : String} {n : Nat} {t : State}

abbrev Bit (o : Order) (w : List Program) (name : String) :=
  Gives w o.arm name 2 identity

/-- Use the very same argument in every case. Whether the callee
actually supplies the premise is a separate question. -/
structure Ready (o : Order) (w : List Program) (name : String) (p : Program) (b : Fn) : Prop where
  high : High w
  found : findProgram w o.name = some p
  fit : p.fits
  other : ∀ g : Fn, g.code = b.code → ¬Trial o g
  close : Bit o w name → Service w o.arm p

theorem prepare (high : High w) (found : findProgram w o.name = some p)
    (two : b.code.filterMap (fun i => callTarget i.2) = [name,name]) (diff : o.first ≠ o.second)
    (entry : b.name = o.name) (spec : b.contract = echo o.arm) (link : Linked w [b])
    (onlyProof : f = { b with proof := f.proof })
    (ok : verdictFrom [] [] [(name, scalar o.arm 2 0 identity)] [f] = none) :
    Ready o w name p b := by
  obtain ⟨q, hit, code, fit⟩ := link b (List.mem_singleton_self _)
  rw [entry, found] at hit
  cases hit
  refine ⟨high, found, fit, fun _ same => BitPromise.different diff two same, ?_⟩
  intro gives
  have atF : Linked w [f] := by
    intro g mem
    cases List.mem_singleton.mp mem
    rw [onlyProof]
    exact ⟨p, by simpa only [entry] using found, code, fit⟩
  have claim : f.contract = echo o.arm := by rw [onlyProof]; exact spec
  obtain ⟨q, sel, service⟩ := BitPromise.client claim atF gives ok
  have id : f.name = o.name := by rw [onlyProof]; exact entry
  rw [id, found] at sel
  cases sel
  exact service

/-- A proof of the full service from the small promise. Neither the
sender nor a verdict on the whole delivery enters this implication. -/
theorem sufficient (ready : Ready o w o.second p b) (enough : 2 ≤ BitPromise.limit o.r)
    (leaf : Leaf o.second (read o.arm o.r) r) (link : Linked w [r]) :
    Bit o w o.second ∧ Service w o.arm p := by
  have gives := (BitPromise.supplies ready.high (leaf.provides link)).mpr enough
  exact ⟨gives, ready.close gives⟩

/-- Separate evidence, using the actual three contracts and the very
same world. Only the deductions of the caller may differ. -/
theorem evidenced (entry : b.name = o.name) (spec : b.contract = echo o.arm)
    (onlyProof : f = { b with proof := f.proof }) (link : Linked w [l,r,f])
    (proved : verdictAll [] [] [l,r,f] = none) : Possible w o.arm o.name := by
  refine ⟨[l,r,f], link, proved, f, by simp, ?_⟩
  rw [onlyProof]
  exact ⟨entry, spec⟩

/-- No proof search is needed to rule out either approach. -/
theorem impossible (ready : Ready o w name p b) (small : n < 2) (run : Execution w o.arm p n t)
    (bad : t.reg 0 ≠ n) :
    ¬Bit o w name ∧ ¬Meets w [] (echo o.arm) [] p ∧ ¬Possible w o.arm o.name := by
  have no := BitDelivery.excludes ready.found ready.high ready.fit small run bad
  exact ⟨fun h => no.1 (ready.close h).meets, no⟩

private def accepted (label : String) (o : Order) (w : List Program) (p : Program) (b : Fn)
    (_ : Ready o w o.second p b) (_ : Bit o w o.second ∧ Service w o.arm p)
    (_ : Possible w o.arm o.name) : IO Unit := IO.println s!"both {label}"

private def rejected (label : String) (o : Order) (w : List Program) (p : Program) (name : String)
    (_ : ¬Bit o w name ∧ ¬Meets w [] (echo o.arm) [] p ∧ ¬Possible w o.arm o.name) : IO Unit :=
  IO.println s!"neither {label}"

private def leaf (f : Fn) (name : String) (c : Contract) : IO (PLift (Leaf name c f)) := do
  let ⟨id⟩ ← confirm (f.name = name) "different supplier name"
  let ⟨claim⟩ ← confirm (f.contract = c) "different supplier promise"
  let ⟨ok⟩ ← confirm (verdictAll [] [] [f] = none) "supplier proof failed"
  return ⟨id, claim, ok⟩

private def trial (table : MachineTable) (folder arch : String) (o : Order) : IO Unit := do
  let dir := folder ++ o.label ++ "/"
  let old ← readJob table dir "echo.statement" "raw.proof" none
  let [l, r, original] := old.fns | throw (IO.userError "expected two suppliers")
  unless matchesFiles old l r original && (verdictAll [] [] old.fns).isNone &&
      decide (original.code.filterMap (fun i => callTarget i.2) = [o.first,o.second]) do
    throw (IO.userError "expected the earlier verified pair")
  let ⟨diff⟩ ← confirm (o.first ≠ o.second) "expected two names"
  let _ ← leaf l o.first (emit o.arm o.s)
  let ⟨right⟩ ← leaf r o.second (read o.arm o.r)
  for (side, target) in [("receiver", r), ("sender", l)] do
    let name := target.name
    let label := arch ++ "/" ++ o.label ++ "/" ++ side
    let st := side ++ ".statement"
    let control ← readJob table dir st "raw.proof" none
    let b := twice original name
    unless matchesFiles control l r b && (verdictAll [] [] control.fns).isSome do
      throw (IO.userError "different control or old proof succeeded")
    let job := physical control l r b
    unless placedOK job (slots o) do throw (IO.userError "different placement")
    let w := imageAt job (slots o)
    let high := HelperDelivery.above job (slots o)
    let ⟨code⟩ ← confirm (binds w [b] = true) "no caller at this name"
    let ⟨two⟩ ← confirm (b.code.filterMap (fun i => callTarget i.2) = [name,name]) "wrong calls"
    let ⟨entry⟩ ← confirm (b.name = o.name) "different entry name"
    let ⟨spec⟩ ← confirm (b.contract = echo o.arm) "different echo contract"
    match hit : findProgram w o.name with
    | none => throw (IO.userError "missing caller")
    | some p =>
      -- A conditional verdict only. The proof has one section for the caller.
      let short ← readJob table folder (o.label ++ "/" ++ st) "bit.proof" (some o.name)
      let [_, _, f] := short.fns | throw (IO.userError "missing caller for the bit argument")
      unless short.sections.size == 1 && short.pieces.isEmpty && short.defs.isEmpty do
        throw (IO.userError "expected just the bit argument")
      let ⟨same⟩ ← confirm (f = { b with proof := f.proof }) "different caller for bit argument"
      let ⟨ok⟩ ← confirm (verdictFrom [] [] [(name, scalar o.arm 2 0 identity)] [f] = none)
        "conditional argument failed"
      have ready := prepare high hit two diff entry spec ((binds_iff _ _).mp code) same ok
      let fuel := b.code.length + 2*target.code.length
      let runs ← BitDelivery.observe label o w p fuel high ready.fit hit
      if good : name = o.second ∧ 2 ≤ BitPromise.limit o.r then
        have useRight : Ready o w o.second p b := good.1 ▸ ready
        let ⟨provider⟩ ← confirm (binds w [r] = true) "different receiver"
        have service := sufficient useRight good.2 right ((binds_iff _ _).mp provider)
        let fresh ← readJob table dir st "full.proof" none
        let [_, _, g] := fresh.fns | throw (IO.userError "missing full evidence")
        unless matchesFiles fresh l r g do throw (IO.userError "different suppliers")
        let ⟨deductions⟩ ← confirm (g = { b with proof := g.proof }) "different program"
        let ⟨all⟩ ← confirm (binds w [l,r,g] = true) "not the control world"
        let ⟨proof⟩ ← confirm (verdictAll [] [] [l,r,g] = none) "full evidence failed"
        accepted label o w p b useRight service (evidenced entry spec deductions ((binds_iff _ _).mp all) proof)
      else if bad : runs.zero.reg 0 ≠ 0 then
        rejected label o w p name (impossible ready (by decide) runs.atZero bad)
      else if bad : runs.one.reg 0 ≠ 1 then
        rejected label o w p name (impossible ready (by decide) runs.atOne bad)
      else throw (IO.userError "expected a contrary return")

def replay (args : List String) : IO Unit := do
  let root :: syms := args | throw (IO.userError "expected a delivery folder and contract names")
  let ids ← names syms
  for (arm, arch, tab) in [(false, "x86_64", "../core/x86.tab"), (true, "arm64", "../arm64/arm64.tab")] do
    let table ← IO.ofExcept (readTable (← IO.FS.readFile tab))
    for s in choices do
      for r in choices do
        if fits s r then trial table (root ++ "/" ++ arch ++ "/") arch (order ids arm s r)

end BitReceivers

#print axioms BitReceivers.prepare
#print axioms BitReceivers.sufficient
#print axioms BitReceivers.evidenced
#print axioms BitReceivers.impossible
