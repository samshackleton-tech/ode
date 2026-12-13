import DelayClosed

/-! Apply single deletion and exhaustive restriction independently.
The small examples use mathematical instruction descriptions only. -/

namespace ImportTrials
open Ode FuturePieces LeastImports

private def base : Contract := { args := [("a0", .number)], returns := none, stack := 0 }

private def jump (name : String) (next : Nat) : Instr :=
  ⟨[.jump (.name "I") none], [("I", name)], next, none⟩

private def caller : Ctx :=
  let cmp := { DelayCode.cmp false with bind := [("I","0x40"),("D","rdi")], next := 4 }
  let branch : Instr := ⟨[.jump (.name "I") (some ("cf",true))], [("I","11")], 6, none⟩
  { code := [(0,cmp),(4,branch),(6,jump "large" 11),(11,jump "small" 16)],
    contract := {base with bounds := [("a0",64)]}, defs := [] }

private def live : List Item := [.tag "live" 0,.tag "live" 0]
private def prune : List Item :=
  let n := Lin.var 7
  [.tag "live" 0,.tag "dead" 0,
    .proof [Lin.sub (Lin.const 63) n,Lin.sub n (Lin.const 64)] [⟨0,1,1,1,1⟩]]

/-- Two proofs of the very same caller can have different least sets. -/
theorem difference :
    let both := [("small",base),("large",base)]
    single caller live both = none ∧ single caller prune both = none ∧
    required (single caller live) both "large" = true ∧
    required (single caller prune) both "large" = false := by
  dsimp only
  first | decide +kernel | fail "could not establish the two different import requirements"

/-- A control for each closed verdict. Remove the final item, keeping
all the same instructions, promises and other evidence. -/
theorem omitted (arm hi : Bool) :
    verdict (DelayLocal.context arm hi DelayClosed.symbol)
      (DelayProofs.items arm hi).dropLast ≠ none := by
  cases arm <;> cases hi <;> (first | decide +kernel | fail "could not establish rejection of the shorter tape")

private def require (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

private def subsets : List String → List (List String)
  | [] => [[]]
  | n :: ns =>
    let rest := subsets ns
    rest ++ rest.map (n :: ·)

/-- Compare each restriction directly with the prediction from the
single deletions. Count names, not positions. -/
private def trial (label : String) (test : Test) (xs : Imports) (want : List String) : IO Unit := do
  require (test xs).isNone label
  let names := (xs.map Prod.fst).eraseDups
  let least := names.filter (required test xs)
  require (least == want) s!"{label}: got {least}"
  let sets := subsets names
  let mut passed := 0
  for ns in sets do
    let direct := test (keep xs ns.contains)
    require (direct.isNone == least.all ns.contains) s!"{label}: {ns}"
    if direct.isNone then passed := passed+1
  IO.println s!"{label}: {least.length} required; {passed}/{sets.length} pass"

private def extras : Imports := [ ("east",base), ("west",base), ("north",base), ("south",base) ]

private def forward (name dest : String) : Fn :=
  {name := name, contract := base, code := [(0,jump dest 5)]}

private def branchTests : IO Unit := do
  let small := ("small",base)
  let large := ("large",base)
  let xs := small :: large :: extras
  trial "both paths" (single caller live) xs ["small","large"]
  trial "pruned" (single caller prune) xs ["small"]
  let wider := {caller with contract := {base with bounds := [("a0",65)]}}
  require ((single wider prune xs) == some
    "refused: a proof of arithmetic does not show that no input goes this way") "wider domain"
  trial "wider" (single wider live) xs ["small","large"]
  let fs := [forward "first" "small",forward "next" "first"]
  let listTest := fun env => verdictFrom [] [] env fs
  trial "prior definition" listTest xs ["small"]
  require (listTest (("first",base)::xs) == some "refused: two functions are named first") "collision"
  let full := [small,small]
  trial "repeated name" listTest (full ++ extras) ["small"]
  require ((listTest full).isNone && (listTest (full.eraseIdx 0)).isNone &&
    (listTest (full.eraseIdx 1)).isNone && (listTest []).isSome) "positions"
  let bigger := ("small",{base with stack := 8})
  require ((listTest [small,bigger]).isNone && (listTest [bigger]).isSome) "changed first answer"
  IO.println "collision, positions and changed first answer"

private def delayTests : IO Unit := do
  let name := DelayClosed.symbol
  for arm in [false,true] do
    let need := DelayCaller.count arm
    let xs := (name,need) :: (name,{need with stack := 17}) :: extras
    for hi in [false,true] do
      let ctx := DelayLocal.context arm hi name
      let tag := if hi then "high" else "low"
      let arch := if arm then "arm64" else "x86_64"
      trial (arch ++ " " ++ tag) (single ctx (DelayProofs.items arm hi)) xs [name]

#eval branchTests
#eval delayTests

end ImportTrials

#print axioms ImportTrials.difference
#print axioms ImportTrials.omitted
