import RequiredService
import ImportTrials

/-! An example in the machine model. The only code outside the caller
is one return instruction. No program named large occurs in the world. -/
namespace FewerServices
open Ode LeastImports RequiredService ImportTrials Selected
open HelperDelivery (start)
open Substitution (place)

def clientFn (tape : List Item) : Fn :=
  {name := "branch", contract := caller.contract, code := caller.code, proof := tape}

def small : Fn :=
  {name := "small", contract := base, code := [(0,DelayCode.leave false)]}

def imports := [("small",base),("large",base)]
def p := place (clientFn live) 0
def q := place small 32
def world := [p,q]

private theorem linkAt (w : List Program) (f : Fn) (off : Nat)
    (hit : findProgram w f.name = some (place f off))
    (fit : f.code.all (fun row => 4096 + off + row.2.next < M64) = true) : Linked w [f] := by
  intro g h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨_,hit,rfl,fun i row => of_decide_eq_true (List.all_eq_true.mp fit i row)⟩

theorem linked (tape : List Item) : Linked world [clientFn tape] :=
  linkAt _ _ 0 rfl rfl

private theorem returned : verdictFrom [] [] [] [small] = none := by
  first | decide +kernel | fail "could not prove the return judgment"

private theorem supply {w : List Program} (found : findProgram w "small" = some q) :
    Entry w [] [] "small" base := by
  have empty : Supplied w [] [] [] := by intro n c hit; cases hit
  exact Selected.provide empty (linkAt w small 32 found rfl) returned
    (List.mem_cons_self ..) (Selected.same _ _)

theorem supplies : Entry world [] [] "small" base := supply rfl

theorem absent : ¬Entry world [] [] "large" base := by
  rintro ⟨r, found, _⟩
  change none = some r at found
  cases found

private theorem two : verdictFrom [] [] imports [clientFn live] = none ∧
    required (client [] [] [clientFn live]) imports "large" := by
  first | decide +kernel | fail "expected both paths to need both names"

theorem cannot : ¬∃ k, Witness world [] [] imports [clientFn live] k := by
  intro h
  have yes : Enough world [] [] imports [clientFn live] :=
    (criterionService (by rw [two.1])).mpr h
  exact absent (yes "large" base (by rw [two.2]) rfl)

private theorem one {w : List Program} (smallOk : Entry w [] [] "small" base) :
    Witness w [] [] imports [clientFn prune] (· == "small") := by
  constructor
  · first | decide +kernel | fail "expected the short list to suffice"
  · intro n c hit
    change [("small",base)].lookup n = some c at hit
    simp only [List.lookup_cons] at hit
    split at hit
    next e =>
      cases beq_iff_eq.mp e
      cases Option.some.inj hit
      exact smallOk
    next => cases hit

theorem actual : Entry world [] [] "branch" caller.contract :=
  (one supplies).provide (linked prune) (List.mem_cons_self ..) (Selected.same _ _)

def Legal (n : Nat) :=
  let s := start false p n
  Loaded [] s ∧ caller.contract.clear world [] s ∧ caller.contract.pre p s

theorem domain (n : Nat) : Legal n ↔ n < 64 := by
  let s := start false p n
  let c := caller.contract
  have fit : p.fits := by
    have finite : p.code.all (fun i => p.base + i.2.next < M64) = true := rfl
    exact fun i h => of_decide_eq_true (List.all_eq_true.mp finite i h)
  have bound : c.bounds = [("a0",64)] := rfl
  have arg : c.regOf "a0" = some 7 := rfl
  have clear : c.clear world [] s := by
    intro a fixed
    have above : 4096 ≤ a := by
      rcases fixed with data | ⟨r, h, _, _, low, _⟩
      · simp [inPieces] at data
      · have high : 4096 ≤ r.base := by
          simp only [world,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl <;> decide
        omega
    simp [Contract.inFrame, Contract.inOut, show c.outs = [] from rfl,
      show s.reg RSP = 2040 from rfl, show c.slot = 8 from rfl]
    omega
  change Loaded [] s ∧ c.clear world [] s ∧ c.pre p s ↔ _
  simp only [Loaded, List.getElem?_nil, reduceCtorEq, false_implies, forall_const, clear,
    true_and, Contract.pre, show s.rip = p.base from rfl, show s.reg RSP = 2040 from rfl,
    show c.stackAt s = 0 from rfl, show c.slot = 8 from rfl, fit, show c.arm64 = false from rfl,
    show c.regions = [] from rfl, show c.outs = [] from rfl, show c.fixeds = [] from rfl,
    show c.valArrays = [] from rfl, show c.aligns = [] from rfl, show c.disjoint = [] from rfl,
    show c.preLines = [] from rfl, show c.atLeast = [] from rfl, show c.regBounds = [] from rfl,
    bound, Contract.tableAt]
  simp [arg, show s.reg 7 = n from rfl, M64]
  intro h
  simp only [s, start]
  intro r
  repeat' first | split | omega

private def visit (n : Nat) :=
  Reduction.sample world (fun _ => 0) p (start false p n).plain 4

private def events : List (Nat × Nat) := [(4096,0),(4100,0),(4107,0),(4128,0),(2040,8)]

private def recorded (n : Nat) : Bool :=
  match visit n with
  | some r => r.state.trace == events && r.state.rip == 3072 && r.state.reg RSP == 2048
  | none => false

/-- A complete execution at each legal length in this start family.
The jump at offset 11 leads to the instruction at 4128. -/
theorem execution (n : Nat) (ok : Legal n) :
    ∃ t, EndsP world p (start false p n).plain t ∧ t.trace = events ∧
      t.rip = 3072 ∧ t.reg RSP = 2048 := by
  have all : (List.range 64).all recorded = true := by
    first | decide +kernel | fail "could not establish the 64 exact runs"
  have h := List.all_eq_true.mp all n (List.mem_range.mpr ((domain n).mp ok))
  unfold recorded at h
  split at h
  next r _ =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_,r.proof,h.1.1,h.1.2,h.2⟩
  next => contradiction

/-- Follow ordinary steps with one fixed choice of machine flags. Stop
at a return or a call whose destination exists. A positive answer makes
no claim about what happens after that. -/
private def prefixOk (w : List Program) (perm : Perm) (prog : Program) : Nat → State → Bool
  | 0, _ => true
  | k+1, s => match prog.fetch s.rip with
    | none => false
    | some i =>
      ((callTarget i).bind (findProgram w)).isSome ||
      ((tailTarget i).bind (findProgram w)).isSome ||
      match exec perm prog i (fun _ => 0) s with
      | none => false
      | some (.returned _) => true
      | some (.next t) => prefixOk w perm prog k t

private theorem necessary {w : List Program} {perm prog Q s}
    (h : RunsPlain w perm prog Q s) (k : Nat) : prefixOk w perm prog k s = true := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h with
    | step _ _ _ _ i fetch safe again _ =>
      simp only [prefixOk,fetch]
      cases e : exec perm prog i (fun _ => 0) s with
      | none => exact (safe _ e).elim
      | some out =>
        cases out with
        | returned => simp
        | next t => simp [ih (again _ t e)]
    | call _ _ _ _ _ _ _ _ _ _ fetch hit found => simp [prefixOk, fetch, hit, found]
    | tail _ _ _ _ _ _ _ _ fetch hit found => simp [prefixOk, fetch, hit, found]

theorem missingSmall : ¬Meets [p] [] caller.contract [] p := by
  intro runs
  obtain ⟨loaded,clear,pre⟩ := (domain 63).mpr (by decide)
  have clear' : caller.contract.clear [p] [] (start false p 63) := by
    intro a fixed
    apply clear
    rcases fixed with data | ⟨r,m,rest⟩
    · exact Or.inl data
    · obtain rfl := List.mem_singleton.mp m
      exact Or.inr ⟨_,List.mem_cons_self ..,rest⟩
  have ok := necessary (runs _ loaded clear' pre) 3
  have bad : prefixOk [p] (caller.contract.perm [] (start false p 63)) p 3
      (start false p 63) = false := by
    first | decide +kernel | fail "could not establish the missing destination"
  rw [bad] at ok
  contradiction

/-- The destination can satisfy a more generous stack allowance. The
caller still cannot use this promise: it offers no stack space. -/
theorem largerStack :
    let wider := {base with stack := 8}
    Entry world [] [] "small" wider ∧
    verdictFrom [] [] [("small",wider),("small",base)] [clientFn prune] =
      some "refused: a call needs more stack than this function's contract allows\nin branch" := by
  let f := {small with contract := {base with stack := 8}}
  have empty : Supplied world [] [] [] := by intro n c hit; cases hit
  have ok : verdictFrom [] [] [] [f] = none := by
    first | decide +kernel | fail "could not check the return with eight bytes"
  refine ⟨Selected.provide empty (linkAt world f 32 rfl rfl) ok
    (List.mem_cons_self ..) (Selected.same _ _), ?_⟩
  first | decide +kernel | fail "expected a stack refusal"

theorem noLink : Witness [q] [] [] imports [clientFn prune] (· == "small") ∧
    ¬ Linked [q] [clientFn prune] := by
  refine ⟨one (supply rfl), ?_⟩
  intro h
  obtain ⟨r, found, _⟩ := h _ (List.mem_cons_self ..)
  change none = some r at found
  cases found

theorem separation :
    verdictFrom [] [] imports [clientFn live] = none ∧
    (¬ ∃ k, Witness world [] [] imports [clientFn live] k) ∧
    Witness world [] [] imports [clientFn prune] (· == "small") ∧
    Linked world [clientFn live] ∧ Entry world [] [] (clientFn live).name (clientFn live).contract ∧
    (¬Entry world [] [] "large" base) ∧ Legal 63 := by
  rw [two.1, eq_true (one supplies)]
  exact ⟨rfl,cannot,trivial,linked live,actual,absent,(domain 63).mpr (by decide)⟩

end FewerServices

#print axioms FewerServices.supplies
#print axioms FewerServices.cannot
#print axioms FewerServices.actual
#print axioms FewerServices.domain
#print axioms FewerServices.execution
#print axioms FewerServices.missingSmall
#print axioms FewerServices.largerStack
#print axioms FewerServices.noLink
#print axioms FewerServices.separation
