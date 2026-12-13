import Lean
import DelayCode
import Selected

/-! Bob calls three operations in one session. Their contracts have
mathematical parameters: one expression for each operation. Fix the
instructions, the call targets and the entire local proof now. Quantify
over the bodies of all three definitions, including those for which
no library could possibly meet the contracts. The separate question of
what a qualifying library must establish concerns their meaning. -/
namespace SessionOrder
open Ode

structure Bodies where
  start : SExpr
  feed : SExpr
  readout : SExpr

def xor3 := SExpr.bin "^" (.bin "^" (.name "a0") (.name "a1")) (.name "a2")

def goal : Def := ⟨"f0",["a0","a1","a2"],xor3⟩

def dictionary (d : Bodies) : List Def :=
  [goal, ⟨"initial",["x"],d.start⟩, ⟨"absorb",["s","b"],d.feed⟩, ⟨"answer",["s"],d.readout⟩]

def initial (x : SExpr) := SExpr.call "initial" (.cons x .nil)
def absorb (s b : SExpr) := SExpr.call "absorb" (.cons s (.cons b .nil))
def answer (s : SExpr) := SExpr.call "answer" (.cons s .nil)

def composed := answer (absorb (absorb (initial (.name "a")) (.name "b")) (.name "c"))

def scalar (arm : Bool) (room : Nat) (names : List String) (expr : SExpr) : Contract :=
  { arm64 := arm, args := names.map (fun name => (name,.number)), hidden := names,
    bounds := names.map (fun name => (name,256)), retBelow := some 256,
    returns := some expr, stack := room }

/-- The verifier prepends each completed contract. -/
def promises (arm : Bool) : List (String × Contract) :=
  [("readout",scalar arm 0 ["s"] (answer (.name "s"))),
   ("feed",scalar arm 0 ["s","b"] (absorb (.name "s") (.name "b"))),
   ("start",scalar arm 0 ["x"] (initial (.name "x")))]

def localGoal (arm : Bool) := scalar arm 32 ["a","b","c"] composed

def order (arm : Bool) := scalar arm 32 ["a0","a1","a2"]
  (.call "f0" (.cons (.name "a0") (.cons (.name "a1") (.cons (.name "a2") .nil))))

open DelayCode (move imm spill reload offsets)

private def changeSP (alu : String) (n : Nat) : Instr :=
  ⟨[.set (.name "sp") (.call alu [.name "sp", .name "I"])], [("I","0x20")], n, none⟩

private def storeX (s off : String) (n : Nat) : Instr :=
  ⟨[.set (.call "mem64" [.name "B",.name "N"]) (.name "S")],
   [("S",s),("N",off),("B","rsp")], n, none⟩

private def loadX (off : String) (n : Nat) : Instr :=
  ⟨[.set (.name "D") (.call "mem64" [.name "B",.name "N"])],
   [("N",off),("B","rsp"),("D","rsi")], n, none⟩

private def callX (name : String) (n : Nat) : Instr :=
  ⟨[.call (.name "I")], [("I",name)], n, none⟩

private def callA (name : String) (n : Nat) : Instr :=
  ⟨[.callLink (.name "I") "x30"], [("I",name)], n, none⟩

def code (arm : Bool) : List (Nat × Instr) := offsets 0 (if arm then
  [changeSP "sub64" 4, spill "x30" "0x0" 8, spill "x1" "0x8" 12,
   spill "x2" "0x10" 16, callA "start" 20, reload "x1" "0x8" 24, callA "feed" 28,
   reload "x1" "0x10" 32, callA "feed" 36, callA "readout" 40,
   reload "x30" "0x0" 44, changeSP "add64" 48, ⟨[.retLink "x30"],[],52,none⟩]
 else
  [imm false "sub64" "rsp" "0x18" 4, storeX "rsi" "0x0" 8, storeX "rdx" "0x8" 13,
   callX "start" 18, move "rdi" "rax" 21, loadX "0x0" 25,
   callX "feed" 30, move "rdi" "rax" 33, loadX "0x8" 38,
   callX "feed" 43, move "rdi" "rax" 46, callX "readout" 51,
   imm false "add64" "rsp" "0x18" 55, ⟨[.ret],[],56,none⟩])

abbrev Features := List (String × List String)

def client (arm : Bool) (features : Features) : Fn :=
  { name := "client", code := code arm, contract := localGoal arm, features := features,
    proof := [] }

/-- In instruction order. The model resolves each direct call by name in
one fixed world. The two feeds have the very same destination. -/
theorem sites (arm : Bool) :
    (code arm).filterMap (callTarget ·.2) = ["start", "feed", "feed", "readout"] ∧
    (code arm).filterMap (tailTarget ·.2) = [] := by
  cases arm <;> decide +kernel

/-! Stop the verifier just after the first call. The kernel need not
reduce the well-founded definition of trace cleanliness at that point:
we can prove that either value of that bit lets the rest pass.

`follow` uses the verifier's own transitions and stops unless there is
exactly one successor. The following lemma splices those steps into
`explore`, including its proof cursor, checks and path budget. -/
private def follow (c : Ctx) : Nat → Sym → Nat → V (Sym × Nat)
  | 0, s, pc => pure (s, pc)
  | k+1, s, pc =>
    match c.code.lookup pc with
    | none => refuse "no instruction"
    | some i => do
      let s ← symClears c pc CLEARS s
      runChecks c pc s
      match ← symNext c s i with
      | [(t, .at q)] => follow c k t q
      | _ => refuse "expected one successor"

private theorem onwardPrefix (c : Ctx) (linear : c.places = []) (n m : Nat)
    (x s : Sym) (a pc : Nat) (xs ys : Items)
    (done : follow c n x a xs = .ok ((s,pc),ys)) :
    explore c (m+n) true x [] [] [] x a xs = explore c m true s [] [] [] s pc ys := by
  induction n generalizing x a xs with
  | zero =>
    change Except.ok ((x, a),xs) = _ at done
    cases done; rfl
  | succ n ih =>
    cases hit : c.code.lookup a with
    | none => simp [follow, hit, refuse] at done
    | some i =>
      simp only [follow, explore, hit, bind, V.bind] at done ⊢
      cases clear : symClears c a CLEARS x xs with
      | error => simp [clear] at done
      | ok p =>
        obtain ⟨s', ys'⟩ := p
        cases check : runChecks c a s' ys' with
        | error => simp [clear, check] at done
        | ok z =>
          obtain ⟨_, js⟩ := z
          cases step : symNext c s' i js with
          | error => simp [clear, check, step] at done
          | ok w =>
            obtain ⟨next, items⟩ := w
            simp only [clear, check, step] at done ⊢
            split at done
            · simp only [exploreNexts, List.isEmpty_nil, Bool.true_and, ite_true,
                onward, linear, List.find?_nil]
              exact ih _ _ _ done
            · contradiction

/-! As in `decide +kernel`, ask the kernel to do the reduction. Here the
parameters range over arbitrary expressions, so we submit a lambda
returning `Eq.refl` rather than decide a closed proposition. -/
section
open Lean Elab Tactic Meta

scoped elab "kernel_refl" : tactic => do
  closeMainGoalUsing `kernel_refl fun target _ => do
    let proof ← forallTelescope target fun xs body => do
      let some (_, _, rhs) := body.eq? | throwError "expected an equality"
      mkLambdaFVars xs (← mkEqRefl rhs)
    let name ← withOptions (Elab.async.set · false) do
      mkAuxLemma [] target proof
    return mkConst name

/-- The same context for the open verdict and the register observations. -/
def ctx (d : Bodies) (arm : Bool) (features : Features) : Ctx :=
  { code := code arm, contract := localGoal arm, callees := promises arm,
    defs := dictionary d, features := features }

private def count (arm : Bool) := if arm then 4 else 3

private def through (c : Ctx) (arm : Bool) :=
  follow c (count arm + 1) (entrySym c) 0 (Items.ofList [])

private def after (c : Ctx) (arm clean : Bool) : V (Sym × Nat) := do
  let (s, _) ← follow c (count arm) (entrySym c) 0
  let init := scalar arm 0 ["x"] (initial (.name "x"))
  let t ← symCall c s "start" init
  let q := afterCallQ clean init (quietAtCall s init) none
  pure ({ t with q := q }, if arm then 20 else 18)

private def flag (arm : Bool) := (localGoal arm).traceClean (initial (.name "a"))

private def resume (c : Ctx) (m : Nat) (fromCall : Except String ((Sym × Nat) × Items)) :=
  match fromCall with
  | .ok ((t,q),ys) => explore c m true t [] [] [] t q ys
  | .error why => .error why

private theorem reachStart : ∀ (arm : Bool) (d : Bodies) (f : Features),
    through (ctx d arm f) arm = after (ctx d arm f) arm (flag arm) (Items.ofList []) := by
  intro arm
  cases arm <;> kernel_refl

private theorem finishEither : ∀ (arm b : Bool) (d : Bodies) (f : Features),
    resume (ctx d arm f) (PATH - (count arm + 1)) (after (ctx d arm f) arm b (Items.ofList [])) =
      .ok ([], Items.ofList []) := by
  intro arm b
  cases arm <;> cases b <;> kernel_refl

end

private theorem checked (c : Ctx) (linear : c.places = []) (n : Nat) (fits : n ≤ PATH)
    (h : resume c (PATH - n) (follow c n (entrySym c) 0 (Items.ofList [])) = .ok ([], Items.ofList [])) :
    verify c (Items.ofList []) = .ok ((), Items.ofList []) := by
  cases step : follow c n (entrySym c) 0 (Items.ofList []) with
  | error => rw [step] at h; contradiction
  | ok v =>
    obtain ⟨⟨t,pc⟩,ys⟩ := v
    rw [step] at h
    have eq := onwardPrefix c linear n (PATH-n) _ _ _ _ _ _ step
    rw [Nat.sub_add_cancel fits] at eq
    have done := eq.trans h
    simp only [verify, bind, V.bind, done]
    rfl

private theorem replay (d : Bodies) (arm : Bool) (f : Features) :
    verdict (ctx d arm f) [] = none := by
  have h := finishEither arm (flag arm) d f
  rw [← reachStart] at h
  have len : count arm + 1 ≤ PATH := by cases arm <;> decide
  have ok := checked (ctx d arm f) rfl _ len h
  have pass : verdictOne (ctx d arm f) [] = none := by
    unfold verdictOne
    rw [ok]
    cases arm <;> rfl
  simp only [verdict, pass]
  rfl

/-- One ordinary verifier judgment for every choice of the bodies.
The reader still requires the header naming this function. -/
theorem parametric (d : Bodies) (arm : Bool) (features : Features) :
    verdictFrom [] (dictionary d) (promises arm) [client arm features] = none := by
  have pass := replay d arm features
  unfold verdictFrom
  simp only [client, ctx, localGoal, scalar, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at pass ⊢
  rw [pass]
  rfl

/-- Service at the three selected names is enough. No verdict about the
whole library is assumed. -/
theorem conditional {world : List Program} {d : Bodies} {arm : Bool} {features : Features}
    (supply : ∀ n c, (promises arm).lookup n = some c → Selected.Entry world [] (dictionary d) n c)
    (link : Linked world [client arm features]) :
    Selected.Entry world [] (dictionary d) "client" (localGoal arm) :=
  Selected.provide supply link (parametric d arm features) (List.mem_singleton_self _)
    (Selected.same _ _)

end SessionOrder

#print axioms SessionOrder.sites
#print axioms SessionOrder.parametric
#print axioms SessionOrder.conditional
