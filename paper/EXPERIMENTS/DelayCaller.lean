import CallPath
import DelayMath
import HelperDelivery

/-! The two contracts and the beginning of the decoded delay caller.
A question about proof files can be settled before the call returns. -/
namespace DelayCaller
open Ode CallGuard CallPath
open HelperDelivery (start readJob confirm)

private def quotient : SExpr :=
  .bin "/" (.bin "+" (.name "a0") (.num 1023)) (.num 1024)

private def index : SExpr :=
  .bin "%" (.bin "-" (.name "a0") (.num 1)) (.num 1024)

def delayExpr := choose (.num 0)
  (.ifx (.bin "<" index (.num 64)) (.num 0) (.bin "-" (.num 1024) index))

def count (arm : Bool) := scalar arm 16 (choose (.num 1) quotient)

def wait (arm : Bool) := scalar arm 32 delayExpr

variable {arm : Bool} {p : Program} {n : Nat} {dep : String}

private theorem literal {ds : List Def} {env : List (String × Val)} (k : Nat) :
    Value ds env (.num k) (.int k) := Value.num (by omega)

private theorem nameAt (arm : Bool) (s : State) (cap : Nat) (e : SExpr) :
    (scalar arm cap e).env s = [("a0", .int (s.reg (arg arm)))] := by cases arm <;> rfl

private theorem branch (defs : List Def) (n : Nat) (a b : SExpr) (v : Val) :
    Value defs [("a0", .int n)] (choose a b) v ↔
      Value defs [("a0", .int n)] (if n = 0 then a else b) v := by
  have h : Value defs [("a0", .int n)] (.bin "==" (.name "a0") (.num 0))
      (.bool (decide (n = 0))) := by
    apply Value.bin (Value.name (v := .int n) rfl) (literal 0)
    simp [binop]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [choose, Value.ifx h]
  simp

variable {defs : List Def} {s t : State}

theorem countValue (ds : List Def) (n : Nat) :
    Value ds [("a0", .int n)] (choose (.num 1) quotient) (.int (DelayMath.chunks n)) := by
  rw [branch, DelayMath.chunks]
  split
  · exact literal 1
  · have add : Value ds [("a0", .int n)] (.bin "+" (.name "a0") (.num 1023))
        (.int ((n : Int)+1023)) :=
      Value.bin (Value.name (v := .int n) rfl) (literal 1023) rfl
    apply Value.bin add (literal 1024)
    simp [binop, Int.natCast_ediv]

theorem delayValue (ds : List Def) (n : Nat) :
    Value ds [("a0", .int n)] delayExpr (.int (DelayMath.expected n)) := by
  rw [delayExpr, branch, DelayMath.expected]
  split
  · exact literal 0
  next pos =>
    have dec : Value ds [("a0", .int n)] (.bin "-" (.name "a0") (.num 1))
        (.int (↑(n-1 : Nat))) := by
      apply Value.bin (Value.name (v := .int n) rfl) (literal 1)
      simp [binop, show (1:Int) ≤ ↑n by omega, Int.ofNat_sub (by omega : 1 ≤ n)]
    have rem : Value ds [("a0", .int n)] index (.int (↑((n-1)%1024 : Nat))) := by
      apply Value.bin dec (literal 1024)
      simp [binop, Int.natCast_emod]
    have test : Value ds [("a0", .int n)] (.bin "<" index (.num 64))
        (.bool (decide ((n-1)%1024 < 64))) := by
      apply Value.bin rem (literal 64)
      simp [binop]; omega
    rw [Value.ifx test]
    simp only [decide_eq_true_eq]
    split
    · exact literal 0
    · apply Value.bin (literal 1024) rem
      simp [binop, Int.ofNat_sub (by omega : (n-1)%1024 ≤ 1024)]; omega

theorem reply (ok : (count arm).post defs s t) :
    t.reg 0 = DelayMath.chunks (s.reg (arg arm)) := by
  have value := ok.2.2.2.2.1 _ rfl
  rw [count, nameAt] at value
  exact Int.ofNat_inj.mp (Val.int.inj (value.unique (countValue _ _)))

theorem answer (ok : (wait arm).post defs s t) :
    t.reg 0 = BlakeMove.delay (s.reg (arg arm)) := by
  have value := ok.2.2.2.2.1 _ rfl
  rw [wait, nameAt] at value
  rw [← DelayMath.meaning]
  exact Int.ofNat_inj.mp (Val.int.inj (value.unique (delayValue _ _)))

theorem domain (fit : p.fits) (small : n < M64) : (wait arm).pre p (start arm p n) := by
  let c := wait arm
  have cells : c.regions = [] := by cases arm <;> rfl
  have outs : c.outs = [] := by cases arm <;> rfl
  have fixed : c.fixeds = [] := by cases arm <;> rfl
  have vals : c.valArrays = [] := by cases arm <;> rfl
  have tiny (r : Nat) : (start arm p n).reg r < M64 := by
    simp only [start, M64] at small ⊢
    repeat' first | split | omega
  change c.pre p (start arm p n)
  have stack : (start arm p n).reg RSP = (if arm then 2048 else 2040) := by cases arm <;> rfl
  have top : (start arm p n).reg RSP + c.slot = 2048 := by cases arm <;> rfl
  refine ⟨rfl, tiny, ?_, ?_, fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 32 ≤ (start arm p n).reg RSP
    rw [stack]; split <;> decide
  · rw [top]; decide
  · simp [cells]
  · simp [outs]
  · simp [outs]
  · simp [fixed]
  · simp [show c.bounds = [] from rfl]
  · simp [fixed]
  · simp [Contract.tableAt, fixed]
  · simp [show c.atLeast = [] from rfl]
  · rw [stack]; change (if arm then 2048 else 2040) % (if arm then 16 else 8) = 0
    cases arm <;> decide
  · simp [show c.preLines = [] from rfl]
  · simp [vals]
  · simp [show c.aligns = [] from rfl]
  · simp [show c.disjoint = [] from rfl]
  · simp [show c.regBounds = [] from rfl]

/-- Run the prefixes with the permissions of their own caller entries.
The exclusion argument needs the same transitions with full permission. -/
private theorem relax {perm : Perm} {i : Instr} {u : Nat → Nat} {x y : State}
    (ok : execP perm p i u x.plain = some (.next y)) :
    execP Perm.all p i u x.plain = some (.next y.plain) := by
  rw [exec_plain] at ok ⊢
  cases did : exec perm p i u x with
  | none => rw [did] at ok; cases ok
  | some out =>
    rw [did, Option.map_some] at ok
    obtain ⟨_, rfl, rfl⟩ := outcome_next (Option.some.inj ok)
    rw [exec_all did]
    rfl

def point (p : Program) (arm : Bool) (dep : String) (px py : Perm) : Nat → Nat → State → State → Bool
  | 0, pc, x, y =>
    match p.code.lookup pc with
    | none => false
    | some i =>
      pc == (if arm then 20 else 7) && x.rip == p.base+pc && y.rip == p.base+pc &&
        callTarget i == some dep && x.reg (arg arm) == 0 && y.reg (arg arm) == 2
  | k+1, pc, x, y =>
    match p.code.lookup pc with
    | none => false
    | some i =>
      match shape i.effect with
      | .plain =>
        x.rip == p.base+pc && y.rip == p.base+pc &&
        (callTarget i).isNone && (tailTarget i).isNone && pc < i.next &&
        match execP px p i (fun _ => 0) x.plain, execP py p i (· + 1) y.plain with
        | some (.next u), some (.next v) => point p arm dep px py k i.next u v
        | _, _ => false
      | _ => false

theorem paths {px py : Perm} {pc k : Nat} {x y : State} (ok : point p arm dep px py k pc x y = true) :
    Pair p arm dep pc x.plain y.plain := by
  induction k generalizing pc x y with
  | zero =>
    simp only [point] at ok
    split at ok
    · cases ok
    next i hit =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact .site hit ok.1.1.2 ok.1.2 (by change 1 < y.reg _; rw [ok.2]; decide)
  | succ k ih =>
    simp only [point] at ok
    split at ok
    · cases ok
    next i hit =>
      split at ok
      · rename_i plain
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨_, nc⟩, nt⟩, lt⟩, next⟩ := ok
        split at next
        next u v first second => exact .next hit nc nt plain lt (relax first) (relax second) (ih next)
        next => cases next
      · cases ok

/-- Two particular model paths suffice. Check every fetch offset, the
steps leading to the call, its target and the two argument values. -/
def witness (arm : Bool) (dep : String) (p : Program) : Bool :=
  let x := start arm p 0
  let y := start arm p 2
  p.code.all (fun oi => p.base + oi.2.next < M64) &&
  point p arm dep ((wait arm).perm [] x) ((wait arm).perm [] y) (if arm then 5 else 3) 0 x y

/-- Every candidate with these instructions and this promise fails, no
matter how it annotates the code or what other functions are in scope.
Only the first contract found under the called name is fixed. -/
theorem excludes (ok : witness arm dep p = true) {f : Fn}
    (code : p.code = f.code) (goal : f.contract = wait arm)
    {done : List (String × Contract)} (binding : done.lookup dep = some (count arm))
    (ds : List Def) (rest : List Fn) : verdictFrom [] ds done (f :: rest) ≠ none := by
  simp only [witness, Bool.and_eq_true] at ok
  obtain ⟨bounded, seen⟩ := ok
  have fit : p.fits := fun oi mem => of_decide_eq_true (List.all_eq_true.mp bounded oi mem)
  have flat : f.contract.decreases = none := by rw [goal]; rfl
  have cells : f.contract.valArrays = [] := by rw [goal]; cases arm <;> rfl
  have enter (n : Nat) (h : n < M64) : f.contract.pre p (start arm p n) := by
    rw [goal]; exact domain fit h
  exact CallPath.refused code flat cells binding (enter 0 (by decide)) (enter 2 (by decide))
    (paths seen) ds rest

theorem single (ok : witness arm dep p = true) {a b : Fn}
    (code : p.code = b.code) (goal : b.contract = wait arm)
    (symbol : a.name = dep) (need : a.contract = count arm) :
    ContractFirst.conditional a b ≠ none := by
  apply excludes ok code goal
  simp [List.lookup, symbol, need]

theorem assembled (ok : witness arm dep p = true) {f : Fn}
    (code : p.code = f.code) (goal : f.contract = wait arm)
    {before : List Fn} (binding : (Substitution.exportsOf before []).lookup dep = some (count arm))
    (ds : List Def) (rest : List Fn) : verdictAll [] ds (before ++ f :: rest) ≠ none := by
  intro yes
  exact excludes ok code goal binding ds rest ((Substitution.cut [] ds [] before (f :: rest)).mp yes).2

private def report (arch file : String) (a b : Fn)
    (_ : ContractFirst.conditional a b ≠ none) : IO Unit := do
  let some reason := ContractFirst.conditional a b | throw (IO.userError "verdict conflicts with theorem")
  let first := (reason.splitOn "\n").headD ""
  IO.println s!"{arch} {b.code.length} {file} {b.places.length} {b.checks.length} {b.proof.length} {first}"

private def test (dir arch : String) (arm : Bool) (table dep name : String)
    (attempts : List String) : IO Unit := do
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  for file in attempts do
    let job ← readJob tab (dir ++ "/" ++ arch ++ "/") "caller.statement" file (some name)
    let [a, b] := job.fns | throw (IO.userError "expected one import and one caller")
    unless job.defs.isEmpty && job.pieces.isEmpty && a.code.isEmpty &&
        a.proof.isEmpty && a.places.isEmpty && a.checks.isEmpty &&
        a.piece.isNone && b.piece.isNone && b.name == name do
      throw (IO.userError "different job")
    let ⟨symbol, need, goal⟩ := (← confirm
      (a.name = dep ∧ a.contract = count arm ∧ b.contract = wait arm) "different contract").down
    let p := Substitution.place b 0
    let ok := (← confirm (witness arm dep p = true) "different paths").down
    report arch file a b (single ok rfl goal symbol need)

def replay (args : List String) : IO Unit := do
  let dir :: dep :: name :: attempt :: more := args
    | throw (IO.userError "expected DIRECTORY IMPORT CALLER PROOF ...")
  test dir "x86_64" false "../core/x86.tab" dep name (attempt :: more)
  test dir "arm64" true "../arm64/arm64.tab" dep name (attempt :: more)

end DelayCaller

#print axioms DelayCaller.reply
#print axioms DelayCaller.answer
#print axioms DelayCaller.domain
#print axioms DelayCaller.paths
#print axioms DelayCaller.excludes
#print axioms DelayCaller.single
#print axioms DelayCaller.assembled
