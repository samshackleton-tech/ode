import Reader
import SoundTop

/-! One mutable array and one scalar, in the decoded jobs of the word
comparison. The three readings differ in where a number becomes a counter.
The tests at the end match the contract and resolved definition of each job
before applying the argument. No alternate interpretation is added to Ode. -/
namespace WordMeaning
open Ode

inductive View where
  | argument | number | projection
  deriving DecidableEq, Repr

inductive Task where
  | bare | limited | mixed
  deriving DecidableEq, Repr

structure Reading where
  arm : Bool
  view : View
  task : Task

def dst (arm : Bool) : Nat := if arm then 0 else 7
def src (arm : Bool) : Nat := if arm then 1 else 6

/-- The reader that passes a counter to the definition omits the two
register bounds. This describes the jobs; it is not a typing rule. -/
def limited (r : Reading) : Bool := decide (r.view ≠ .argument ∧ r.task ≠ .bare)

abbrev domain (r : Reading) (n : Nat) : Prop :=
  n < M64 ∧ (limited r = true → 1 ≤ n ∧ n < 5)

/-- Which expressions have a value on the stated domain? -/
def defined (r : Reading) : Bool :=
  decide (r.view = .projection ∨ (r.view = .argument ∧ r.task ≠ .mixed))

def apply1 (op : String) (x : SExpr) : SExpr := .call op (.cons x .nil)

def insert (here : View) (r : Reading) (x : SExpr) : SExpr :=
  if r.view = here then apply1 "counter" x else x

def four (a b : SExpr) : SExpr :=
  let zero := apply1 "word" (.num 0)
  .list (.cons a (.cons b (.cons zero (.cons zero .nil))))

def definition (r : Reading) : Def :=
  let t := SExpr.name "a0"
  let c := insert .projection r t
  let halves := four (apply1 "lo" c) (apply1 "hi" c)
  let zero := apply1 "word" (.num 0)
  ⟨"f0", ["a0"], if r.task = .mixed then
    .ifx (.bin "<" t (.num 5)) halves (four zero zero) else halves⟩

def request (r : Reading) : SExpr := apply1 "f0" (insert .argument r (.name "a1"))

def promise (r : Reading) : EnsureW := ⟨"a0", apply1 "bytes_of" (request r), none⟩

def spec (r : Reading) : Contract :=
  { args := [("a0", .inout 16), ("a1", .number)], arm64 := r.arm, returns := none,
    stack := 0, needs := if r.arm then [] else ["avx"], aligns := [("a0", 4)],
    hidden := ["a1"], ensuresW := [promise r],
    bounds := if limited r then [("a1", 5)] else [],
    atLeast := if limited r then [("a1", 1)] else [] }

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.Def

def program (f : Fn) : Program := ⟨f.name, 4096, f.code⟩

def covers (job : Job) (name : String) (r : Reading) : Bool :=
  job.pieces.isEmpty && decide (job.defs = [definition r]) &&
  match job.fns with
  | [f] => decide (f.name = name ∧ f.contract = spec r) &&
      f.code.all (fun oi => decide (4096 + oi.2.next < M64))
  | _ => false

theorem selected {job : Job} {name : String} {r : Reading} (h : covers job name r = true) :
    job.pieces = [] ∧ job.defs = [definition r] ∧
    ∃ f, job.fns = [f] ∧ f.name = name ∧ f.contract = spec r ∧ (program f).fits := by
  unfold covers at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have one := h.2
  split at one
  next f eq =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at one
    exact ⟨f, eq, one.1.1, one.1.2, one.2⟩
  next => contradiction

theorem linked {f : Fn} (fit : (program f).fits) : Linked [program f] [f] := by
  intro g h
  rw [List.mem_singleton] at h
  subst g
  exact ⟨program f, by simp [findProgram, program], rfl, fit⟩

/-- The initial contents of the array do not determine the argument. -/
def argument (r : Reading) (s : State) : Nat := s.reg (src r.arm)

theorem lookup (r : Reading) (s : State) :
    ((spec r).envW s).lookup "a1" = some (.int (argument r s)) := by
  rcases r with ⟨arm, view, task⟩
  cases arm <;> rfl

def pair (n : Nat) := [n % W32, n / W32, 0, 0]

/-- Both ABIs use a stack top of 2,048 before reserving a return slot. -/
def start (arm : Bool) (n : Nat) : State :=
  { rip := 4096, zf := false, cf := false,
    reg := fun r => if r = RSP then (if arm then 2048 else 2040) else
      if r = LINK then 3072 else if r = dst arm then 1024 else if r = src arm then n else 0,
    mem := store (fun _ => 0) 2040 3072 8, data := fun _ => 0, vec := fun _ _ => 0 }

def entry (r : Reading) (p : Program) (s : State) : Prop :=
  Loaded [] s ∧ (spec r).clear [p] [] s ∧ (spec r).pre p s

theorem layout (r : Reading) :
    (spec r).regOf "a0" = some (dst r.arm) ∧ (spec r).regOf "a1" = some (src r.arm) ∧
    (spec r).outs = [("a0", dst r.arm, 16)] ∧ (spec r).valArrays = [] ∧
    (spec r).fixeds = [] ∧ (spec r).regions = [] := by
  rcases r with ⟨arm, view, task⟩
  cases arm <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem necessary {p : Program} {s : State} {r : Reading} (pre : (spec r).pre p s) :
    domain r (argument r s) := by
  obtain ⟨_, small, _, _, _, _, _, _, _, hi, _, _, lo, _⟩ := pre
  refine ⟨small _, fun h => ?_⟩
  have reg := (layout r).2.1
  exact ⟨lo _ 1 (by simp [spec, h]) _ reg, hi _ 5 (by simp [spec, h]) _ reg⟩

theorem place (r : Reading) (n : Nat) :
    let s := start r.arm n
    s.reg (dst r.arm) = 1024 ∧ argument r s = n ∧ (spec r).backTo s = 3072 ∧
      s.reg RSP = 2048 - (spec r).slot := by
  rcases r with ⟨arm, view, task⟩
  cases arm
  · exact ⟨rfl, rfl, load_store_same (fun _ => 0) 2040 3072 8 (by decide), rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem ready (r : Reading) (f : Fn) (fit : (program f).fits) (n : Nat) (ok : domain r n) :
    entry r (program f) (start r.arm n) := by
  let s := start r.arm n
  obtain ⟨dstReg, srcReg, outs, vals, fixed, regions⟩ := layout r
  obtain ⟨out, arg, _, sp⟩ := place r n
  have small (i : Nat) : s.reg i < M64 := by
    have hn := ok.1
    simp only [s, start, M64] at hn ⊢
    repeat' first | split | omega
  have slot : (spec r).slot ≤ 8 := by unfold Contract.slot; split <;> decide
  have size : (spec r).stackAt (start r.arm n) = 0 := rfl
  have align : (spec r).aligns = [("a0", 4)] := rfl
  have top : (spec r).bounds = (if limited r then [("a1", 5)] else []) := rfl
  have low : (spec r).atLeast = (if limited r then [("a1", 1)] else []) := rfl
  have aa : (spec r).arm64 = r.arm := rfl
  have extra : (spec r).preLines = [] := rfl
  have apart : (spec r).disjoint = [] := rfl
  have rb : (spec r).regBounds = [] := rfl
  have mb : (spec r).mbounds = [] := rfl
  unfold argument at arg
  refine ⟨by simp [Loaded], ?_, rfl, small, ?_, ?_, fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hx
    have high : 4096 ≤ a := by
      rcases hx with h | ⟨q, h, i, _, base, _⟩
      · simp [inPieces] at h
      · rw [List.mem_singleton] at h
        subst q
        simp only [program] at base
        omega
    simp [Contract.inOut, Contract.inFrame, outs, out, sp]
    omega
  all_goals simp [outs, regions, vals, fixed, Contract.tableAt, align, top, low, aa,
    out, sp, M64, Contract.slot, size, extra, apart, rb, mb]
  all_goals try split
  all_goals simp_all only [Option.some.injEq, domain]
  all_goals grind only

theorem exact_domain (r : Reading) (f : Fn) (fit : (program f).fits) (n : Nat) :
    (∃ s, entry r (program f) s ∧ argument r s = n) ↔ domain r n := by
  constructor
  · rintro ⟨s, h, rfl⟩
    exact necessary h.2.2
  · intro h
    exact ⟨_, ready r f fit n h, (place r n).2.1⟩

/-- One and the same modeled state. Both inequalities matter. -/
theorem boundary (f : Fn) (fit : (program f).fits) (arm : Bool) (n : Nat) (hn : n < M64) :
    let s := start arm n
    entry ⟨arm, .argument, .limited⟩ (program f) s ∧
    (entry ⟨arm, .projection, .limited⟩ (program f) s ↔ 1 ≤ n ∧ n < 5) := by
  let a : Reading := ⟨arm, .argument, .limited⟩
  let b : Reading := ⟨arm, .projection, .limited⟩
  refine ⟨ready a f fit n ⟨hn, by simp [limited, a]⟩, ?_, ?_⟩
  · intro h
    have d := necessary (r := b) h.2.2
    rw [(place b n).2.1] at d
    exact d.2 rfl
  · exact fun h => ready b f fit n ⟨hn, fun _ => h⟩

def input (v : View) (n : Nat) : Val :=
  if v = .argument then .counter n else .int n

theorem input_value (r : Reading) (s : State) (k : Nat) (h : argument r s < M64) :
    evalSpec [definition r] (k+6) ((spec r).envW s) (insert .argument r (.name "a1")) =
      some (input r.view (argument r s)) := by
  unfold insert input
  split
  · simpa [apply1, evalSpec, evalList, lookup, own, builtin, M64] using h
  · simp [evalSpec, lookup]

theorem body_value (r : Reading) (n k : Nat) (h : domain r n) :
    evalSpec [definition r] (k+6) [("a0", input r.view n)] (definition r).body =
      if defined r then some (.list ((pair n).map Val.word)) else none := by
  rcases r with ⟨arm, view, task⟩
  have bound : n % (2^64) = n := Nat.mod_eq_of_lt h.1
  cases view <;> cases task <;>
    simp [domain, limited] at h <;>
    simp [definition, defined, insert, apply1, four, evalSpec, evalList, own,
          input, builtin, List.lookup, binop, pair, bound]
  all_goals rw [decide_eq_true (show (n : Int) < 5 by omega)]

/-- Uniform in the remaining fuel: if any evaluation succeeded sooner,
monotonicity gives this same answer. -/
theorem meaning (r : Reading) (s : State) (k : Nat) (h : domain r (argument r s)) :
    evalSpec [definition r] (k+7) ((spec r).envW s) (request r) =
      if defined r then some (.list ((pair (argument r s)).map Val.word)) else none := by
  rw [request, apply1, evalSpec, evalList, input_value r s k h.1, evalList]
  exact body_value r _ k h

/-- Missing a value here cannot be remedied by supplying more fuel. -/
theorem no_value (r : Reading) (s : State) (ok : domain r (argument r s))
    (bad : defined r = false) (v : Val) :
    ¬ Value [definition r] ((spec r).envW s) (request r) v := by
  rintro ⟨k, hv⟩
  have h := evalSpec_mono _ _ hv (k+7) (by omega)
  rw [meaning r s k ok, bad] at h
  contradiction

/-- For the numeric reading of the conditional, the upper bound matters.
At five the other branch has a value, but five is outside the domain. -/
theorem outside (arm : Bool) :
    let r : Reading := ⟨arm, .number, .mixed⟩
    let s := start arm 5
    ¬ domain r (argument r s) ∧
    Value [definition r] ((spec r).envW s) (request r) (.list ((pair 0).map Val.word)) := by
  let r : Reading := ⟨arm, .number, .mixed⟩
  have arg := (place r 5).2.1
  constructor
  · change ¬ domain r (argument r (start r.arm 5))
    rw [arg]
    simp [domain, limited, r]
  · refine ⟨0+7, ?_⟩
    have small : argument r (start r.arm 5) < M64 := by rw [arg]; decide
    rw [request, apply1, evalSpec, evalList, input_value r _ 0 small, arg]
    rfl

/-- Read back one word of a run described by bytes_of. -/
theorem lane {mem : Nat → Byte} {base : Nat} {ws bs : List Nat}
    (small : ∀ w ∈ ws, w < W32) (bytes : bs.map (fun (b : Nat) => Val.int b) = wordBytes ws)
    (atByte : ∀ k (hk : k < bs.length), (mem (base + k)).val = bs[k])
    (i : Nat) (hi : i < ws.length) : load mem (base + 4*i) 4 = ws.getD i 0 := by
  obtain ⟨len, byte⟩ := wordBytes_get ws bs bytes
  apply load_of_bytesLE _ _ _ _ (small _ (getD_mem ws 0 hi))
  intro b hb
  have fit : 4*i + b < bs.length := by omega
  rw [Nat.add_assoc, atByte _ fit, ← getD_of_lt bs 0 fit]
  exact byte i hi b hb

def stored (r : Reading) (s t : State) : Prop :=
  let a := s.reg (dst r.arm)
  load t.mem a 8 = argument r s ∧ load t.mem (a+8) 8 = 0

theorem result (r : Reading) (s t : State) (h : domain r (argument r s))
    (post : (spec r).post [definition r] s t) : defined r = true ∧ stored r s t := by
  obtain ⟨_, _, outs, empty, _⟩ := layout r
  have pv : (spec r).preVals [definition r] s := by
    intro x a l ch el mem
    rw [empty] at mem
    cases mem
  obtain ⟨_, _, _, _, _, _, promises, _⟩ := post
  have ok := (promises pv).2 (promise r) (List.mem_cons_self ..)
  obtain ⟨d, len, bs, out, value, _, wrote⟩ := (EnsureW.holds_whole rfl).mp ok
  rw [outs, List.mem_singleton] at out
  cases out
  obtain ⟨k, ws, val, small, bytes⟩ := bytes_of_inv (x := request r) value
  have atK := evalSpec_mono _ _ val (k+7) (by omega)
  rw [meaning r s k h] at atK
  split at atK
  case isFalse => contradiction
  rename_i works
  refine ⟨works, ?_⟩
  have wordEq := Val.list.inj (Option.some.inj atK)
  let valueOf : Val → Nat := fun v => match v with | .word w => w | _ => 0
  have equal : pair (argument r s) = ws := by
    simpa [List.map_map, Function.comp_def, valueOf] using congrArg (List.map valueOf) wordEq
  subst ws
  have part := lane small bytes wrote
  let a := s.reg (dst r.arm)
  let n := argument r s
  have low : load t.mem a 4 = n % W32 := part 0 (by simp [pair])
  have high : load t.mem (a+4) 4 = n / W32 := part 1 (by simp [pair])
  have upper : load t.mem (a+8) 4 = 0 := part 2 (by simp [pair])
  have last : load t.mem (a+8+4) 4 = 0 := part 3 (by simp [pair])
  change load t.mem a 8 = n ∧ load t.mem (a+8) 8 = 0
  rw [load8_split, low, high, Nat.mod_add_div, load8_split, upper, last]
  simp

/-- Any two readings that have a result at the same entry require
identical final bytes in the array, even if their domains differ. -/
theorem agree {p q : Program} {r u : Reading} {s t t' : State} (same : r.arm = u.arm)
    (left : (spec r).pre p s) (right : (spec u).pre q s)
    (one : (spec r).post [definition r] s t) (two : (spec u).post [definition u] s t')
    (i : Nat) (hi : i < 16) :
    t.mem (s.reg (dst r.arm) + i) = t'.mem (s.reg (dst r.arm) + i) := by
  obtain ⟨a, b⟩ := (result r s t (necessary left) one).2
  obtain ⟨c, d⟩ := (result u s t' (necessary right) two).2
  unfold argument at a c
  rw [← same] at c d
  let ptr := s.reg (dst r.arm)
  apply Fin.ext
  by_cases lo : i < 8
  · rw [← load_byteAt_gen 8 ptr i t.mem lo, ← load_byteAt_gen 8 ptr i t'.mem lo, a, c]
  · have second : i-8 < 8 := by omega
    rw [show s.reg (dst r.arm) + i = ptr + 8 + (i-8) by unfold ptr; omega,
        ← load_byteAt_gen 8 (ptr+8) (i-8) t.mem second,
        ← load_byteAt_gen 8 (ptr+8) (i-8) t'.mem second, b, d]

/-- The contract needs at least one possible final state. -/
theorem attainable {w perm p Q s} (h : RunsPlain w perm p Q s) : ∃ t, Q t := by
  induction h with
  | step perm p Q s i _ safe _ ret ih =>
    let u := fun _ : Nat => 0
    cases eq : exec perm p i u s with
    | none => exact (safe u eq).elim
    | some o =>
      cases o with
      | next t => exact ih u t eq
      | returned t => exact ⟨t, ret u t eq⟩
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inner cont =>
    obtain ⟨t, done⟩ := inner
    exact cont t done
  | tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ inner => exact inner

theorem impossible (r : Reading) (f : Fn) (fit : (program f).fits) (bad : defined r = false) :
    (∀ s, entry r (program f) s → ∀ t, ¬ (spec r).post [definition r] s t) ∧
    ¬ Meets [program f] [] (spec r) [definition r] (program f) := by
  have no (s) (pre : entry r (program f) s) (t) (post : (spec r).post [definition r] s t) : False := by
    have h := (result r s t (necessary pre.2.2) post).1
    rw [bad] at h
    contradiction
  refine ⟨no, ?_⟩
  intro meets
  have ok := ready r f fit 1 ⟨by decide, fun _ => by decide⟩
  obtain ⟨t, post⟩ := attainable (meets _ ok.1 ok.2.1 ok.2.2)
  exact no _ ok t post

/-- Relate the gate on a decoded job to its exact machine domain. The
positive conclusion retains the original permission and postcondition.
The negative conclusion uses the formula itself, not a failed verdict. -/
theorem checked (job : Job) (name : String) (r : Reading) (h : covers job name r = true) :
    ∃ f, job.fns = [f] ∧ f.name = name ∧ f.contract = spec r ∧
      Linked [program f] job.fns ∧
      (∀ n, (∃ s, entry r (program f) s ∧ argument r s = n) ↔ domain r n) ∧
      (verdictAll job.pieces job.defs job.fns = none →
        ∀ s, entry r (program f) s →
          RunsPlain [program f] (f.contract.perm job.pieces s) (program f)
            (fun t => f.contract.post job.defs s t ∧ stored r s t) s) ∧
      (defined r = false →
        (∀ s, entry r (program f) s → ∀ t, ¬ f.contract.post job.defs s t) ∧
        ¬ Meets [program f] job.pieces f.contract job.defs (program f)) := by
  obtain ⟨empty, ds, f, only, nm, c, fit⟩ := selected h
  have world : Linked [program f] job.fns := by rw [only]; exact linked fit
  refine ⟨f, only, nm, c, world, exact_domain r f fit, ?_, ?_⟩
  · intro ok s e
    have sound := verify_all_sound _ _ _ _ world ok
    obtain ⟨p, hit, meets⟩ := sound f (by rw [only]; exact List.mem_cons_self ..)
    have found : findProgram [program f] f.name = some (program f) := by simp [findProgram, program]
    rw [found] at hit
    cases hit
    rw [empty, c, ds] at meets ⊢
    exact runsPlain_mono (fun t post => ⟨post, (result r s t (necessary e.2.2) post).2⟩)
      (meets s e.1 e.2.1 e.2.2)
  · rw [empty, ds, c]
    exact impossible r f fit

end WordMeaning

#print axioms WordMeaning.selected
#print axioms WordMeaning.linked
#print axioms WordMeaning.place
#print axioms WordMeaning.ready
#print axioms WordMeaning.exact_domain
#print axioms WordMeaning.boundary
#print axioms WordMeaning.meaning
#print axioms WordMeaning.no_value
#print axioms WordMeaning.outside
#print axioms WordMeaning.result
#print axioms WordMeaning.agree
#print axioms WordMeaning.attainable
#print axioms WordMeaning.impossible
#print axioms WordMeaning.checked

/-! Run the applicability test on the statements from the comparison.
The file handling and finite examples are tests, outside the theorems. -/
open Ode WordMeaning

private def readJob (table : MachineTable) (st pf : String) : IO Job := do
  let read (job : Job) (proof : Bool) (path : String) : IO Job := do
    let lines := (← IO.FS.readFile path).splitOn "\n"
    IO.ofExcept (lines.foldlM (Job.line table proof) job)
  let job ← read {} false st
  let whole ← read job true pf
  IO.ofExcept whole.finishChecked

private def observe (r : Reading) (f : Fn) (n : Nat) : Option (Nat × Nat × Nat) := do
  let s := start r.arm n
  let perm := f.contract.perm [] s
  let p := program f
  let step (t : State) := do exec perm p (← p.fetch t.rip) (fun _ => 0) t
  let .next u ← step s | none
  let .next v ← step u | none
  let .returned t ← step v | none
  let a := s.reg (dst r.arm)
  return (load t.mem a 8, load t.mem (a+8) 8, t.rip)

private def runBatch (x86 arm : MachineTable) : List String → IO Unit
  | [] => pure ()
  | key :: name :: st :: pf :: rest => do
    let [target, reader, label, change] := key.splitOn "/" | throw (IO.userError key)
    let (tab, isa) ← match target with
      | "x86_64" => pure (x86, false)
      | "arm64" => pure (arm, true)
      | _ => throw (IO.userError target)
    let view ← match reader with
      | "A" => pure View.argument
      | "N" => pure View.number
      | "P" => pure View.projection
      | _ => throw (IO.userError reader)
    let task ← match label with
      | "halves-plain" => pure WordMeaning.Task.bare
      | "halves-asks" | "halves-range" => pure WordMeaning.Task.limited
      | "mixed-asks" | "mixed-range" => pure WordMeaning.Task.mixed
      | _ => throw (IO.userError label)
    let r : Reading := ⟨isa, view, task⟩
    let job ← readJob tab st pf
    let test := covers job name r
    let passed := (verdictAll job.pieces job.defs job.fns).isNone
    IO.println s!"job {key} {test} {passed}"
    if change == "actual" then
      let [f] := job.fns | throw (IO.userError "expected one function")
      unless test && (passed == defined r) do throw (IO.userError s!"scope or verdict mismatch for {key}")
      if covers job (name ++ "x") r || covers job name { r with arm := !isa } then
        throw (IO.userError "name or architecture")
      for n in [0, 1, 4, 5, 2 * W32 + 1, M64 - 1] do
        let admitted := decide (domain r n)
        if admitted && passed then
          let some (lo, hi, pc) := observe r f n | throw (IO.userError "model execution")
          unless lo == n && hi == 0 && pc == 3072 do throw (IO.userError "result")
          IO.println s!"run {key} {n} {lo} {hi} {pc}"
        else
          IO.println s!"entry {key} {n} {admitted}"
    runBatch x86 arm rest
  | _ => throw (IO.userError "expected KEY NAME STATEMENT PROOF")

def main (argv : List String) : IO UInt32 := do
  let x :: a :: args := argv | throw (IO.userError "expected both tables and cases")
  let x86 ← IO.ofExcept (readTable (← IO.FS.readFile x))
  let arm ← IO.ofExcept (readTable (← IO.FS.readFile a))
  if args.isEmpty then throw (IO.userError "missing cases")
  runBatch x86 arm args
  return 0
