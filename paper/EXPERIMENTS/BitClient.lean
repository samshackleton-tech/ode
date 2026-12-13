import Partners
import HelperDelivery

/-! A two-call client proved before the sender or receiver exists.
The first part relates each commission to a mathematical agreement.
The last part checks the actual caller using only those commissions. -/
namespace BitClient
open Ode
open ContractFirst (input)
open Partners.Bits (pack take)

/-- The subset of the two input bits for which a set tag is in use. -/
inductive Choice where
  | neither | zero | one | both
  deriving DecidableEq

def choices : List Choice := [.neither, .zero, .one, .both]

def flag (s : Choice) (x : Bool) : Bool :=
  match s with
  | .neither => false
  | .zero => !x
  | .one => x
  | .both => true

abbrev Pair := Bool × Bool

def send (s : Choice) (x : Bool) : Pair := (x, flag s x)
def receive (r : Choice) (m : Pair) : Bool := if m.2 && !flag r m.1 then !m.1 else m.1

def word (m : Pair) := 2*m.1.toNat + m.2.toNat

def fails (s r : Choice) (x : Bool) := flag s x && !flag r x
def fits (s r : Choice) := !(fails s r false || fails s r true)

def boundary (s : Choice) : Partners.Boundary pack take :=
  ⟨fun m => m.2 = false ∨ flag s m.1 = true, fun _ => .inl rfl, fun m _ => ⟨m.1, rfl⟩⟩

/-- The reference sender and the chosen sender together offer precisely
the possible intermediate values of this left agreement. -/
theorem sender (s : Choice) (x : Bool) (m : Pair) :
    Partners.left (boundary s) x m ↔ m = pack x ∨ m = send s x := by
  rcases m with ⟨v, tag⟩
  simp [Partners.left, boundary, send, Partners.Bits.take, Partners.Bits.pack]
  by_cases h : v = x
  · subst v; cases tag <;> simp
  · simp [h]

/-- Likewise for the receiver. Neither relation is a new machine rule. -/
theorem receiver (r : Choice) (m : Pair) (y : Bool) :
    Partners.right (boundary r) m y ↔ y = take m ∨ y = receive r m := by
  rcases m with ⟨v, tag⟩
  cases tag
  · simp [Partners.right, boundary, receive, Partners.Bits.take]
  · simp [Partners.right, boundary, receive, Partners.Bits.take]
    cases e : flag r v <;> cases v <;> cases y <;> decide

theorem mismatch (s r : Choice) (x : Bool) : receive r (send s x) ≠ x ↔ fails s r x = true := by
  cases s <;> cases r <;> cases x <;> decide

theorem agreement (s r : Choice) :
    Partners.Good pack take (Partners.left (boundary s)) (Partners.right (boundary r)) ↔ fits s r = true := by
  rw [Partners.cross ⟨true, false, by decide⟩]
  constructor
  · intro ok
    have h (x : Bool) : flag s x = true → flag r x = true := by
      intro h
      exact (ok (x, true) (.inr h)).resolve_left (by simp)
    have l := h false
    have u := h true
    simp [fits, fails]; grind
  · rintro h ⟨x, tag⟩ old
    cases x <;> cases tag <;> simp [fits, fails, boundary] at * <;> grind

/-! Ordinary decoded scalar contracts. Right shifts in the source
become division by a positive power of two. -/
private abbrev arg : SExpr := .name "a0"

def senderExpr : Choice → SExpr
  | .neither => .bin "+" arg arg
  | .zero => .bin "+" arg (.num 1)
  | .one => .bin "*" (.num 3) arg
  | .both => .bin "+" (.bin "+" arg arg) (.num 1)

def receiverExpr : Choice → SExpr
  | .neither => .bin "%" (.bin "/" (.bin "+" arg (.num 1)) (.num 2)) (.num 2)
  | .zero => .bin "%" (.bin "/" (.bin "*" (.num 3) arg) (.num 4)) (.num 2)
  | .one => .bin "/" (.bin "+" arg (.num 3)) (.num 4)
  | .both => .bin "/" arg (.num 2)

def scalar (arm : Bool) (limit frame : Nat) (reply : SExpr) : Contract :=
  { args := [("a0", .number)], bounds := [("a0", limit)], stack := frame,
    returns := some reply, hidden := ["a0"], arm64 := arm }

def emit (arm : Bool) (s : Choice) := scalar arm 2 0 (senderExpr s)
def read (arm : Bool) (r : Choice) := scalar arm 4 0 (receiverExpr r)
def echo (arm : Bool) := scalar arm 2 16 arg

variable {arm : Bool} {s r : Choice} {x : Bool} {i j t u : State}

private theorem out {limit frame a b : Nat} {e : SExpr}
    (post : (scalar arm limit frame e).post [] i t) (hx : input arm i = a)
    (rule : Value [] [("a0", .int a)] e (.int b)) : t.reg 0 = b := by
  have typed : Value [] ((scalar arm limit frame e).env i) e (.int (t.reg 0)) :=
    post.2.2.2.2.1 e rfl
  have env : (scalar arm limit frame e).env i = [("a0", .int a)] := by
    rw [← hx]; cases arm <;> rfl
  rw [env] at typed
  exact Int.ofNat_inj.mp (Val.int.inj (typed.unique rule))

theorem emitted (s : Choice) (x : Bool) :
    Value [] [("a0", .int x.toNat)] (senderExpr s) (.int (word (send s x))) := by
  refine ⟨3, ?_⟩
  cases s <;> cases x <;> rfl

theorem received (r : Choice) (m : Pair) :
    Value [] [("a0", .int (word m))] (receiverExpr r) (.int (receive r m).toNat) := by
  refine ⟨4, ?_⟩
  rcases m with ⟨y, tag⟩
  cases r <;> cases y <;> cases tag <;> rfl

theorem echo_value (post : (echo arm).post [] i t) : t.reg 0 = input arm i :=
  out post rfl ⟨1, rfl⟩

/-- If the two postconditions hold and the first result is passed on,
the argument is in range even when the final answer is wrong. -/
theorem contrary (first : (emit arm s).post [] i t) (hx : input arm i = x.toNat)
    (next : input arm j = t.reg 0) (last : (read arm r).post [] j u) :
    input arm j < 4 ∧ (u.reg 0 ≠ input arm i ↔ fails s r x = true) := by
  have mid := next.trans (out first hx (emitted s x))
  rw [out last mid (received r (send s x)), hx, mid, ← mismatch]
  have bound (m : Pair) : word m < 4 := by
    rcases m with ⟨v, b⟩; cases v <;> cases b <;> decide
  have ne (v w : Bool) : v.toNat ≠ w.toNat ↔ v ≠ w := by cases v <;> cases w <;> decide
  exact ⟨bound _, ne _ _⟩

open HelperDelivery (start High Execution)
variable {w : List Program} {p : Program} {n : Nat}

def Legal (w : List Program) (arm : Bool) (p : Program) (n : Nat) : Prop :=
  let st := start arm p n
  Loaded [] st ∧ (echo arm).clear w [] st ∧ (echo arm).pre p st

/-- The same ABI setup as for quadrupling. Replace its bound by the
bound of the new caller. No assumptions on the implementation enter. -/
theorem domain (high : High w) (fit : p.fits) : Legal w arm p n ↔ n < 2 := by
  have argReg : (echo arm).regOf "a0" = some (if arm then 0 else 7) := by cases arm <;> rfl
  have value := (HelperDelivery.site arm p n).1
  unfold input at value
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    rw [← value]
    exact h "a0" 2 (List.mem_singleton_self _) _ argReg
  intro h
  obtain ⟨loaded, clear, pc, regs, stack, top, fits, regions, outs, pairs, fixed, _, rest⟩ :=
    (HelperDelivery.domain (arm := arm) (x := n) high fit).mpr (by omega)
  refine ⟨loaded, clear, pc, regs, stack, top, fits, ?_, ?_, pairs, fixed, ?_, by cases arm <;> exact rest⟩
  · cases arm <;> exact regions
  · cases arm <;> exact outs
  intro name lim mem k hk
  have item : (name, lim) = ("a0", 2) := List.mem_singleton.mp mem
  cases item
  rw [argReg] at hk
  cases hk
  rwa [value]

def Answer (n : Nat) (t : State) : Prop := t.reg 0 = n ∧ t.rip = 3072 ∧ t.reg RSP = 2048

theorem answer (ok : Meets w [] (echo arm) [] p) (legal : Legal w arm p n)
    (run : Execution w arm p n t) : Answer n t := by
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP (ok _ legal.1 legal.2.1 legal.2.2) run
  obtain ⟨value, back, _, sp⟩ := HelperDelivery.site arm p n
  exact ⟨(echo_value post).trans value, post.1.trans back, post.2.1.trans sp⟩

theorem wrong (high : High w) (fit : p.fits) (small : n < 2)
    (run : Execution w arm p n t) (bad : t.reg 0 ≠ n) : ¬Meets w [] (echo arm) [] p :=
  fun ok => bad (answer ok ((domain high fit).mpr small) run).1

structure Service (w : List Program) (arm : Bool) (p : Program) : Prop where
  fit : p.fits
  meets : Meets w [] (echo arm) [] p
  quiet : TraceOk w [] (echo arm) [] p

theorem returns (service : Service w arm p) (high : High w) :
    (∃ t, Execution w arm p n t ∧ Legal w arm p n) ↔ n < 2 := by
  constructor
  · rintro ⟨_, _, h⟩; exact (domain high service.fit).mp h
  intro h
  have legal : Legal w arm p n := (domain high service.fit).mpr h
  obtain ⟨u, _, endAt⟩ := Reduction.returns (service.meets _ legal.1 legal.2.1 legal.2.2)
  exact ⟨_, endAt, legal⟩

/-- One run at zero identifies the ordered trace for both inputs. -/
theorem common (service : Service w arm p) (high : High w) (ref : Execution w arm p 0 t)
    (small : n < 2) (run : Execution w arm p n u) : Answer n u ∧ u.trace = t.trace := by
  have zero : Legal w arm p 0 := (domain high service.fit).mpr (by decide)
  have good : Legal w arm p n := (domain high service.fit).mpr small
  have same : (echo arm).traceAgree [] (start arm p n) (start arm p 0) := by
    cases arm <;> exact HelperDelivery.compare _ p n 0
  exact ⟨answer service.meets good run,
    (service.quiet _ _ good.1 good.2.1 good.2.2 zero.1 zero.2.1 zero.2.2
      same _ _ run ref).1⟩

structure Order where
  arm : Bool
  s : Choice
  r : Choice
  first : String
  second : String
  name : String

/-- The latest contract is first in the list used for lookup. -/
def Order.imports (o : Order) : List (String × Contract) :=
  [(o.second, read o.arm o.r), (o.first, emit o.arm o.s)]

def Order.tryProof (o : Order) (b : Fn) := verdictFrom [] [] o.imports [b]

/-- A comparison of one particular proof with the two commissions,
not a claim of completeness for proof search. -/
structure Trial (o : Order) (b : Fn) : Prop where
  name : b.name = o.name
  spec : b.contract = echo o.arm
  calls : b.code.filterMap (fun atPc => callTarget atPc.2) = [o.first, o.second]
  verdict : o.tryProof b = none ↔ fits o.s o.r = true

variable {o : Order} {b : Fn}

/-- Both entry promises, including trace obligations, are hypotheses.
The only function submitted for verification here is the caller. -/
theorem conditional (test : Trial o b)
    (good : Partners.Good pack take (Partners.left (boundary o.s)) (Partners.right (boundary o.r)))
    (client : Linked w [b])
    (first : Selected.Entry w [] [] o.first (emit o.arm o.s))
    (second : Selected.Entry w [] [] o.second (read o.arm o.r)) :
    ∃ p, findProgram w o.name = some p ∧ p.code = b.code ∧ Service w o.arm p := by
  have needed : ∀ n c, o.imports.lookup n = some c → Selected.Entry w [] [] n c := by
    intro n c h
    simp only [Order.imports, List.lookup_cons] at h
    split at h
    next e =>
      have hn : n = o.second := by simpa using e
      cases h; rwa [hn]
    split at h
    next e =>
      have hn : n = o.first := by simpa using e
      cases h; rwa [hn]
    cases h
  have passed : verdictFrom [] [] o.imports [b] = none := test.verdict.mpr ((agreement _ _).mp good)
  have done := Selected.provide needed client passed (List.mem_singleton_self b) (Selected.same _ _)
  obtain ⟨p, found, code, _⟩ := client b (List.mem_singleton_self _)
  obtain ⟨q, hit, fit, _, meets, quiet, _⟩ := done
  rw [found] at hit
  cases hit
  rw [test.spec] at meets quiet
  rw [test.name] at found
  exact ⟨p, found, code, fit, meets, quiet⟩

/-- All functions carry the table's feature hierarchy. Neither import
supplies instructions, annotations, feature requirements or proof. -/
def expected (tab : MachineTable) (o : Order) (b : Fn) : List Fn :=
  [{name := o.first, contract := emit o.arm o.s, features := tab.features},
   {name := o.second, contract := read o.arm o.r, features := tab.features}, b]

def matchesJob (tab : MachineTable) (o : Order) (b : Fn) (j : Job) : Bool :=
  j.defs.isEmpty && j.pieces.isEmpty && j.sections.size == 1 &&
    b.code.all (fun atPc => atPc.2.need.isNone) &&
    decide (j.fns = expected tab o b ∧ b.name = o.name ∧ b.contract = echo o.arm ∧
      b.piece = none ∧ b.places = [] ∧ b.checks = [] ∧ b.features = tab.features ∧
      [o.first, o.second, o.name].Nodup ∧ b.code.filterMap (fun atPc => callTarget atPc.2) = [o.first, o.second])

theorem tested {tab : MachineTable} {j : Job} (same : matchesJob tab o b j = true)
    (result : (o.tryProof b).isNone = fits o.s o.r) : Trial o b := by
  simp only [matchesJob, Bool.and_eq_true, decide_eq_true_eq] at same
  obtain ⟨_, _, name, spec, _, _, _, _, _, calls⟩ := same
  exact ⟨name, spec, calls, by rw [← result, Option.isNone_iff_eq_none]⟩

def digit : Choice → String
  | .neither => "0"
  | .zero => "1"
  | .one => "2"
  | .both => "3"

def Order.label (o : Order) := digit o.s ++ digit o.r

structure Names where
  name : String
  sends : Choice → String
  reads : Choice → String

private def four (a b c d : String) : Choice → String
  | .neither => a
  | .zero => b
  | .one => c
  | .both => d

def names (args : List String) : IO Names := do
  let [entry,a,b,c,d,e,f,g,h] := args | throw (IO.userError "expected nine contract symbols")
  unless args.eraseDups.length == 9 do throw (IO.userError "repeated contract symbol")
  return ⟨entry, four a b c d, four e f g h⟩

def order (ids : Names) (arm : Bool) (s r : Choice) : Order :=
  ⟨arm, s, r, ids.sends s, ids.reads r, ids.name⟩

/-- For negative controls borrow the caller proof with the same first
commission and receiver 3. No proof is attributed to a failing pair. -/
def load (tab : MachineTable) (dir : String) (o : Order) : IO { b : Fn // Trial o b } := do
  let path := dir ++ "/" ++ o.label ++ "/caller.statement"
  let cert := if fits o.s o.r then o.label else digit o.s ++ "3"
  let job ← IO.ofExcept (← Job.readPair tab path (dir ++ "/" ++ cert ++ "/caller.proof"))
  IO.ofExcept (job.checkSections (some o.name))
  let [_, _, b] := job.fns | throw (IO.userError "expected two imports and one caller")
  if same : matchesJob tab o b job = true then
    if h : (o.tryProof b).isNone = fits o.s o.r then return ⟨b, tested same h⟩
    else throw (IO.userError s!"conditional verdict differs for {o.label}")
  else throw (IO.userError s!"declarations or call sites differ for {o.label}")

/-- Cross all successful caller certificates with every pair of imports. -/
private def examine (ids : Names) (arm : Bool) (arch path root : String) : IO Unit := do
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
  let mut jobs : Array (Order × Fn) := #[]
  for s in choices do
    for r in choices do
      let o := order ids arm s r
      let ⟨b, _⟩ ← load tab (root ++ "/" ++ arch) o
      jobs := jobs.push (o, b)
  for (o, b) in jobs do
    let mut yes := #[]
    for (k, alt) in jobs do
      if fits k.s k.r && (o.tryProof { b with proof := alt.proof }).isNone then
        yes := yes.push k.label
    let errors := [false, true].filter (fails o.s o.r)
    let inputs := String.intercalate "," (errors.map fun x => toString x.toNat)
    IO.println s!"{arch} {o.label} {b.code.length} {if errors.isEmpty then "pass" else "wrong " ++ inputs} [{String.intercalate "," yes.toList}]"

def replay (args : List String) : IO Unit := do
  let root :: syms := args | throw (IO.userError "expected a caller directory")
  let ids ← names syms
  examine ids false "x86_64" "../core/x86.tab" root
  examine ids true "arm64" "../arm64/arm64.tab" root

end BitClient

#print axioms BitClient.sender
#print axioms BitClient.receiver
#print axioms BitClient.mismatch
#print axioms BitClient.agreement
#print axioms BitClient.emitted
#print axioms BitClient.received
#print axioms BitClient.echo_value
#print axioms BitClient.contrary
#print axioms BitClient.domain
#print axioms BitClient.answer
#print axioms BitClient.wrong
#print axioms BitClient.returns
#print axioms BitClient.common
#print axioms BitClient.conditional
#print axioms BitClient.tested
