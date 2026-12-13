import CountClient
import FirstCall

/-! The code through the first call. The predicates compare complete
decoded instructions, including bindings and fall-through offsets. -/
namespace CountEntry
open Ode FirstCall
open ContractFirst (input)
open HelperDelivery (start)
open BlakeClient (limit)
open BlakeCount (index)

private def mov (toReg fromReg : String) (next : Nat) : Instr :=
  ⟨[.set (.name "D") (.name "S")], [("S", fromReg), ("D", toReg)], next, none⟩

private def zero (letter reg : String) (next : Nat) : Instr :=
  ⟨[.set (.name "zf") (.call "equal" [.name letter, .name "I"]),
    .set (.name "cf") (.call "below" [.name letter, .name "I"])],
   [("I", "0x0"), (letter, reg)], next, none⟩

private def one (reg : String) (next : Nat) : Instr :=
  ⟨[.set (.name "D") (.name "I")], [("I", "0x1"), ("D", reg)], next, none⟩

private def subX (reg k : String) (next : Nat) : Instr :=
  ⟨[.set (.name "D") (.call "sub64" [.name "D", .name "I"]),
    .set (.name "zf") (.name "unknown"), .set (.name "cf") (.name "unknown")],
   [("I", k), ("D", reg)], next, none⟩

private def frame := subX "rsp" "0x8" 4

private def frameArm : Instr :=
  ⟨[.set (.name "sp") (.call "sub64" [.name "sp", .name "I"])], [("I", "0x10")], 4, none⟩

private def save : Instr :=
  ⟨[.set (.call "mem64" [.call "on16" [.name "sp"], .name "N"]) (.name "S")],
    [("N", "0x0"), ("S", "x30")], 8, none⟩

private def copy (arm : Bool) := if arm then mov "x8" "x0" 12 else mov "r9" "rdi" 7

private def compare (arm : Bool) := if arm then zero "S" "x0" 16 else zero "D" "rdi" 11

private def loadOne (arm : Bool) := if arm then one "x12" 20 else one "r10" 18

private def pick (arm : Bool) : Instr :=
  if arm then
    ⟨[.set (.name "D") (.call "select" [.name "zf", .name "S", .name "P"])],
      [("P", "x8"), ("S", "x12"), ("D", "x8")], 24, none⟩
  else
    ⟨[.set (.name "D") (.call "select" [.name "zf", .name "S", .name "D"])],
      [("S", "r10"), ("D", "r9")], 22, none⟩

private def subtract (arm : Bool) : Instr :=
  if arm then
    ⟨[.set (.name "D") (.call "sub64" [.name "S", .name "I"])],
      [("I", "0x1"), ("S", "x8"), ("D", "x8")], 28, none⟩
  else subX "r9" "0x1" 26

private def pass (arm : Bool) := if arm then mov "x0" "x8" 32 else mov "rdi" "r9" 29

private def transfer (arm : Bool) (name : String) : Instr :=
  if arm then ⟨[.callLink (.name "I") "x30"], [("I", name)], 36, none⟩
  else ⟨[.call (.name "I")], [("I", name)], 34, none⟩

private def body (arm : Bool) (dep : String) :=
  [copy arm, compare arm, loadOne arm, pick arm, subtract arm, pass arm, transfer arm dep]

/-- Check each instruction at the address where the machine will fetch
it. Equality covers the effect, operands, next offset and feature. -/
def begins (p : Program) : Nat → List Instr → Bool
  | _, [] => true
  | offset, i :: rest => decide (p.fetch (p.base + offset) = some i) && begins p i.next rest

variable {arm : Bool} {p q : Program} {dep : String} {n : Nat}

def matchesCode (p : Program) (arm : Bool) (dep : String) :=
  begins p 0 (if arm then frameArm :: save :: body true dep else frame :: body false dep)

def Frame (s : State) := s.reg RSP = 2032 ∧ ∀ r, s.reg r < M64

def Query (arm : Bool) (p q : Program) (n : Nat) (a : State) (i : Instr) :=
  let entry := afterCallP p q i a
  a.rip = p.base + (if arm then 32 else 29) ∧
  i.next = (if arm then 36 else 34) ∧ entry.rip = q.base ∧
  entry.reg RSP = (if arm then 2032 else 2024) ∧ input arm entry = index n ∧
  callLink i = (if arm then some LINK else none) ∧ Frame a

private def tmp (arm : Bool) := if arm then 8 else 9
private def unitReg (arm : Bool) := if arm then 12 else 10
private def flag (x : Nat) : Bool := ((if x % M64 = 0 then 1 else 0 : Nat) != 0)
private def choice (z : Bool) (x y : Nat) := if ((if z then 1 else 0 : Nat) != 0) then x else y
private def subOne (n : Nat) := ((n + (M64-1)) % M64) % M64

/-- Keep the facts needed at the next instruction, for all values of u. -/
private def Change (p : Program) (s : State) (i : Instr) (post : State → Prop) :=
  callTarget i = none ∧ tailTarget i = none ∧
  ∀ u, ∃ t, execP Perm.all p i u s = some (.next t) ∧ t.rip = p.base+i.next ∧
    t.reg RSP = s.reg RSP ∧ (∀ r, t.reg r = s.reg r ∨ t.reg r < M64) ∧ post t

section
attribute [local simp] Change callTarget tailTarget execP execAllP execStmt isUnknown value values
  prim memSize setReg notedP isNumberLetter flagVal regOf isRegisterLetter regIndex indexOf
  regNames regNamesArm List.lookup tmp unitReg input RSP M64

private theorem readZero : readInt "0x0" = some 0 := by decide
private theorem readOne : readInt "0x1" = some 1 := by decide
attribute [local simp] readZero readOne

private theorem copied (p : Program) (s : State) (arm : Bool) : Change p s (copy arm) fun t =>
    input arm t = input arm s ∧ t.reg (tmp arm) = input arm s % M64 := by
  cases arm <;> simp [copy, mov]
  all_goals intro r; split <;> omega

private theorem compared (p : Program) (s : State) (arm : Bool) : Change p s (compare arm) fun t =>
    t.zf = flag (input arm s) ∧ t.reg (tmp arm) = s.reg (tmp arm) := by
  cases arm <;> simp [compare, zero, flag] <;> rfl

private theorem loaded (p : Program) (s : State) (arm : Bool) : Change p s (loadOne arm) fun t =>
    t.zf = s.zf ∧ t.reg (tmp arm) = s.reg (tmp arm) ∧ t.reg (unitReg arm) = 1 := by
  cases arm <;> simp [loadOne, one]
  all_goals intro r; split <;> omega

private theorem picked (p : Program) (s : State) (arm : Bool) : Change p s (pick arm) fun t =>
    t.reg (tmp arm) = choice s.zf (s.reg (unitReg arm)) (s.reg (tmp arm)) % M64 := by
  cases arm <;> simp [pick, choice]
  all_goals intro r; repeat' first | split | omega

private theorem reduced (p : Program) (s : State) (arm : Bool) : Change p s (subtract arm) fun t =>
    t.reg (tmp arm) = subOne (s.reg (tmp arm)) := by
  cases arm <;> simp [subtract, subX, subOne]
  all_goals intro r; split <;> omega

private theorem passed (p : Program) (s : State) (arm : Bool) : Change p s (pass arm) fun t =>
    input arm t = s.reg (tmp arm) % M64 := by
  cases arm <;> simp [pass, mov]
  all_goals intro r; split <;> omega

private theorem enter (p : Program) (n : Nat) (arm : Bool) (hn : n < limit) (u : Nat → Nat) :
    ∃ s, execP Perm.all p (if arm then frameArm else frame) u (start arm p n).plain = some (.next s) ∧
      s.rip = p.base + 4 ∧ Frame s ∧ input arm s = n := by
  have eight : readInt "0x8" = some 8 := by decide
  have sixteen : readInt "0x10" = some 16 := by decide
  unfold limit at hn
  cases arm <;> simp [Frame, frame, subX, frameArm, start, State.plain, LINK, eight, sixteen]
  all_goals intro r; repeat' first | split | omega

private theorem saveLink (p : Program) (s : State) (sp : s.reg RSP = 2032) :
    Change p s save (fun t => input true t = input true s) := by
  change s.reg 4 = 2032 at sp
  simp [save, sp, Perm.all, allowed, sumList]

end

private theorem nextStep {i : Instr} {rest : List Instr} {offset k : Nat} {s : State}
    {Q : State → Instr → Prop} {post : State → Prop}
    (code : begins p offset (i :: rest) = true) (here : s.rip = p.base + offset)
    (valid : Frame s) (ins : Change p s i post)
    (next : ∀ t : State, begins p i.next rest = true → t.rip = p.base + i.next →
      Frame t → post t → Forces p dep Q k t) : Forces p dep Q (k+1) s := by
  rw [begins, Bool.and_eq_true, decide_eq_true_eq] at code
  refine ⟨i, here.symm ▸ code.1, ins.1, ins.2.1, ?_⟩
  intro u
  obtain ⟨t, run, pc, sp, regs, ok⟩ := ins.2.2 u
  refine ⟨t, run, next t code.2 pc ⟨sp.trans valid.1, ?_⟩ ok⟩
  intro r
  rcases regs r with eq | lt
  · rw [eq]; exact valid.2 r
  · exact lt

private theorem getIndex (hn : n < limit) :
    subOne (choice (flag n) 1 (n % M64) % M64) % M64 = index n := by
  have small : n < M64 := hn
  simp only [subOne, choice, flag, Nat.mod_eq_of_lt small, Nat.mod_mod]
  by_cases h : n = 0
  · subst n; decide
  · simp [h, index, Nat.mod_eq_of_lt small]
    unfold M64 at *; omega

private theorem arrive (s : State) (pc : s.rip = p.base + (pass arm).next)
    (stack : Frame s) (arg : input arm s = index n) :
    Query arm p q n s (transfer arm dep) := by
  cases arm
  · exact ⟨pc, rfl, rfl, congrArg (· - 8) stack.1, arg, rfl, stack⟩
  · exact ⟨pc, rfl, rfl, stack.1, arg, rfl, stack⟩

private theorem mainPart {offset : Nat} (s : State) (pc : s.rip = p.base + offset)
    (stack : Frame s) (arg : input arm s = n) (small : n < limit)
    (code : begins p offset (body arm dep) = true) : Forces p dep (Query arm p q n) 6 s := by
  refine nextStep code pc stack (copied p s arm) ?_
  rintro a ca pa sa ⟨inputA, workA⟩
  refine nextStep ca pa sa (compared p a arm) ?_
  rintro b cb pb sb ⟨zeroB, workB⟩
  refine nextStep cb pb sb (loaded p b arm) ?_
  rintro c cc pc' sc ⟨zeroC, workC, oneC⟩
  refine nextStep cc pc' sc (picked p c arm) ?_
  intro e ce pe se workE
  refine nextStep ce pe se (reduced p e arm) ?_
  intro f cf pf sf workF
  refine nextStep cf pf sf (passed p f arm) ?_
  intro t last pt st value
  rw [begins, Bool.and_eq_true, decide_eq_true_eq] at last
  refine ⟨transfer arm dep, ?_, ?_, arrive t pt st ?_⟩
  · rw [pt]; exact last.1
  · cases arm <;> rfl
  · simp only [value, workF, workE, zeroC, zeroB, inputA, oneC, workC, workB, workA, arg,
      getIndex small]

def distance (arm : Bool) := if arm then 8 else 7

theorem atCall (q : Program) (ok : matchesCode p arm dep = true) (small : n < limit) :
    Forces p dep (Query arm p q n) (distance arm) (start arm p n).plain := by
  cases arm
  · change begins p 0 (frame :: body false dep) = true at ok
    rw [begins, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨frame, ok.1, rfl, rfl, ?_⟩
    intro u
    obtain ⟨s, eq, pc, sp, arg⟩ := enter p n false small u
    exact ⟨s, eq, mainPart s pc sp arg small ok.2⟩
  · change begins p 0 (frameArm :: save :: body true dep) = true at ok
    rw [begins, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨frameArm, ok.1, rfl, rfl, ?_⟩
    intro u
    obtain ⟨s, eq, pc, sp, arg⟩ := enter p n true small u
    refine ⟨s, eq, nextStep ok.2 pc sp (saveLink p s sp.1) ?_⟩
    intro t more pc' stack same
    exact mainPart t pc' stack (same.trans arg) small more

open CountClient (required)
open HelperDelivery (High)

variable {s r : State} {i : Instr} {d : Nat} {w : List Program}

private theorem transferred (p q : Program) (i : Instr) (s : State) :
    afterCallP p q i s = (afterCall p q i s).plain := by
  rw [← afterCallP_plain]
  unfold afterCallP
  split <;> rfl

/-- At the supplier, not just before the transfer. -/
theorem legal (small : n < limit) (high : High w) (caller : p.fits) (supplier : q.fits)
    (fetch : p.fetch s.rip = some i) (facts : Query arm p q n s i) :
    let e := afterCallP p q i s
    Loaded [] e ∧ (required arm d).clear w [] e ∧ (required arm d).pre q e ∧
      (required arm d).backTo e = p.base + i.next := by
  obtain ⟨_, _, pc, sp, arg, link, valid⟩ := facts
  have hl : callLink i = (required arm d).link := link
  have regs (k : Nat) : (afterCallP p q i s).reg k < M64 := by
    rw [transferred]; exact afterCall_small hl valid.2 k
  have fit : p.base + i.next < M64 := by
    unfold Program.fetch at fetch
    split at fetch
    · cases fetch
    · exact caller _ (lookup_mem fetch)
  have size : (required arm d).slot = (if arm then 0 else 8) := rfl
  have slot : (required arm d).slot ≤ s.reg RSP := by
    rw [valid.1, size]; cases arm <;> decide
  refine ⟨by simp [Loaded], ?_, BitPromise.pre.mpr ⟨pc, regs, ?_, supplier, ?_, ?_⟩, ?_⟩
  · intro a occupied
    have above : 4096 ≤ a := by
      rcases occupied with data | ⟨g, mem, _, _, _, _⟩
      · simp [inPieces] at data
      · have := high g mem; omega
    have outs : (required arm d).outs = [] := by cases arm <;> rfl
    have room : (required arm d).stackAt (afterCallP p q i s) = 0 := rfl
    simp only [Contract.inFrame, Contract.inOut, outs, sp, room, size]
    cases arm <;> simp <;> omega
  · rw [sp]; cases arm <;> decide
  · rw [arg]; exact (BlakeCount.image _).mp ⟨n, small, rfl⟩
  · rw [sp]; cases arm <;> decide
  · rw [transferred]; exact afterCall_back hl fit slot

/-- The return goes to the instruction after this call. This reads the
supplier's result before the caller adds one. -/
theorem resume (pos : 0 < d) (small : n < limit) (high : High w) (fit : p.fits)
    (given : Selected.Entry w [] [] dep (required arm d)) (found : findProgram w dep = some q)
    (fetch : p.fetch s.rip = some i) (facts : Query arm p q n s i)
    (inside : EndsP w q (afterCallP p q i s) r) :
    r.rip = p.base + i.next ∧ r.reg RSP = 2032 ∧ r.reg 0 = index n / d := by
  obtain ⟨g, hit, size, _, meets, _⟩ := given
  rw [found] at hit
  cases hit
  obtain ⟨loaded, clear, pre, back⟩ := legal (d := d) small high fit size fetch facts
  have ran : EndsP w q (afterCallP p q i s).plain r := by
    rw [transferred] at inside ⊢
    exact inside
  obtain ⟨u, post, rfl⟩ := runsPlain_endsP (meets _ loaded clear pre) ran
  obtain ⟨_, _, _, sp, arg, _⟩ := facts
  refine ⟨post.1.trans back, post.2.1.trans ?_, ?_⟩
  · rw [sp]; cases arm <;> rfl
  · have got := BitPromise.result post
    rw [arg] at got
    exact Int.ofNat_inj.mp (Val.int.inj (got.unique (CountClient.requested pos _)))

end CountEntry

#print axioms CountEntry.atCall
#print axioms CountEntry.legal
#print axioms CountEntry.resume
