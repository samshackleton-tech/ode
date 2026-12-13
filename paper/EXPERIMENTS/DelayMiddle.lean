import DelayCode
import DelayCaller

/-! The arithmetic between the counter's return and stack restoration. -/
namespace DelayMiddle
open Ode CallRuns DelayCode

variable {p : Program} {perm : Perm} {s : State} {arm : Bool}

def seen (p : Program) (n : Nat) (s : State) : State :=
  { s.plain with rip := p.base+n, trace := s.trace ++ [(s.rip, 0)] }

def write (p : Program) (n : Nat) (s : State) (r v : Nat) := setReg (seen p n s) r v

def diff (a b : Nat) := (a + (M64 - b%M64))%M64

def left10 (a : Nat) := (a <<< 10)%M64

def flags (s : State) (u : Nat → Nat) := { s with zf := u 1 != 0, cf := u 2 != 0 }

def take (z c : Bool) (a b : Nat) : Nat := if (if z || c then 1 else 0) != 0 then a else b

def tested (p : Program) (n : Nat) (s : State) (v : Nat) :=
  { seen p n s with zf := (if v%M64 = 64%M64 then 1 else 0) != 0,
                    cf := (if v%M64 < 64%M64 then 1 else 0) != 0 }

def selected (s : State) (r : Nat) : Nat :=
  take s.zf s.cf (s.reg r) (s.reg 0)

def appends (xs : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => xs
  | n+1 => appends xs n ++ []

private theorem same (xs : List (Nat × Nat)) (n : Nat) : appends xs n = xs := by
  induction n <;> simp_all [appends]

variable {u : Nat → Nat}

/-- A statement that touches no memory appends the empty list to the
trace. The instruction fetch remains. The equations below reduce the
actual row effects on an arbitrary incoming state. -/
theorem simple {i : Instr} {t : State} (pc : t.rip = p.base + i.next)
    (did : execP perm p i u s.plain = some (.next { t with trace := appends t.trace i.effect.length })) :
    advance p perm i s u = some t := by
  rw [same] at did
  unfold advance
  rw [did]
  exact ite_eq_left pc

/-- Identify the subtraction primitive for arbitrary operands before
reducing an immediate such as the one in the first subtraction. -/
private theorem bySub (a b : Nat) {v : Nat} (does : prim "sub64" [a, b] = some v) :
    diff a b = v := Option.some.inj does

private theorem x12 : advance p perm (move "r9" "rax" 15) s u =
    some (write p 15 s 9 (s.reg 0)) := simple rfl rfl

private theorem x15 : advance p perm (imm false "sub64" "r9" "0x1" 19) s u =
    some (flags (write p 19 s 9 (diff (s.reg 9) 1)) u) := by
  rw [bySub (s.reg 9) 1 rfl]
  exact simple rfl rfl

private theorem x19 : advance p perm (imm false "shl64" "r9" "10" 23) s u =
    some (flags (write p 23 s 9 (left10 (s.reg 9))) u) := simple rfl rfl

private theorem x23 : advance p perm (move "r8" "rbx" 26) s u =
    some (write p 26 s 8 (s.reg 3)) := simple rfl rfl

private theorem x26 : advance p perm (minusX "r8" "r9" 29) s u =
    some (flags (write p 29 s 8 (diff (s.reg 8) (s.reg 9))) u) := simple rfl rfl

private theorem x29 : advance p perm (number "r9" "0x401" 36) s u =
    some (write p 36 s 9 1025) := simple rfl rfl

private theorem x36 : advance p perm (minusX "r9" "r8" 39) s u =
    some (flags (write p 39 s 9 (diff (s.reg 9) (s.reg 8))) u) := simple rfl rfl

private theorem x39 : advance p perm (move "rax" "r9" 42) s u =
    some (write p 42 s 0 (s.reg 9)) := simple rfl rfl

private theorem x42 : advance p perm (cmp false) s u =
    some (tested p 46 s (s.reg 8)) := simple rfl rfl

private theorem x46 : advance p perm (number "r10" "0x0" 53) s u =
    some (write p 53 s 10 0) := simple rfl rfl

private theorem x53 : advance p perm (pick false) s u =
    some (write p 57 s 0 (selected s 10)) := simple rfl rfl

private theorem a24 : advance p perm (move "x8" "x0" 28) s u =
    some (write p 28 s 8 (s.reg 0)) := simple rfl rfl

private theorem a28 : advance p perm (imm true "sub64" "x8" "0x1" 32) s u =
    some (write p 32 s 8 (diff (s.reg 8) 1)) := by
  rw [bySub (s.reg 8) 1 rfl]
  exact simple rfl rfl

private theorem a32 : advance p perm (imm true "shl64" "x8" "0xa" 36) s u =
    some (write p 36 s 8 (left10 (s.reg 8))) := simple rfl rfl

private theorem a36 : advance p perm (minusA "x9" "x19" "x8" 40) s u =
    some (write p 40 s 9 (diff (s.reg 19) (s.reg 8))) := simple rfl rfl

private theorem a40 : advance p perm (number "x8" "0x401" 44) s u =
    some (write p 44 s 8 1025) := simple rfl rfl

private theorem a44 : advance p perm (minusA "x8" "x8" "x9" 48) s u =
    some (write p 48 s 8 (diff (s.reg 8) (s.reg 9))) := simple rfl rfl

private theorem a48 : advance p perm (move "x0" "x8" 52) s u =
    some (write p 52 s 0 (s.reg 8)) := simple rfl rfl

private theorem a52 : advance p perm (cmp true) s u =
    some (tested p 56 s (s.reg 9)) := simple rfl rfl

private theorem a56 : advance p perm (number "x12" "0x0" 60) s u =
    some (write p 60 s 12 0) := simple rfl rfl

private theorem a60 : advance p perm (pick true) s u =
    some (write p 64 s 0 (selected s 12)) := simple rfl rfl

/-- Reduce word subtraction to natural subtraction only in range. -/
theorem subtract {a b : Nat} (small : a < M64) (ok : b ≤ a) : diff a b % M64 = a-b := by
  unfold diff
  rw [Nat.mod_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ok small),
    show a + (M64 - b) = a-b + M64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem pickLeft (r : Nat) :
    take ((if r = 64 then 1 else 0) != 0) ((if r < 64 then 1 else 0) != 0) 0 (1025-r) % M64 =
      BlakeMove.wait r := by
  have fits : 1025-r < M64 := by unfold M64; omega
  rcases Nat.lt_trichotomy r 64 with h | h | h
  · simp [take, BlakeMove.wait, h, Nat.ne_of_lt h, Nat.le_of_lt h]
  · subst r; decide
  · simp [take, BlakeMove.wait, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h),
      Nat.not_le_of_gt h, Nat.mod_eq_of_lt fits]

def saved (arm : Bool) := if arm then 19 else 3

def fetches (p : Program) (arm : Bool) : List (Nat × Nat) :=
  let pcs := if arm then [24,28,32,36,40,44,48,52,56,60] else [12,15,19,23,26,29,36,39,42,46,53]
  pcs.map fun j => (p.base+j, 0)

open DelayMath (pending)

structure Effect (p : Program) (arm : Bool) (s t : State) : Prop where
  rip : t.rip = p.base + restore arm
  mem : t.mem = s.mem
  vec : t.vec = s.vec
  data : t.data = s.data
  trace : t.trace = s.trace ++ fetches p arm
  reg : ∀ r,
    let k := pending (s.reg (saved arm)) (s.reg 0)
    t.reg r = if r = 0 then BlakeMove.wait k
      else if r = (if arm then 12 else 10) then 0
      else if r = (if arm then 8 else 9) then 1025-k
      else if r = (if arm then 9 else 8) then k
      else s.reg r

theorem arithmetic (input : s.reg (saved arm) < M64) (pc : s.rip = p.base + resume arm)
    (fit : DelayMath.Fits (s.reg (saved arm)) (s.reg 0)) (perm : Perm) (us : Choices) :
    ∃ t, line p perm (middle arm) s us = some t ∧ Effect p arm s t := by
  obtain ⟨positive, fq, _, fb, le, fr, cap, fl⟩ := fit
  rw [show BlakeClient.limit = M64 from rfl] at fq fr fl
  have below : 1025 < M64 := by decide
  have dec := subtract fq positive
  have shift : left10 (s.reg 0 - 1) % M64 = DelayMath.base (s.reg 0) := by
    unfold left10
    rw [Nat.mod_mod, Nat.shiftLeft_eq, show 2^10 = 1024 from rfl]
    exact Nat.mod_eq_of_lt fb
  have current : diff (s.reg (saved arm)) (DelayMath.base (s.reg 0)) % M64 =
      pending (s.reg (saved arm)) (s.reg 0) := subtract input le
  have left := subtract below cap
  have q := Nat.mod_eq_of_lt fq
  have n := Nat.mod_eq_of_lt input
  have r := Nat.mod_eq_of_lt fr
  have k := Nat.mod_eq_of_lt fl
  have c := Nat.mod_eq_of_lt below
  have h := Nat.mod_eq_of_lt (by decide : 64 < M64)
  have z := Nat.mod_eq_of_lt (by decide : 0 < M64)
  cases arm <;> simp only [saved, Bool.false_eq_true, ↓reduceIte] at n current left r k
  · simp only [middle, Bool.false_eq_true, ↓reduceIte, line, Option.bind_some,
      x12, x15, x19, x23, x26, x29, x36, x39, x42, x46, x53]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [flags, write, tested, setReg, seen, State.plain, pc, resume, fetches]
    · intro j
      simp [flags, write, tested, setReg, selected, seen, State.plain, saved,
        q, dec, shift, n, current, z, c, h, left, k, r, pickLeft]
      simp (config := { contextual := true })
  · simp only [middle, ↓reduceIte, line, Option.bind_some,
      a24, a28, a32, a36, a40, a44, a48, a52, a56, a60]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [write, tested, setReg, seen, State.plain, pc, resume, fetches]
    · intro j
      simp [write, tested, setReg, selected, seen, State.plain, saved,
        q, dec, shift, current, z, c, h, left, k, r, pickLeft]
      simp (config := { contextual := true })

variable {t : State}

theorem Effect.sp (e : Effect p arm s t) : t.reg RSP = s.reg RSP := by
  rw [e.reg]; cases arm <;> rfl

theorem Effect.kept (e : Effect p arm s t) :
    ∀ j ∈ (DelayCaller.wait arm).keeps, t.reg j = s.reg j := by
  have outside : ∀ j ∈ (DelayCaller.wait arm).keeps,
      j ≠ 0 ∧ j ≠ (if arm then 12 else 10) ∧ j ≠ (if arm then 8 else 9) ∧
        j ≠ (if arm then 9 else 8) := by cases arm <;> decide
  intro j mem
  obtain ⟨a, b, c, d⟩ := outside j mem
  simp [e.reg, a, b, c, d]

theorem Effect.small (e : Effect p arm s t) (small : ∀ j, s.reg j < M64)
    (fit : DelayMath.Fits (s.reg (saved arm)) (s.reg 0)) : ∀ j, t.reg j < M64 := by
  obtain ⟨_, _, _, _, _, bound, _⟩ := fit
  change pending (s.reg (saved arm)) (s.reg 0) < M64 at bound
  have high : 1025 < M64 := by decide
  intro j
  have := small j
  rw [e.reg]
  simp only [BlakeMove.wait]
  repeat' first | split | omega

/-- Even before assuming the counter's promise, the machine calculation
has exactly the same alternatives as the numerical argument. -/
theorem Effect.choices (e : Effect p arm s t) {n q : Nat}
    (held : s.reg (saved arm) = n) (reply : s.reg 0 = q) (word : n < M64)
    (fit : DelayMath.Fits n q) : t.reg 0 = DelayMath.expected n ↔
    q = DelayMath.chunks n ∨ (1024 < n ∧ n % 1024 = 1 ∧ q+1 = DelayMath.chunks n) := by
  rw [← DelayMath.choices word, DelayMath.Works, and_iff_right fit, e.reg]
  simp only [held, reply, ite_true]

theorem Effect.answer (e : Effect p arm s t) {n : Nat} (held : s.reg (saved arm) = n)
    (q : s.reg 0 = DelayMath.chunks n) (word : n < M64) : t.reg 0 = DelayMath.expected n := by
  exact (e.choices held q word (DelayMath.correct word).1.1).mpr (.inl rfl)

end DelayMiddle

#print axioms DelayMiddle.subtract
#print axioms DelayMiddle.arithmetic
#print axioms DelayMiddle.Effect.sp
#print axioms DelayMiddle.Effect.kept
#print axioms DelayMiddle.Effect.small
#print axioms DelayMiddle.Effect.choices
#print axioms DelayMiddle.Effect.answer
