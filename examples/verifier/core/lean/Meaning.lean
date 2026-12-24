import Tables
/-!
# What an operation does, and what it means to keep a contract

`fn_code` takes an instruction for one of 25 operations, a word `op + 2^8 x + 2^16 y + 2^24 z`. Here is what each does, to sixteen
registers and 32 slots of stack, and what can be observed of it. `test_fn_code.py` asks the same of the instruction tables, whose
rows are run on processors.
-/

namespace OdeVerify

notation "W64" => (18446744073709551616 : Nat)

/-- The state between two instructions. -/
structure M where
  g : Nat → Nat               -- registers 0..15
  sp : Nat                    -- the stack pointer, in slots of 8 bytes: 32 at entry, one less for each slot in use
  sl : Nat → Nat              -- the slots 0..31
  fl : Option (Nat × Nat)     -- the two numbers compared last; none: nothing is known of the flags

/-- What an observer sees. -/
inductive Ev where
  | at (pc : Nat)             -- an instruction is run
  | slot (i : Nat)            -- a slot of the stack is read or written
  | call (given : List Nat)   -- another function runs, whose own trace depends on these numbers alone
  deriving DecidableEq

def upd (f : Nat → Nat) (i v : Nat) : Nat → Nat := fun j => if j = i then v else f j

@[simp] theorem upd_same (f : Nat → Nat) (i v : Nat) : upd f i v i = v := by simp [upd]
theorem upd_other (f : Nat → Nat) {i j : Nat} (v : Nat) (h : j ≠ i) : upd f i v j = f j := by simp [upd, h]
theorem upd_lt {f : Nat → Nat} {i v b : Nat} (hf : ∀ j, f j < b) (hv : v < b) (j : Nat) : upd f i v j < b := by unfold upd; split; exact hv; exact hf j

/-- `x KIND y`: 1 equal, 2 not equal, 3 below, 4 not above, 5 above, 6 not below. -/
def holds (kind x y : Nat) : Bool :=
  if kind = 1 then x == y else if kind = 2 then x != y else if kind = 3 then decide (x < y) else if kind = 4 then decide (x ≤ y)
  else if kind = 5 then decide (y < x) else decide (y ≤ x)

theorem holds_rel {kind : Nat} (h1 : 1 ≤ kind) (h6 : kind ≤ 6) (x y : Nat) : holds kind x y = true ↔ Rel kind x y := by
  have : kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 := by omega
  unfold Rel holds
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- An operation that neither branches nor calls nor returns; none: it cannot be done. -/
def plain (op x y z : Nat) (m : M) : Option M :=
  let d := x % 16
  let a := m.g (y % 16)
  let b := m.g (z % 16)
  if op = 1 then some { m with g := upd m.g d z }
  else if op = 3 then some { m with g := upd m.g d a }
  else if op = 6 then some { m with g := upd m.g d (a ^^^ b), fl := none }
  else if op = 7 then some { m with g := upd m.g d (a &&& b), fl := none }
  else if op = 8 then some { m with g := upd m.g d (a ||| b), fl := none }
  else if op = 9 then m.fl.map fun f => { m with g := upd m.g d (if holds (z % 256) f.1 f.2 then a else m.g (z / 256 % 16)) }
  else if op = 10 then some { m with fl := some (m.g d, a) }
  else if op = 12 then if m.sp = 0 then none else some { m with sp := m.sp - 1, sl := upd m.sl (m.sp - 1) (m.g d) }
  else if op = 13 then if m.sp < 32 then some { m with g := upd m.g d (m.sl m.sp), sp := m.sp + 1 } else none
  else if op = 14 then if m.sp + y < 32 then some { m with sl := upd m.sl (m.sp + y) (m.g d) } else none
  else if op = 15 then if m.sp + y < 32 then some { m with g := upd m.g d (m.sl (m.sp + y)) } else none
  else if op = 16 then if x ≤ m.sp then some { m with sp := m.sp - x, fl := none } else none
  else if op = 17 then if m.sp + x ≤ 32 then some { m with sp := m.sp + x, fl := none } else none
  else if op = 24 then some { m with fl := some (m.g d, z) }
  else if op = 25 then some { m with g := upd m.g d ((a + z) % W64), fl := none }
  else if op = 26 then some { m with g := upd m.g d ((a + W64 - z) % W64), fl := none }
  else if op = 27 then some { m with g := upd m.g d ((a + b) % W64), fl := none }
  else if op = 28 then some { m with g := upd m.g d ((a + W64 - b) % W64), fl := none }
  else if op = 29 then some m
  else none

/-- The slot it reads or writes. -/
def touched (op y : Nat) (m : M) : List Ev :=
  if op = 12 then [.slot (m.sp - 1)] else if op = 13 then [.slot m.sp] else if op = 14 ∨ op = 15 then [.slot (m.sp + y)] else []

/-- A function and what it runs among. -/
structure Fn where
  mach : Nat                  -- 62: x86-64; 183: AArch64
  prog : List Nat             -- a table of its operations,
  n : Nat                     -- and how many
  own : List Nat              -- its contract, as `fn_contract` records it,
  cal : List Nat              -- and that of the function it calls

def Fn.op (E : Fn) (pc : Nat) : Nat := words.at E.prog pc % 256
def Fn.x (E : Fn) (pc : Nat) : Nat := words.at E.prog pc / 256 % 256
def Fn.y (E : Fn) (pc : Nat) : Nat := words.at E.prog pc / 65536 % 256
def Fn.z (E : Fn) (pc : Nat) : Nat := words.at E.prog pc / 16777216

/-! ## What a contract says of the machine -/

/-- The register of parameter k. -/
def param (mach k : Nat) : Nat := fn_contract.arg_reg mach k

/-- The arguments are in the ranges of the contract `c`. -/
def InRange (mach : Nat) (c : List Nat) (m : M) : Prop :=
  ∀ k, k < 4 → words.at c (12 + 4 * k + 1) ≠ 0 →
    words.at c (12 + 4 * k + 2) % 1099511627776 ≤ m.g (param mach k) ∧ m.g (param mach k) ≤ words.at c (12 + 4 * k + 3) % 1099511627776

/-- What the contract `c` says is returned, for the arguments in `m`. -/
def Result (mach : Nat) (c : List Nat) (m : M) : Nat :=
  if words.at c 3 = 0 then words.at c 4 % 1099511627776 else m.g (param mach (words.at c 4 % 4))

/-- The arguments that may show in the trace; 0 for one that may not. -/
def shown (mach : Nat) (c : List Nat) (m : M) : List Nat :=
  (List.range 4).map fun k => if words.at c (12 + 4 * k) = 0 then 0 else m.g (param mach k)

/-- The stack that the contract allows, in bytes, and one more. -/
def stack1 (c : List Nat) : Nat := words.at c 5

/-- When the function called has returned. It has kept its contract and what a function has to keep; its stack was below this one's. -/
structure Called (E : Fn) (m m' : M) : Prop where
  sp : m'.sp = m.sp
  slots : ∀ i, m.sp ≤ i → m'.sl i = m.sl i
  kept : ∀ r, r < 16 → cfg_verify.outlives_call E.mach r = 1 → m'.g r = m.g r
  result : m'.g 0 = Result E.mach E.cal m
  small : (∀ r, m'.g r < W64) ∧ ∀ i, m'.sl i < W64

/-- One instruction that goes on: what is seen of it, where it goes on, and the state there. -/
inductive Goes (E : Fn) (pc : Nat) (m : M) : List Ev → Nat → M → Prop where
  | plain {m' : M} : plain (E.op pc) (E.x pc) (E.y pc) (E.z pc) m = some m' → Goes E pc m (.at pc :: touched (E.op pc) (E.y pc) m) (pc + 1) m'
  | branch {f : Nat × Nat} : E.op pc = 20 → m.fl = some f → Goes E pc m [.at pc] (if holds (E.x pc) f.1 f.2 then E.y pc else E.z pc) m
  | jump : E.op pc = 22 → Goes E pc m [.at pc] (E.x pc) m
  | call {m' : M} : E.op pc = 23 → Called E m m' → Goes E pc m [.at pc, .call (shown E.mach E.cal m)] (pc + 1) m'

/-- The instruction can be run, and stays within the function's stack. -/
def Can (E : Fn) (pc : Nat) (m : M) : Prop :=
  if E.op pc = 20 then m.fl ≠ none
  else if E.op pc = 22 then True
  else if E.op pc = 23 then
    InRange E.mach E.cal m ∧ 8 * (32 - m.sp) + cfg_verify.link_bytes E.mach + stack1 E.cal % 1099511627776 ≤ stack1 E.own
  else ∃ m', plain (E.op pc) (E.x pc) (E.y pc) (E.z pc) m = some m' ∧ 8 * (32 - m'.sp) < stack1 E.own

/-- From here every run comes to a return, of whose state Q holds, and never to an instruction that is not there or cannot be run. -/
inductive Safe (E : Fn) (Q : M → Prop) : Nat → M → Prop where
  | back {pc : Nat} {m : M} : pc < E.n → E.op pc = 18 → Q m → Safe E Q pc m
  | on {pc : Nat} {m : M} : pc < E.n → E.op pc ≠ 18 → Can E pc m → (∀ t pc' m', Goes E pc m t pc' m' → Safe E Q pc' m') → Safe E Q pc m

/-- A run from here to a return: what is seen of it, and the state at its end. -/
inductive Run (E : Fn) : Nat → M → List Ev → M → Prop where
  | back {pc : Nat} {m : M} : E.op pc = 18 → Run E pc m [.at pc] m
  | on {pc pc' : Nat} {m m' m'' : M} {t t' : List Ev} : E.op pc ≠ 18 → Goes E pc m t pc' m' → Run E pc' m' t' m'' → Run E pc m (t ++ t') m''

/-- At the function's entry. -/
structure Entry (E : Fn) (m : M) : Prop where
  sp : m.sp = 32
  small : (∀ r, m.g r < W64) ∧ ∀ i, m.sl i < W64
  args : InRange E.mach E.own m

/-- At its return: `m0` is the state at its entry. -/
structure Back (E : Fn) (m0 m : M) : Prop where
  sp : m.sp = 32
  kept : ∀ r, r < 16 → cfg_verify.is_kept E.mach r = 1 → m.g r = m0.g r
  result : m.g 0 = Result E.mach E.own m0

/-- **The function keeps its contract, if the one it calls does.** For all arguments that the contract allows it returns, with the
result and the registers as the contract says, and within its stack. Two runs whose arguments agree in all that may show in the
trace look the same, and give the same result if the contract lets the result show. -/
def Keeps (E : Fn) : Prop :=
  (∀ m, Entry E m → Safe E (Back E m) 0 m) ∧
  ∀ m m', Entry E m → Entry E m' → shown E.mach E.own m = shown E.mach E.own m' →
    ∀ t e t' e', Run E 0 m t e → Run E 0 m' t' e' → t = t' ∧ (words.at E.own 8 % 2 = 1 → e.g 0 = e'.g 0)

end OdeVerify
