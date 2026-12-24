import SoundTop
import Whole
/-!
# The operations, as rows of the instruction tables

`Is arm at b op x y z effect`: an instruction with this effect, whose placeholders `b` says, is one that the operation `op x y z` stands
for. The effects are those of the rows of `core/x86.tab` and `arm64/arm64.tab` (`test_lean.py` compares them). They run on the
machine of `proof-core/Machine.lean`, for which `odeverify` is proved sound.
-/

namespace OdeVerify

open Ode (State Instr Program Perm Stmt Expr Bind execAll regOf noted setReg)

/-- The processor's number for register r of the operations. They are the same, but that on AArch64 the machine's 4 is the stack pointer, and its 31 is x4. -/
def num (arm : Bool) (r : Nat) : Nat := if arm then if r = 4 then 31 else if r = 31 then 4 else r else r

theorem num_inj {arm : Bool} {r s : Nat} (h : num arm r = num arm s) : r = s := by
  unfold num at h; cases arm <;> simp at h
  · exact h
  · repeat' split at h
    all_goals omega

theorem num_same {arm : Bool} {r : Nat} (h : r ≠ 4) (h' : r ≠ 31) : num arm r = r := by
  unfold num; rw [ite_eq_right h, ite_eq_right h']; split <;> rfl

/-- The letter `l` of a row stands for the operation's register r. (No operation names the stack pointer.) -/
structure Reg (arm : Bool) (b : Bind) (l : String) (r : Nat) : Prop where
  letter : l = "D" ∨ l = "S" ∨ l = "P"
  small : r < 32
  free : num arm r ≠ 4
  is : regOf b l = some (num arm r)

/-- The letter stands for a number. -/
structure Num (b : Bind) (l : String) (z : Nat) : Prop where
  letter : l = "I" ∨ l = "N"
  is : (b.lookup l).bind Ode.readInt = some (z : Int)
  small : z < W64

abbrev n (s : String) : Expr := .name s

/-- What becomes of the flags: nothing, or nothing is known of them. -/
def Flags (t : List Stmt) : Prop := t = [] ∨ t = [.set (n "zf") (n "unknown"), .set (n "cf") (n "unknown")]

inductive Is (arm : Bool) (at' : Nat → Nat) (callee : String) (b : Bind) : Nat → Nat → Nat → Nat → List Stmt → Prop where
  | movI {x y z} : Reg arm b "D" x → Num b "I" z → Is arm at' callee b 1 x y z [.set (n "D") (n "I")]
  | mov {x y z} : Reg arm b "D" x → Reg arm b "S" y → Is arm at' callee b 3 x y z [.set (n "D") (n "S")]
  | bin {op f x y z k l t} : (op = 6 ∧ f = "xor64" ∨ op = 7 ∧ f = "and64" ∨ op = 8 ∧ f = "or64" ∨ op = 27 ∧ f = "add64" ∨ op = 28 ∧ f = "sub64") →
      Reg arm b "D" x → Reg arm b k y → Reg arm b l z → Flags t → Is arm at' callee b op x y z (.set (n "D") (.call f [n k, n l]) :: t)
  | binI {op f x y z k t} : (op = 25 ∧ f = "add64" ∨ op = 26 ∧ f = "sub64") →
      Reg arm b "D" x → Reg arm b k y → Num b "I" z → Flags t → Is arm at' callee b op x y z (.set (n "D") (.call f [n k, n "I"]) :: t)
  | zero {x y t} : Reg arm b "D" x → y < 32 → Flags t → Is arm at' callee b 6 x y y (.set (n "D") (.number 0) :: t)
  | select {x y z l f} : (z % 256 = 1 ∧ f = "zf" ∨ z % 256 = 2 ∧ f = "nzf" ∨ z % 256 = 3 ∧ f = "cf" ∨ z % 256 = 4 ∧ f = "nhi" ∨ z % 256 = 5 ∧ f = "hi" ∨ z % 256 = 6 ∧ f = "ncf") →
      Reg arm b "D" x → Reg arm b "S" y → Reg arm b l (z / 256) → Is arm at' callee b 9 x y z [.set (n "D") (.call "select" [n f, n "S", n l])]
  | cmp {x y z k l} : Reg arm b k x → Reg arm b l y → Is arm at' callee b 10 x y z [.set (n "zf") (.call "equal" [n k, n l]), .set (n "cf") (.call "below" [n k, n l])]
  | cmpI {x y z k} : Reg arm b k x → Num b "I" z → Is arm at' callee b 24 x y z [.set (n "zf") (.call "equal" [n k, n "I"]), .set (n "cf") (.call "below" [n k, n "I"])]
  | push {x y z} : arm = false → Reg arm b "P" x → Is arm at' callee b 12 x y z [.set (n "rsp") (.call "sub64" [n "rsp", .number 8]), .set (.call "mem64" [n "rsp", .number 0]) (n "P")]
  | pop {x y z} : arm = false → Reg arm b "P" x → Is arm at' callee b 13 x y z [.set (n "P") (.call "mem64" [n "rsp", .number 0]), .set (n "rsp") (.call "add64" [n "rsp", .number 8])]
  | store {x y z} : arm = true → Reg arm b "S" x → Num b "N" (8 * y) → Is arm at' callee b 14 x y z [.set (.call "mem64" [.call "on16" [n "sp"], n "N"]) (n "S")]
  | load {x y z} : arm = true → Reg arm b "D" x → Num b "N" (8 * y) → Is arm at' callee b 15 x y z [.set (n "D") (.call "mem64" [.call "on16" [n "sp"], n "N"])]
  | down {x y z l t} : (l = "D" ∨ l = "sp") → regOf b l = some 4 → Num b "I" (8 * x) → (arm = true → x % 2 = 0) → Flags t →
      Is arm at' callee b 16 x y z (.set (n l) (.call "sub64" [n l, n "I"]) :: t)
  | up {x y z l t} : (l = "D" ∨ l = "sp") → regOf b l = some 4 → Num b "I" (8 * x) → (arm = true → x % 2 = 0) → Flags t →
      Is arm at' callee b 17 x y z (.set (n l) (.call "add64" [n l, n "I"]) :: t)
  | nop {x y z} : Is arm at' callee b 29 x y z [.nothing]
  | jump {x y z} : Num b "I" (at' x) → Is arm at' callee b 22 x y z [.jump (n "I") none]
  | branch {x y z f want} : (x = 1 ∧ f = "zf" ∧ want = true ∨ x = 2 ∧ f = "zf" ∧ want = false ∨ x = 3 ∧ f = "cf" ∧ want = true ∨ x = 4 ∧ f = "hi" ∧ want = false ∨
      x = 5 ∧ f = "hi" ∧ want = true ∨ x = 6 ∧ f = "cf" ∧ want = false) → Num b "I" (at' y) → Is arm at' callee b 20 x y z [.jump (n "I") (some (f, want))]
  | ret {x y z} : arm = false → Is arm at' callee b 18 x y z [.ret]
  | retLink {x y z} : arm = true → Is arm at' callee b 18 x y z [.retLink "x30"]
  | call {x y z} : arm = false → b.lookup "I" = some callee → Is arm at' callee b 23 x y z [.call (n "I")]
  | callLink {x y z} : arm = true → b.lookup "I" = some callee → Is arm at' callee b 23 x y z [.callLink (n "I") "x30"]

/-! ## What the words of an effect are worth -/

theorem M64_is : Ode.M64 = 18446744073709551616 := by decide

section
variable {arm : Bool} {b : Bind} {s : State} {perm : Perm}

theorem Reg.value {l : String} {r : Nat} (h : Reg arm b l r) : Ode.value perm b s (n l) = some (s.reg (num arm r)) := by
  have i := h.is
  rcases h.letter with e | e | e <;> subst e <;> simp [Ode.value, Ode.isNumberLetter, Ode.flagVal, i]

theorem Num.value {l : String} {z : Nat} (h : Num b l z) : Ode.value perm b s (n l) = some z := by
  have i := h.is
  have e : ((z : Int) % (Ode.M64 : Int)).toNat = z := by rw [M64_is]; have := h.small; omega
  rcases h.letter with c | c <;> subst c <;> simp [Ode.value, Ode.isNumberLetter, i, e]

theorem name_quiet (l : String) : Ode.touched b s (n l) = [] := by simp [Ode.touched]

/-- An instruction's own effect: what it does before its row's statements. -/
theorem exec_eq (perm : Perm) (p : Program) (i : Instr) (u : Nat → Nat) (s : State) :
    Ode.exec perm p i u s = execAll perm i.bind p.base u 0 { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } i.effect := rfl

/-- A register is set to what an expression is worth, one that touches no memory; then the rest runs. -/
theorem run_set {l : String} {r v : Nat} {e : Expr} {base k : Nat} {u : Nat → Nat} {rest : List Stmt} (hl : l = "D" ∨ l = "P" ∨ l = "sp" ∨ l = "rsp") (hr : regOf b l = some r)
    (hu : Ode.isUnknown e = false) (hv : Ode.value perm b s e = some v) :
    execAll perm b base u k s (.set (n l) e :: rest) = execAll perm b base u (k + 1) (noted b s (.set (n l) e) (setReg s r v)) rest := by
  have h1 : (l == "zf") = false := by rcases hl with c | c | c | c <;> subst c <;> decide
  have h2 : (l == "cf") = false := by rcases hl with c | c | c | c <;> subst c <;> decide
  simp [execAll, Ode.execStmt, hu, hv, h1, h2, hr]

theorem run_zf {v : Nat} {e : Expr} {base k : Nat} {u : Nat → Nat} {rest : List Stmt} (hu : Ode.isUnknown e = false) (hv : Ode.value perm b s e = some v) :
    execAll perm b base u k s (.set (n "zf") e :: rest) = execAll perm b base u (k + 1) (noted b s (.set (n "zf") e) { s with zf := v != 0 }) rest := by simp [execAll, Ode.execStmt, hu, hv]
theorem run_cf {v : Nat} {e : Expr} {base k : Nat} {u : Nat → Nat} {rest : List Stmt} (hu : Ode.isUnknown e = false) (hv : Ode.value perm b s e = some v) :
    execAll perm b base u k s (.set (n "cf") e :: rest) = execAll perm b base u (k + 1) (noted b s (.set (n "cf") e) { s with cf := v != 0 }) rest := by simp [execAll, Ode.execStmt, hu, hv]

/-- Nothing is known of the flags. -/
theorem run_flags {t : List Stmt} (h : Flags t) {base k : Nat} {u : Nat → Nat} (s : State) :
    ∃ s', execAll perm b base u k s t = some (.next s') ∧ s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.rip = s.rip ∧ s'.vec = s.vec ∧ s'.data = s.data ∧ s'.trace = s.trace := by
  rcases h with h | h <;> subst h
  · exact ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by simp [noted, Ode.observed, Ode.stmtParts, Ode.touched]⟩

end

end OdeVerify
