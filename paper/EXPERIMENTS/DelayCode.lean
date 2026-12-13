import CallRuns

/-! Describe the two decoded functions as lists of instructions, cut at
the call and around the arithmetic. Each instruction specifies the full
row effect, operand bindings, next offset and feature field. -/
namespace DelayCode
open Ode CallRuns

def move (d s : String) (n : Nat) : Instr :=
  ⟨[.set (.name "D") (.name "S")], [("S",s), ("D",d)], n, none⟩

def number (d k : String) (n : Nat) : Instr :=
  ⟨[.set (.name "D") (.name "I")], [("I",k), ("D",d)], n, none⟩

def push : Instr :=
  ⟨[.set (.name "rsp") (.call "sub64" [.name "rsp", .number 8]),
    .set (.call "mem64" [.name "rsp", .number 0]) (.name "P")], [("P","rbx")], 1, none⟩

def pop : Instr :=
  ⟨[.set (.name "P") (.call "mem64" [.name "rsp", .number 0]),
    .set (.name "rsp") (.call "add64" [.name "rsp", .number 8])], [("P","rbx")], 58, none⟩

def adjust (op : String) (n : Nat) : Instr :=
  ⟨[.set (.name "sp") (.call op [.name "sp", .name "I"])], [("I","0x10")], n, none⟩

def cell : Expr := .call "mem64" [.call "on16" [.name "sp"], .name "N"]

def spill (s k : String) (n : Nat) : Instr :=
  ⟨[.set cell (.name "S")], [("N",k), ("S",s)], n, none⟩

def reload (s k : String) (n : Nat) : Instr :=
  ⟨[.set (.name "D") cell], [("N",k), ("D",s)], n, none⟩

def transfer (arm : Bool) (dep : String) : Instr :=
  if arm then ⟨[.callLink (.name "I") "x30"], [("I",dep)], 24, none⟩
  else ⟨[.call (.name "I")], [("I",dep)], 12, none⟩

def flagWrites := [Stmt.set (.name "zf") (.name "unknown"), .set (.name "cf") (.name "unknown")]

def imm (arm : Bool) (op d k : String) (n : Nat) : Instr :=
  if arm then
    ⟨[.set (.name "D") (.call op [.name "S", .name "I"])], [("I",k), ("S",d), ("D",d)], n, none⟩
  else
    ⟨.set (.name "D") (.call op [.name "D", .name "I"]) :: flagWrites, [("I",k), ("D",d)], n, none⟩

def minusX (d s : String) (n : Nat) : Instr :=
  ⟨.set (.name "D") (.call "sub64" [.name "D", .name "S"]) :: flagWrites, [("S",s), ("D",d)], n, none⟩

def minusA (d s t : String) (n : Nat) : Instr :=
  ⟨[.set (.name "D") (.call "sub64" [.name "S", .name "P"])], [("P",t), ("S",s), ("D",d)], n, none⟩

def cmp (arm : Bool) : Instr :=
  let src := if arm then "S" else "D"
  ⟨[.set (.name "zf") (.call "equal" [.name src, .name "I"]),
    .set (.name "cf") (.call "below" [.name src, .name "I"])],
    [("I","0x40"), (src, if arm then "x9" else "r8")], if arm then 56 else 46, none⟩

def pick (arm : Bool) : Instr :=
  ⟨[.set (.name "D") (.call "select" [.name "nhi", .name "S", .name (if arm then "P" else "D")])],
    if arm then [("P","x0"), ("S","x12"), ("D","x0")] else [("S","r10"), ("D","rax")],
    if arm then 64 else 57, none⟩

def leave (arm : Bool) : Instr :=
  if arm then ⟨[.retLink "x30"], [], 80, none⟩ else ⟨[.ret], [], 59, none⟩

def front (arm : Bool) : List Instr :=
  if arm then [adjust "sub64" 4, spill "x30" "0x0" 8, spill "x19" "0x8" 12,
    move "x19" "x0" 16, move "x0" "x19" 20]
  else [push, move "rbx" "rdi" 4, move "rdi" "rbx" 7]

def middle (arm : Bool) : List Instr :=
  if arm then [move "x8" "x0" 28, imm true "sub64" "x8" "0x1" 32, imm true "shl64" "x8" "0xa" 36,
    minusA "x9" "x19" "x8" 40, number "x8" "0x401" 44, minusA "x8" "x8" "x9" 48,
    move "x0" "x8" 52, cmp true, number "x12" "0x0" 60, pick true]
  else [move "r9" "rax" 15, imm false "sub64" "r9" "0x1" 19, imm false "shl64" "r9" "10" 23,
    move "r8" "rbx" 26, minusX "r8" "r9" 29, number "r9" "0x401" 36, minusX "r9" "r8" 39,
    move "rax" "r9" 42, cmp false, number "r10" "0x0" 53, pick false]

def back (arm : Bool) : List Instr :=
  if arm then [reload "x30" "0x0" 68, reload "x19" "0x8" 72, adjust "add64" 76] else [pop]

def site (arm : Bool) := if arm then 20 else 7
def resume (arm : Bool) := if arm then 24 else 12
def restore (arm : Bool) := if arm then 64 else 57
def last (arm : Bool) := if arm then 76 else 58

def offsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | pc, i :: more => (pc, i) :: offsets i.next more

def code (arm : Bool) (dep : String) :=
  offsets 0 (front arm ++ [transfer arm dep] ++ middle arm ++ back arm ++ [leave arm])

structure Parts (p : Program) (arm : Bool) (dep : String) : Prop where
  opening : Has p p.base (front arm)
  call : p.fetch (p.base + site arm) = some (transfer arm dep)
  middle : Has p (p.base + resume arm) (middle arm)
  closing : Has p (p.base + restore arm) (back arm)
  ret : p.fetch (p.base + last arm) = some (leave arm)

variable {arm : Bool} {dep : String} {p : Program}

theorem parts (h : p.code = code arm dep) : Parts p arm dep := by
  have get (pc : Nat) : p.fetch (p.base + pc) = (code arm dep).lookup pc := by
    simp [Program.fetch, h, show ¬ p.base + pc < p.base by omega]
  have start : p.fetch p.base = (code arm dep).lookup 0 := get 0
  cases arm <;> constructor <;>
    simp only [front, middle, back, Bool.false_eq_true, ↓reduceIte, Has, start, get] <;>
    repeat' first | apply And.intro | rfl | trivial

theorem target : callTarget (transfer arm dep) = some dep := by cases arm <;> rfl

theorem returns (h : Parts p arm dep) (fit : p.fits) : p.base + resume arm < M64 := by
  have hit := h.call
  simp [Program.fetch, show ¬ p.base + site arm < p.base by omega] at hit
  have next : (transfer arm dep).next = resume arm := by cases arm <;> rfl
  rw [← next]
  exact fit _ (lookup_mem hit)

end DelayCode

#print axioms DelayCode.parts
#print axioms DelayCode.target
#print axioms DelayCode.returns
