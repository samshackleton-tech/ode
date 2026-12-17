import Reader
import DelayCode

/-! The fixed part of the byte experiment. These declarations are shared
by the executable and its soundness proof. There is no implementation
of any of the three operations here. -/
open Ode

namespace SessionOrder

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
    bounds := names.map (fun name => (name,256)), retRange := { hi := some 256 },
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

end SessionOrder

namespace SessionOffer

def symbol := "ode_ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq"

def hop (arm : Bool) : Instr :=
  ⟨[.jump (.name "I") none],[("I","client")], if arm then 4 else 5,none⟩

end SessionOffer

namespace SessionImage

def physical (job : Job) := { job with fns := job.fns.drop 4 ++ job.fns.take 4 }

end SessionImage

namespace ExtraAnswer
open SessionOrder

def question := answer (absorb (initial (.num 0)) (.num 0))

def atDepth (d : Bodies) (depth : Nat) := evalSpec (dictionary d) depth [] question

end ExtraAnswer
