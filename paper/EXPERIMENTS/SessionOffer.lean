import SessionProtocol

/-! Interpret the four objects in an offer. The first three supply
operations. The fourth proves the external equation, asking only for
one contract under the name client. -/
namespace SessionOffer
open Ode SessionOrder SessionMeaning

/-- False selects the direct variant. True selects the complementary
one. Separate choices let us ask exactly which combinations work. -/
def terms (start feed readout : Bool) : Bodies :=
  { start := if start then .bin "^" (.name "x") (.num 255) else .name "x",
    feed := if feed then .bin "^" (.name "b") (.name "s") else .bin "^" (.name "s") (.name "b"),
    readout := if readout then .bin "^" (.name "s") (.num 255) else .name "s" }

abbrev defs (i j k : Bool) := dictionary (terms i j k)

def encode (flip : Bool) (x : B) := if flip then x ^^^ 255 else x

def Stores (flip : Bool) (s x : B) := s = encode flip x

theorem involution (flip : Bool) (x : B) : encode flip (encode flip x) = x := by
  cases flip <;> simp [encode, BitVec.xor_assoc]

theorem update (flip : Bool) (x b : B) : encode flip x ^^^ b = encode flip (x ^^^ b) := by
  cases flip
  · rfl
  · change x ^^^ (255 : B) ^^^ b = x ^^^ b ^^^ 255
    rw [BitVec.xor_assoc, BitVec.xor_comm _ b, BitVec.xor_assoc]

private theorem endValue (ds : List Def) (n : String) (flip : Bool) (x : B) :
    Value ds [(n,val x)] (if flip then .bin "^" (.name n) (.num 255) else .name n)
      (val (encode flip x)) := by
  have argument : Value ds [(n,val x)] (.name n) (val x) := Value.name (by simp [List.lookup])
  cases flip
  · exact argument
  · apply Value.bin argument (Value.num (by decide))
    simp [binop, val, encode, BitVec.toNat_xor]

theorem shared (i j : Bool) : Laws (terms i j i) (Stores i) := by
  constructor
  · intro x
    exact ⟨_,rfl,endValue _ "x" i x⟩
  · rintro _ x b rfl
    refine ⟨_,update i x b,?_⟩
    let env := [("s",val (encode i x)),("b",val b)]
    have arg : Value (defs i j i) env (.name "s") (val (encode i x)) := Value.name rfl
    have byte : Value (defs i j i) env (.name "b") (val b) := Value.name rfl
    cases j
    · apply Value.bin arg byte; simp [val, binop, BitVec.toNat_xor]
    · apply Value.bin byte arg
      rw [BitVec.xor_comm (encode i x) b]
      simp [val, binop, BitVec.toNat_xor]
  · rintro _ x rfl
    have eq := endValue (defs i j i) "s" i (encode i x)
    rw [involution] at eq
    exact eq

/-- The three zero arguments distinguish every mismatched pair of endpoints. -/
def blank := [("a", val 0), ("b", val 0), ("c", val 0)]

theorem zeros (i j k : Bool) :
    Value (defs i j k) blank composed (.int (if i = k then 0 else 255)) := by
  cases i <;> cases j <;> cases k <;> exact ⟨16,rfl⟩

theorem criterion (i j k : Bool) : Qualifies (terms i j k) ↔ i = k := by
  constructor
  · intro good
    have eq := (zeros i j k).unique (expression good 0 0 0)
    by_cases bad : i = k
    · exact bad
    rw [ite_eq_right bad] at eq
    exact absurd (Val.int.inj eq) (by decide)
  · rintro rfl; exact ⟨_,shared _ _⟩

open DelayCode (number move offsets imm flagWrites)

def ret (arm : Bool) (n : Nat) : Instr :=
  if arm then ⟨[.retLink "x30"],[],n,none⟩ else ⟨[.ret],[],n,none⟩

def xorX (b : String) (n : Nat) : Instr :=
  ⟨.set (.name "D") (.call "xor64" [.name "D", .name "S"]) :: flagWrites,
    [("S",b),("D","rax")],n,none⟩

def xorA (a b : String) (n : Nat) : Instr :=
  ⟨[.set (.name "D") (.call "xor64" [.name "S", .name "P"])],
    [("P",b),("S",a),("D","x0")],n,none⟩

def endCode (arm flip : Bool) := offsets 0 (if arm then
    if flip then [number "x8" "0xff" 4, xorA "x0" "x8" 8, ret true 12] else [ret true 4]
  else move "rax" "rdi" 3 ::
    if flip then [imm false "xor64" "rax" "0xFF" 9, ret false 10] else [ret false 4])

def feedCode (arm flip : Bool) := offsets 0 (if arm then
    [if flip then xorA "x1" "x0" 4 else xorA "x0" "x1" 4, ret true 8]
  else [move "rax" (if flip then "rsi" else "rdi") 3,
    xorX (if flip then "rdi" else "rsi") 6, ret false 7])

def start (arm i : Bool) (f : Features) : Fn :=
  { name := "start", contract := scalar arm 0 ["x"] (initial (.name "x")),
    code := endCode arm i, features := f, proof := [.tag "open" 0] }

def feed (arm j : Bool) (f : Features) : Fn :=
  { name := "feed", contract := scalar arm 0 ["s","b"] (absorb (.name "s") (.name "b")),
    code := feedCode arm j, features := f, proof := [.tag "open" 0] }

def readout (arm k : Bool) (f : Features) : Fn :=
  { name := "readout", contract := scalar arm 0 ["s"] (answer (.name "s")),
    code := endCode arm k, features := f, proof := [.tag "open" 0] }

def ops (arm i j k : Bool) (f : Features) := [start arm i f, feed arm j f, readout arm k f]

def symbol := "ode_ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq"

def hop (arm : Bool) : Instr :=
  ⟨[.jump (.name "I") none],[("I","client")], if arm then 4 else 5,none⟩

def gate (arm : Bool) (f : Features) : Fn :=
  { name := symbol, contract := order arm, features := f, code := [(0,hop arm)],
    proof := [.tag "open" 0, .tag "open" 0, .tag "open" 0,
              .tag "open" 3, .tag "open" 4, .tag "carry" 0] }

open Substitution (cut exportsOf)

/-! Each operation's verdict is independent of the mathematical bodies
of the other two. For feed, commuting the arguments makes both versions
of the code meet both versions of the expression. -/
theorem startTest : ∀ (arm i a b c : Bool) (f : Features),
    (verdictFrom [] (defs a b c) [] [start arm i f]).isNone = (i == a) := by
  intro arm i a
  cases arm <;> cases i <;> cases a <;> kernel_refl

theorem feedTest : ∀ (arm j b i a c : Bool) (f : Features),
    verdictFrom [] (defs a b c) (exportsOf [start arm i f] []) [feed arm j f] = none := by
  intro arm j b
  cases arm <;> cases j <;> cases b <;> kernel_refl

theorem readTest : ∀ (arm k c i j a b : Bool) (f : Features),
    (verdictFrom [] (defs a b c) (exportsOf [start arm i f, feed arm j f] [])
      [readout arm k f]).isNone = (k == c) := by
  intro arm k c
  cases arm <;> cases k <;> cases c <;> kernel_refl

/-- Code choices i,j,k and mathematical choices a,b,c are independent
inputs to verification. The same feed evidence works in either order. -/
theorem operations (arm i j k a b c : Bool) (f : Features) :
    verdictAll [] (defs a b c) (ops arm i j k f) = none ↔ i = a ∧ k = c := by
  have left : verdictFrom [] (defs a b c) [] [start arm i f] = none ↔ i = a := by
    rw [← Option.isNone_iff_eq_none, startTest, beq_iff_eq]
  have right : verdictFrom [] (defs a b c) (exportsOf [start arm i f,feed arm j f] [])
      [readout arm k f] = none ↔ k = c := by
    rw [← Option.isNone_iff_eq_none, readTest, beq_iff_eq]
  apply (cut [] _ [] [start arm i f, feed arm j f] [readout arm k f]).trans
  rw [right, ← List.singleton_append]
  rw [cut, left, feedTest]
  simp

theorem interfaces (arm i j k : Bool) (f : Features) :
    exportsOf (ops arm i j k f) [] = promises arm := rfl

theorem supplied {w : List Program} {arm i j k : Bool} {f : Features}
    (link : Linked w (ops arm i j k f)) : SessionProtocol.Supplied w (terms i j k) arm := by
  have verified := (operations arm i j k i j k f).mpr ⟨rfl,rfl⟩
  have entry (g) (m : g ∈ ops arm i j k f) := Selected.provide (done := [])
    (fun n d h => by simp [List.lookup] at h) link verified m (Selected.same _ _)
  intro n d hit
  have mem := lookup_mem hit
  simp only [promises, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h
  · cases h; exact entry (readout arm k f) (by simp [ops])
  · cases h; exact entry (feed arm j f) (by simp [ops])
  · cases h; exact entry (start arm i f) (by simp [ops])

/-- The last six deductions work exactly for mathematical bodies with
matching endpoints. No operation code occurs in this calculation. -/
theorem gateTest : ∀ (arm i j k : Bool) (f : Features),
    (verdictFrom [] (defs i j k) [("client", localGoal arm)] [gate arm f]).isNone = (i == k) := by
  intro arm i j k
  cases arm <;> cases i <;> cases j <;> cases k <;> kernel_refl

/-- The evidence for the jump needs the contract of the caller.
It needs neither the caller's instructions nor its proof. -/
theorem jump (arm i j k : Bool) (f : Features) :
    verdictFrom [] (defs i j k) [("client", localGoal arm)] [gate arm f] = none ↔ i = k := by
  rw [← Option.isNone_iff_eq_none, gateTest, beq_iff_eq]

/-- The direct and complemented offers meet all three obligations.
There is no verdict for a combined object among these premises. -/
def Offer (arm pick : Bool) (ds : List Def) (functions : List Fn) (dep g : Fn) :=
  ds = defs pick pick pick ∧ Laws (terms pick pick pick) (Stores pick) ∧
  exportsOf functions [] = promises arm ∧ verdictAll [] ds functions = none ∧
  dep.name = "client" ∧ dep.contract = localGoal arm ∧ g.name = symbol ∧ g.contract = order arm ∧
  verdictFrom [] ds [(dep.name,dep.contract)] [g] = none

def declaration (arm : Bool) (f : Features) : Fn :=
  { name := "client", contract := localGoal arm, features := f }

theorem offered (arm pick : Bool) (f : Features) :
    Offer arm pick (defs pick pick pick) (ops arm pick pick pick f) (declaration arm f) (gate arm f) :=
  ⟨rfl, shared _ _, interfaces .., (operations ..).mpr ⟨rfl,rfl⟩, rfl, rfl, rfl, rfl,
    (jump ..).mpr rfl⟩

open HelperDelivery (readJob confirm)

private def announce (arch label : String) (arm pick : Bool) (fs : List Fn)
    (ds : List Def) (dep g : Fn) (_ : Offer arm pick ds fs dep g) : IO Unit :=
  IO.println s!"{arch} {label}: {fs.length} operations, {g.code.length} jump, {g.proof.length} items"

def replay (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected DIRECTORY")
  for (arm,arch,path) in
      [(false,"x86_64","../core/x86.tab"), (true,"arm64","../arm64/arm64.tab")] do
    let tab ← IO.ofExcept (readTable (← IO.FS.readFile path))
    for (pick,label) in [(false,"direct"), (true,"flip")] do
      let stem := dir ++ "/" ++ label ++ "/" ++ arch ++ "/"
      let roles ← readJob tab stem "roles.statement" "roles.proof" none
      let door ← readJob tab stem "jump.statement" "jump.proof" (some symbol)
      unless roles.pieces.isEmpty && door.pieces.isEmpty && door.sections.size == 1 do
        throw (IO.userError "extra material")
      let [dep,g] := door.fns | throw (IO.userError "expected a declaration and one jump")
      let f := tab.features
      let math := (← confirm (roles.defs = defs pick pick pick) "different mathematics").down
      let same := (← confirm (door.defs = roles.defs) "different definitions for the jump").down
      let group := (← confirm (roles.fns = ops arm pick pick pick f) "different operations").down
      let arg := (← confirm (dep = declaration arm f) "different assumption").down
      let entry := (← confirm (g = gate arm f) "different entry").down
      announce arch label arm pick roles.fns door.defs dep g (by
        rw [same, math, group, arg, entry]
        exact offered arm pick f)

end SessionOffer

#print axioms SessionOffer.involution
#print axioms SessionOffer.update
#print axioms SessionOffer.shared
#print axioms SessionOffer.zeros
#print axioms SessionOffer.criterion
#print axioms SessionOffer.startTest
#print axioms SessionOffer.feedTest
#print axioms SessionOffer.readTest
#print axioms SessionOffer.operations
#print axioms SessionOffer.interfaces
#print axioms SessionOffer.supplied
#print axioms SessionOffer.gateTest
#print axioms SessionOffer.jump
#print axioms SessionOffer.offered
