import Plain
/-!
# What a contract of Accord 1 says of a procedure

The meaning of the language of `paper/ACCORD-LANGUAGE.pdf`, as far as its procedures: values, expressions, and what it is for
machine code to keep a contract (`Procedure.Kept`). It uses the machine of `Machine.lean`, and of `Plain.lean` what a run is
(`EndsP`), and nothing of any other contract language, so what is proved of it can be read without knowing one.

An expression has a value or it has none. `both` and `either` are `and` and `or`: a side that settles the matter settles it,
whatever the other side is. A number is any integer.

Not here yet: objects, programs, `always`, `others may use`, and arguments that are passed on the stack.
-/
namespace Accord

open Ode (State Byte)

/-! ## Values -/

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | list (l : List Val)
  | record (parts : List (String × Val))
  deriving Inhabited

mutual
/-- Are two values one value? -/
def Val.same : Val → Val → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .list a, .list b => Val.sameAll a b
  | .record a, .record b => Val.sameParts a b
  | _, _ => false
def Val.sameAll : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Val.sameAll as bs
  | _, _ => false
def Val.sameParts : List (String × Val) → List (String × Val) → Bool
  | [], [] => true
  | (m, a) :: as, (n, b) :: bs => m == n && a.same b && Val.sameParts as bs
  | _, _ => false
end

mutual
theorem Val.same_iff : ∀ a b : Val, a.same b = true ↔ a = b
  | .int _, b => by cases b <;> simp [Val.same]
  | .bool _, b => by cases b <;> simp [Val.same]
  | .list a, b => by cases b <;> simp [Val.same, Val.sameAll_iff a]
  | .record a, b => by cases b <;> simp [Val.same, Val.sameParts_iff a]
theorem Val.sameAll_iff : ∀ a b : List Val, Val.sameAll a b = true ↔ a = b
  | [], b => by cases b <;> simp [Val.sameAll]
  | a :: as, b => by cases b <;> simp [Val.sameAll, Val.same_iff a, Val.sameAll_iff as]
theorem Val.sameParts_iff : ∀ a b : List (String × Val), Val.sameParts a b = true ↔ a = b
  | [], b => by cases b <;> simp [Val.sameParts]
  | (m, a) :: as, b => by
    cases b with
    | nil => simp [Val.sameParts]
    | cons y bs => obtain ⟨n, b⟩ := y; simp [Val.sameParts, Val.same_iff a, Val.sameParts_iff as, and_assoc]
end

/-- So `=` on values can be computed. -/
instance : DecidableEq Val := fun a b => if h : a.same b = true then isTrue ((Val.same_iff a b).mp h) else isFalse fun e => h ((Val.same_iff a b).mpr e)

/-- What kind of thing a place or a parameter holds. -/
inductive Kind where
  | int
  | bool
  | unsigned (bytes : Nat)                     -- `u8` … `u64`
  | signed (bytes : Nat)                       -- `i8` … `i64`
  | list (length : Option Nat) (of : Kind)     -- `[n]K`, `[]K`
  | record (parts : List (String × Kind))
  deriving Inhabited, BEq

mutual
/-- Is this a value of that kind? -/
def Kind.has : Kind → Val → Bool
  | .int, .int _ => true
  | .bool, .bool _ => true
  | .unsigned w, .int n => 0 ≤ n && n < 256 ^ w
  | .signed w, .int n => -(256 ^ w / 2 : Int) ≤ n && n < (256 ^ w / 2 : Int)
  | .list none k, .list l => k.hasAll l
  | .list (some n) k, .list l => l.length == n && k.hasAll l
  | .record ks, .record vs => Kind.hasParts ks vs
  | _, _ => false
termination_by k v => (sizeOf v, sizeOf k)
def Kind.hasAll : Kind → List Val → Bool
  | _, [] => true
  | k, v :: l => k.has v && k.hasAll l
termination_by k l => (sizeOf l, sizeOf k)
def Kind.hasParts : List (String × Kind) → List (String × Val) → Bool
  | [], [] => true
  | (a, k) :: ks, (b, v) :: vs => a == b && k.has v && Kind.hasParts ks vs
  | _, _ => false
termination_by ks vs => (sizeOf vs, sizeOf ks)
end

/-! ## Expressions -/

inductive Op where
  | add | sub | mul | div | mod | pow | xor | bitand | bitor | append | range | eq | ne | lt | le | and | or
  deriving DecidableEq, Repr, Inhabited

/-- The words that go through a list. -/
inductive Through where
  | all | any | sum | list                      -- `every`, `some`, `sum`, `list`
  deriving DecidableEq, Repr, Inhabited

/-- An expression of a canonical text. `a > b` is there as `b < a`, and a chain of comparisons as an `and`. -/
inductive Expr where
  | num (n : Nat)
  | truth (b : Bool)
  | param (k : Nat)                            -- `p0`, `p1`, …
  | old (k : Nat)                              -- `old p0`, …
  | result                                     -- `r`
  | var (k : Nat)                              -- `v0`, `v1`, …: of the words that go through a list
  | here (k : Nat)                             -- a name that `where` gives
  | not (a : Expr)
  | neg (a : Expr)
  | op (o : Op) (a b : Expr)
  | ite (c a b : Expr)
  | through (w : Through) (l body : Expr)
  | len (a : Expr)
  | index (a i : Expr)
  | part (a : Expr) (name : String)
  | list (items : Expr)                        -- `[a, b]`: its items as `cons a (cons b nil)`
  | record (names : List String) (items : Expr)
  | use (definition : Nat) (args : Expr)       -- a definition applied to values
  | nil
  | cons (a rest : Expr)
  deriving Repr, Inhabited, DecidableEq

structure Definition where
  params : List Kind
  body : Expr
  names : List Expr := []                      -- what `where` gives
  requires : List Expr := []
  deriving Inhabited

/-- Does it have a value, and is that `true`? -/
def isTrue : Option Val → Bool
  | some (.bool true) => true
  | _ => false

/-- `and`: false where either side is false, and true where both are true. -/
def both : Option Val → Option Val → Option Val
  | some (.bool false), _ => some (.bool false)
  | _, some (.bool false) => some (.bool false)
  | some (.bool true), some (.bool true) => some (.bool true)
  | _, _ => none

/-- `or`: true where either side is true, and false where both are false. -/
def either : Option Val → Option Val → Option Val
  | some (.bool true), _ => some (.bool true)
  | _, some (.bool true) => some (.bool true)
  | some (.bool false), some (.bool false) => some (.bool false)
  | _, _ => none

/-- An operation on two values. `div` and `mod` round down, and the divisor is above zero. -/
def Op.apply : Op → Val → Val → Option Val
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if 0 < b then some (.int (a.fdiv b)) else none
  | .mod, .int a, .int b => if 0 < b then some (.int (a.fmod b)) else none
  | .pow, .int a, .int b => if 0 ≤ b then some (.int (a ^ b.toNat)) else none
  | .xor, .int a, .int b => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ^^^ b.toNat : Nat)) else none
  | .bitand, .int a, .int b => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat &&& b.toNat : Nat)) else none
  | .bitor, .int a, .int b => if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ||| b.toNat : Nat)) else none
  | .lt, .int a, .int b => some (.bool (a < b))
  | .le, .int a, .int b => some (.bool (a ≤ b))
  | .range, .int a, .int b => some (.list ((List.range (b - a).toNat).map fun (k : Nat) => .int (a + k)))
  | .append, .list a, .list b => some (.list (a ++ b))
  | .eq, a, b => some (.bool (decide (a = b)))
  | .ne, a, b => some (.bool (decide (a ≠ b)))
  | _, _, _ => none

/-- `a[i]`, and `a[l]` for a list of places: the elements there, where each of them is one. -/
def element (a : List Val) : Val → Option Val
  | .int i => if 0 ≤ i then a[i.toNat]? else none
  | .list l => (l.mapM fun (v : Val) => match v with | .int i => if 0 ≤ i then a[i.toNat]? else none | _ => none).map .list
  | _ => none

/-- One of the four words, on the values that its expression has for the elements in turn. -/
def Through.apply : Through → List (Option Val) → Option Val
  | .all, l => l.foldr both (some (.bool true))
  | .any, l => l.foldr either (some (.bool false))
  | .sum, l => l.foldr (fun | some (.int a), some (.int b) => some (.int (a + b)) | _, _ => none) (some (.int 0))
  | .list, l => (l.mapM id).map .list

/-- What the names of an expression stand for. -/
structure Env where
  params : List Val
  old : List Val := []
  result : Option Val := none
  vars : List Val := []                        -- the variable of the outermost word first
  names : List Expr := []

/-- The value of an expression, or `none` where it has none within `fuel` steps. -/
def eval (defs : List Definition) : Nat → Env → Expr → Option Val
  | 0, _, _ => none
  | fuel + 1, E, e =>
    let ev := eval defs fuel E
    match e with
    | .num n => some (.int n)
    | .truth b => some (.bool b)
    | .param k => E.params[k]?
    | .old k => E.old[k]?
    | .result => E.result
    | .var k => E.vars[k]?
    | .here k => match E.names[k]? with
      | some x => eval defs fuel { E with vars := [] } x
      | none => none
    | .not a => match ev a with | some (.bool b) => some (.bool !b) | _ => none
    | .neg a => match ev a with | some (.int n) => some (.int (-n)) | _ => none
    | .op .and a b => both (ev a) (ev b)
    | .op .or a b => either (ev a) (ev b)
    | .op o a b => match ev a, ev b with | some x, some y => o.apply x y | _, _ => none
    | .ite c a b => match ev c with
      | some (.bool true) => ev a
      | some (.bool false) => ev b
      | _ => none
    | .through w l body => match ev l with
      | some (.list l) => w.apply (l.map fun v => eval defs fuel { E with vars := E.vars ++ [v] } body)
      | _ => none
    | .len a => match ev a with | some (.list l) => some (.int l.length) | _ => none
    | .index a i => match ev a, ev i with | some (.list l), some i => element l i | _, _ => none
    | .part a name => match ev a with | some (.record ps) => ps.lookup name | _ => none
    | .list items => ev items
    | .record ns items => match ev items with | some (.list vs) => some (.record (ns.zip vs)) | _ => none
    | .use k args => match defs[k]?, ev args with
      | some d, some (.list vs) =>
        let E' : Env := { params := vs, names := d.names }
        if d.params.length == vs.length && (d.params.zip vs).all (fun (k, v) => k.has v)
          && d.requires.all (fun r => isTrue (eval defs fuel E' r)) then eval defs fuel E' d.body else none
      | _, _ => none
    | .nil => some (.list [])
    | .cons a rest => match ev a, ev rest with | some v, some (.list vs) => some (.list (v :: vs)) | _, _ => none

/-- The expression has this value. -/
def Has (defs : List Definition) (E : Env) (e : Expr) (v : Val) : Prop := ∃ fuel, eval defs fuel E e = some v

/-- A clause is true. One without a value is not. -/
def True' (defs : List Definition) (E : Env) (e : Expr) : Prop := Has defs E e (.bool true)

/-! ## Procedures -/

structure Procedure where
  takes : List Kind
  returns : Option Kind := none
  requires : List Expr := []
  mayChange : List Nat := []                   -- the parameters that are named, by their places
  shared : List (Nat × Nat × Bool) := []       -- two arrays that may have bytes in common: in any way (`may overlap`: `true`), or only as one array (`may be the same`)
  mayReveal : Option (List Expr) := some []    -- `none`: `everything`
  stack : Expr := .num 0                       -- how many bytes of stack it may use
  needs : List String := []                    -- what the processor has to have
  leavesOpen : List Nat := []                  -- a claim about the contract itself: what two right implementations may leave different
  ensures : List Expr := []
  names : List Expr := []                      -- what `where` gives
  deriving Inhabited

/-- How many bytes an element of an array has in memory. -/
def Kind.bytes : Kind → Nat
  | .unsigned w | .signed w => w
  | _ => 0

/-- The number in the lowest `w` bytes of a register or of a place, without a sign or with one. -/
def signedOf (w n : Nat) : Int := if n < 256 ^ w / 2 then n else (n : Int) - 256 ^ w

/-- The value that a number kind gives to what stands in a register. What is above its bytes does not count. -/
def Kind.ofRegister : Kind → Nat → Option Val
  | .unsigned w, n => some (.int (n % 256 ^ w : Nat))
  | .signed w, n => some (.int (signedOf w (n % 256 ^ w)))
  | .bool, n => if n % 256 = 0 then some (.bool false) else if n % 256 = 1 then some (.bool true) else none
  | _, _ => none

/-- The value of what a procedure returns. What has fewer than 32 bits is there as a number of 32 bits, since C on a Mac relies on that. -/
def Kind.ofResult : Kind → Nat → Option Val
  | .unsigned w, n => (ofRegister (.unsigned (max w 4)) n).filter (has (.unsigned w))
  | .signed w, n => (ofRegister (.signed (max w 4)) n).filter (has (.signed w))
  | .bool, n => if n % 2 ^ 32 = 0 then some (.bool false) else if n % 2 ^ 32 = 1 then some (.bool true) else none
  | _, _ => none

/-- The array of `n` elements of a kind that is in memory from `at_` on, the lowest byte of each first. -/
def Kind.inMemory (k : Kind) (mem : Nat → Byte) (at_ n : Nat) : Val :=
  .list ((List.range n).map fun i =>
    let there := Ode.load mem (at_ + i * k.bytes) k.bytes
    match k with | .signed w => .int (signedOf w there) | _ => .int there)

/-- Can it be passed? Nothing else can than a number, a `bool`, and an array of numbers. -/
def Kind.passed : Kind → Bool
  | .unsigned w | .signed w | .list _ (.unsigned w) | .list _ (.signed w) => [1, 2, 4, 8].contains w
  | .bool => true
  | _ => false

/-- The registers of the parameters, in order: a slice takes two, its address and its length, and everything else takes one. -/
def places : List Kind → List Nat → Option (List (Kind × Nat × Option Nat))
  | [], _ => some []
  | .list none k :: ks, a :: n :: rs => (places ks rs).map ((.list none k, a, some n) :: ·)
  | .list none _ :: _, _ => none
  | k :: ks, r :: rs => (places ks rs).map ((k, r, none) :: ·)
  | _ :: _, [] => none

/-- The value of a parameter: its registers as they were at the call, and memory as `mem` has it. -/
def valueAt (s : State) (mem : Nat → Byte) : Kind × Nat × Option Nat → Option Val
  | (.list (some n) k, r, _) => some (k.inMemory mem (s.reg r) n)
  | (.list none k, r, some l) => some (k.inMemory mem (s.reg r) (s.reg l))
  | (k, r, _) => k.ofRegister (s.reg r)

/-- The registers that C passes arguments in, in order, and the one that it returns a number in. -/
def argRegs (arm : Bool) : List Nat := if arm then [0, 1, 2, 3, 31, 5, 6, 7] else [7, 6, 2, 1, 8, 9]
def retReg : Nat := 0

/-- What the names stand for when the procedure is called: in `requires`, and in `may use … bytes of stack`. (What was there before the call
is what is there.) -/
def Procedure.before (p : Procedure) (arm : Bool) (s : State) : Option Env := do
  let vs ← (← places p.takes (argRegs arm)).mapM (valueAt s s.mem)
  return { params := vs, old := vs, names := p.names }

/-- The value that it returns, where it returns one. -/
def Procedure.returned (p : Procedure) (s' : State) : Option (Option Val) :=
  match p.returns with | none => some none | some k => (k.ofResult (s'.reg retReg)).map some

/-- What the names stand for when it has returned: in `ensures`. `old` is what was there at the call. -/
def Procedure.after (p : Procedure) (arm : Bool) (s s' : State) : Option Env := do
  let there ← places p.takes (argRegs arm)
  return { params := ← there.mapM (valueAt s s'.mem), old := ← there.mapM (valueAt s s.mem), result := ← p.returned s', names := p.names }

/-- What they stand for in `may reveal`: what was there at the call, and the result. -/
def Procedure.seen (p : Procedure) (arm : Bool) (s s' : State) : Option Env := do
  let E ← p.before arm s
  return { E with result := ← p.returned s' }

/-! ### Memory -/

/-- Where an array is: its address, and how many bytes it has. -/
def span (s : State) : Kind × Nat × Option Nat → Option (Nat × Nat)
  | (.list (some n) el, r, _) => some (s.reg r, n * el.bytes)
  | (.list none el, r, some l) => some (s.reg r, s.reg l * el.bytes)
  | _ => none

/-- The same for the parameter with this place, if it is an array. -/
def Procedure.array (p : Procedure) (arm : Bool) (s : State) (k : Nat) : Option (Nat × Nat) :=
  ((places p.takes (argRegs arm)).bind fun there => there[k]?).bind (span s)

/-- Is there a byte of this array at the address? -/
def Procedure.holds (p : Procedure) (arm : Bool) (s : State) (k a : Nat) : Prop := ∃ b n, p.array arm s k = some (b, n) ∧ b ≤ a ∧ a < b + n

/-- Is it in an array that the procedure may change? -/
def Procedure.inChanged (p : Procedure) (arm : Bool) (s : State) (a : Nat) : Prop := ∃ k ∈ p.mayChange, p.holds arm s k a

/-- May these two arrays have bytes in common, in any way (`any`), or as one array? -/
def Procedure.mayShare (p : Procedure) (k j : Nat) (any : Bool) : Prop := (k, j, any) ∈ p.shared ∨ (j, k, any) ∈ p.shared

/-- Is it in the `n` bytes of stack that the procedure may use? -/
def inStack (n : Nat) (s : State) (a : Nat) : Prop := s.reg Ode.RSP - n ≤ a ∧ a < s.reg Ode.RSP

/-- Where the caller goes on: x86-64 has the address on the stack, in the eight bytes at the stack pointer, and AArch64 in x30. -/
def caller (arm : Bool) (s : State) : Nat := if arm then s.reg 30 else Ode.load s.mem (s.reg Ode.RSP) 8
def slot (arm : Bool) : Nat := if arm then 0 else 8

/-- What it may write: the stack that it may use, and the arrays that it may change. -/
def Procedure.mayWrite (p : Procedure) (arm : Bool) (n : Nat) (s : State) (a : Nat) : Prop := inStack n s a ∨ p.inChanged arm s a

/-- What it may read: that stack, the address that it returns to, and the arrays that it is given. -/
def Procedure.mayRead (p : Procedure) (arm : Bool) (n : Nat) (s : State) (a : Nat) : Prop :=
  inStack n s a ∨ (s.reg Ode.RSP ≤ a ∧ a < s.reg Ode.RSP + slot arm) ∨ ∃ k, p.holds arm s k a

/-! ### Before and after a call -/

/-- **A call that the contract is about**, in the state `s`: the procedure is called as C calls one, and the caller has seen to what it owes.
`entry` is where its instructions begin, and `code` says of an address whether there is an instruction of the program. `E` is what the names
stand for, and `n` how many bytes of stack it may use. -/
structure Procedure.Called (p : Procedure) (defs : List Definition) (arm : Bool) (entry : Nat) (code : Nat → Prop) (s : State) (E : Env) (n : Nat) : Prop where
  here : s.rip = entry
  registers : ∀ r, s.reg r < 2 ^ 64
  values : p.before arm s = some E                                                 -- (a `bool` is 0 or 1)
  requires : ∀ e ∈ p.requires, True' defs E e
  budget : Has defs E p.stack (.int n)
  /-- The stack is there, and its pointer is a multiple of 16 but for the address that the call has put on it. -/
  stack : n ≤ s.reg Ode.RSP ∧ s.reg Ode.RSP + slot arm < 2 ^ 64 ∧ (s.reg Ode.RSP + slot arm) % 16 = 0
  /-- An array is in memory, at a multiple of the size of an element, and has at most 2^63 - 1 bytes. It ends below the stack that the procedure
  may use, or begins above the address that it returns to. (An array without elements may be anywhere.) -/
  arrays : ∀ (k : Nat) (l : Option Nat) (el : Kind) (b m : Nat), p.takes[k]? = some (Kind.list l el) → p.array arm s k = some (b, m) →
    b + m ≤ 2 ^ 64 ∧ m < 2 ^ 63 ∧ b % el.bytes = 0 ∧ (m = 0 ∨ b + m ≤ s.reg Ode.RSP - n ∨ s.reg Ode.RSP + slot arm ≤ b)
  /-- What the procedure may change is no part of another array, unless the two may overlap, or may be the same and are: with one address and one length. -/
  apart : ∀ k ∈ p.mayChange, ∀ j, j ≠ k → ∀ a, p.holds arm s k a → p.holds arm s j a → p.mayShare k j true ∨ p.mayShare k j false ∧ p.array arm s k = p.array arm s j
  /-- And no instruction. -/
  code : ∀ a, code a → ¬ p.mayWrite arm n s a ∧ ¬ (s.reg Ode.RSP ≤ a ∧ a < s.reg Ode.RSP + slot arm)

/-- The registers that a procedure gives back as it found them: on x86-64 rbx, rbp and r12 to r15, on AArch64 x19 to x29. -/
def kept (arm : Bool) : List Nat := if arm then [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] else [3, 5, 12, 13, 14, 15]
/-- On AArch64 also the lower halves of v8 to v15. -/
def keptVec (arm : Bool) : List Nat := if arm then [8, 9, 10, 11, 12, 13, 14, 15] else []

/-- It is back at its caller, the stack and the registers that are the caller's are as they were, and it has changed nothing
but the arrays that it may change and its own stack. -/
def Procedure.Returned (p : Procedure) (arm : Bool) (n : Nat) (s s' : State) : Prop :=
  s'.rip = caller arm s ∧ s'.reg Ode.RSP = s.reg Ode.RSP + slot arm ∧
  (∀ r ∈ kept arm, s'.reg r = s.reg r) ∧ (∀ r ∈ keptVec arm, ∀ lane < 2, s'.vec r lane = s.vec r lane) ∧
  ∀ a, ¬ p.mayWrite arm n s a → s'.mem a = s.mem a

/-- And every `ensures` is true. -/
def Procedure.Ensured (p : Procedure) (defs : List Definition) (arm : Bool) (s s' : State) : Prop :=
  ∃ E, p.after arm s s' = some E ∧ ∀ e ∈ p.ensures, True' defs E e

/-- **The timing rule**, for a call in the state `a` that has ended in `a'`, and one in `b` that has ended in `b'`. Where they started with the same
addresses and the same lengths, and everything that `may reveal` names has the same value, the same has been observed of both. -/
def Procedure.Hides (p : Procedure) (defs : List Definition) (arm : Bool) (a a' b b' : State) : Prop :=
  ∀ shown, p.mayReveal = some shown → a.trace = b.trace → a.reg Ode.RSP = b.reg Ode.RSP → caller arm a = caller arm b →
    (∀ k, p.array arm a k = p.array arm b k) →
    (∀ e ∈ shown, ∀ Ea Eb, p.seen arm a a' = some Ea → p.seen arm b b' = some Eb → ∀ v, Has defs Ea e v ↔ Has defs Eb e v) →
    a'.trace = b'.trace

/-- **The procedure `q`, in the program `world`, keeps the contract.** What it takes can be passed in registers. Whenever it is called as the
contract says, it runs on its own instructions, touches only memory that it may touch, and comes to its return, where every promise holds.
And no two calls break the timing rule. -/
def Procedure.Kept (p : Procedure) (defs : List Definition) (arm : Bool) (world : List Ode.Program) (q : Ode.Program) : Prop :=
  (p.takes.all Kind.passed = true ∧ (places p.takes (argRegs arm)).isSome = true) ∧
  (∀ s E n, p.Called defs arm q.base (Ode.InCode world) s E n → ∃ may : Ode.Perm,
    (∀ a, may.read a = true → p.mayRead arm n s a) ∧ (∀ a, may.write a = true → p.mayWrite arm n s a) ∧
    Ode.RunsPlain world may q (fun s' => p.Returned arm n s s' ∧ p.Ensured defs arm s s') s) ∧
  ∀ a Ea n b Eb m, p.Called defs arm q.base (Ode.InCode world) a Ea n → p.Called defs arm q.base (Ode.InCode world) b Eb m →
    ∀ a' b', Ode.EndsP world q a.plain a' → Ode.EndsP world q b.plain b' → p.Hides defs arm a a' b b'

/-! ## `find`, and what the definitions above make of it -/

/-- The contract of `find.acc`. -/
def find : Procedure where
  takes := [.list none (.unsigned 1), .unsigned 1]
  returns := some (.unsigned 8)
  mayReveal := some [.param 0, .param 1]
  ensures := [
    .through .all (.op .range (.num 0) .result) (.op .ne (.index (.param 0) (.var 0)) (.param 1)),
    .ite (.op .lt .result (.len (.param 0))) (.op .eq (.index (.param 0) .result) (.param 1)) (.truth true),
    .op .le .result (.len (.param 0))]

/-- The values of its three promises in `a`, for `b`, where it returned `r`. -/
def find.try (a : List Int) (b r : Int) : List (Option Val) :=
  find.ensures.map (eval [] 20 { params := [.list (a.map .int), .int b], result := some (.int r) })

-- The index of the first 9 is 1, and a wrong answer makes some promise false.
#guard find.try [7, 9, 9] 9 1 == [some (.bool true), some (.bool true), some (.bool true)]
#guard find.try [7, 9, 9] 4 3 == [some (.bool true), some (.bool true), some (.bool true)]
#guard (find.try [7, 9, 9] 9 2).contains (some (.bool false))
-- 100 in a list of three: the first promise has no value, and the last one is false, which settles it.
#guard find.try [7, 9, 9] 4 100 == [none, some (.bool true), some (.bool false)]
-- The upper bits of a register do not count, and an `i8` has a sign.
#guard (Kind.unsigned 1).ofRegister 0xABCD09 == some (.int 9)
#guard (Kind.signed 1).ofRegister 0xFF == some (.int (-1))
#guard Kind.bool.ofRegister 2 == none
#guard (Kind.unsigned 1).ofResult 0xABCD00000009 == some (.int 9)
#guard (Kind.unsigned 1).ofResult 0xABCD09 == none
#guard (Kind.signed 1).ofResult 0xFFFFFFFF == some (.int (-1))
#guard (Kind.signed 1).ofResult 0xFF == none
#guard Kind.bool.ofResult 0x101 == none
-- Rounding down.
#guard Op.div.apply (.int (-7)) (.int 2) == some (.int (-4)) && Op.mod.apply (.int (-7)) (.int 5) == some (.int 3)

end Accord
