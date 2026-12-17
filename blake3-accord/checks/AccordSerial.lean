import AccordCompression

/-! The last block of a chunk is special, including when all 64 bytes
are present. Compare the decoded recurrence to the direct specification
that counts the preceding complete blocks. -/
namespace AccordBlake
open Ode AccordTree
open AccordTree.Terms (lit leafName smallName)

namespace Syntax
open SExpr

-- The parallel order has twenty extra equations before its leaf.
def charName (wide : Bool) := if wide then "f32" else "f12"
def padName (wide : Bool) := if wide then "f31" else "f11"
def stepsName (wide : Bool) := if wide then "f30" else "f10"

def byteDef (wide : Bool) : Def := ⟨charName wide,["a0","a1","a2","a3"],
  ifx (bin "<" (arg 3) (arg 2)) (index (arg 0) (bin "+" (arg 1) (arg 3))) (lit 0)⟩

def padDef (wide : Bool) : Def := ⟨padName wide,["a0","a1","a2"],
  each (invoke (charName wide) [arg 0, arg 1, arg 2, localV 0]) "v0" (lit 0) (lit 64)⟩

def whole := slice (arg 1) (arg 2) (bin "+" (arg 2) (lit 64))

def last (data n : SExpr) := invoke "f3" [arg 0, data, arg 4, n,
  bin "+" (bin "+" (arg 5) (arg 6)) (lit 2)]

def feedDef (wide : Bool) : Def :=
  ⟨stepsName wide, ["a0","a1","a2","a3","a4","a5","a6"],
    ifx (bin "<" (arg 3) (lit 64)) (last (invoke (padName wide) [arg 1,arg 2,arg 3]) (arg 3)) <|
    ifx (bin "==" (arg 3) (lit 64)) (last whole (lit 64)) <|
    letx "v0" (invoke "f3" [arg 0,whole,arg 4,lit 64,arg 5]) <|
    invoke (stepsName wide) [localV 0,arg 1,bin "+" (arg 2) (lit 64),bin "-" (arg 3) (lit 64),arg 4,lit 0,arg 6]⟩

def leafDef (wide : Bool) : Def :=
  ⟨leafName wide, ["a0","a1","a2","a3"], letx "v0" initialCV <|
    invoke (stepsName wide) [localV 0,arg 0,arg 1,arg 2,invoke "counter" [bin "/" (arg 1) (lit 1024)],lit 1,arg 3]⟩
end Syntax

open Syntax
abbrev Leaves (ds : List Def) (wide : Bool) := Blocks ds ∧ findDef ds (leafName wide) = some (leafDef wide) ∧
  findDef ds (stepsName wide) = some (feedDef wide) ∧ findDef ds (padName wide) = some (padDef wide) ∧
  findDef ds (charName wide) = some (byteDef wide)

variable {wide : Bool} {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
  {data : List Nat} {p n : Nat}

theorem less (h : AccordTree.Num ds env a i) (k : AccordTree.Num ds env b j) :
    Value ds env (.bin "<" a b) (.bool (decide (i < j))) := Value.bin h k (by simp [binop])

theorem oneByte (shape : Leaves ds wide) (fits : p+n ≤ data.length) (j : Nat) :
    Gives ds (charName wide) [.bytes data,.int p,.int n,.int j] (.int (byteAt data p n j)) := by
  intro env xs actual
  apply (Value.call (by cases wide <;> decide) (by cases wide <;> decide) shape.2.2.2.2
    (by rfl) actual _).mpr
  apply choose (less (i := j) (j := n) (.name rfl) (.name rfl))
  · intro lt
    refine Value.index (.name rfl) (add (i := p) (j := j) (.name rfl) (.name rfl)) (by omega) ?_
    rw [Int.toNat_natCast]
    simp [byteAt, lt, List.getElem?_eq_getElem (show p+j < data.length by omega)]
  · intro ge
    rw [byteAt, ite_eq_right ge]
    exact literal 0

theorem padValue (shape : Leaves ds wide) (fits : p+n ≤ data.length) :
    Gives ds (padName wide) [.bytes data,.int p,.int n] (.bytes (padded data p n)) := by
  intro env xs actual
  apply (Value.call (by cases wide <;> decide) (by cases wide <;> decide) shape.2.2.2.1 (by rfl) actual _).mpr
  apply Value.each_bytes (byteAt data p n) 64
  intro j _
  exact oneByte shape fits j ⟨1,rfl⟩

theorem getBlock (src : Value ds env a (.bytes data)) (pos : AccordTree.Num ds env b p)
    (fits : p+64 ≤ data.length) :
    Value ds env (.slice a b (.bin "+" b (lit 64))) (.bytes (padded data p 64)) := by
  have h := Value.slice src pos (add pos (literal 64)) (by omega) (by omega) (by omega)
  rw [Int.toNat_natCast, show (((p+64 : Nat) : Int)-p).toNat = 64 by omega, fullBytes fits] at h
  exact h

def startFlag (j : Nat) : Nat := if j = 0 then 1 else 0

def feedArgs (data : List Nat) (p j m : Nat) (r : Bool) : List Val :=
  [(prior (operations data) p j).value,.bytes data,.int (p+64*j : Nat), .int m,
   .counter (p/1024),.int (startFlag j),.int (rootFlag r)]

private theorem endFlags (r : Bool) (j : Nat) : startFlag j + rootFlag r + 2 < 2^32 := by
  unfold startFlag rootFlag; split <;> split <;> decide

private theorem lastBlock (shape : Leaves ds wide) (bytes : Bytes data) (ht : p/1024 < 2^64)
    (j m : Nat) (r : Bool) (small : m ≤ 64) (src : Value ds env a (.bytes (padded data (p+64*j) m)))
    (len : AccordTree.Num ds env b m) (same : env = (feedDef wide).params.zip (feedArgs data p j m r)) :
    Value ds env (last a b) ((operations data).block (prior (operations data) p j)
      (p+64*j) m (p/1024) (startFlag j + rootFlag r + 2)).value := by
  subst env
  exact bytesValue shape.1 _ _ _ _ _ ht (by omega) (endFlags r j) _ (wordsOfBytes bytes (p+64*j) m)
    (.cons (.name rfl) (.cons src (.cons (.name rfl) (.cons len
      (.cons (add (add (i := startFlag j) (j := rootFlag r) (.name rfl) (.name rfl)) (literal 2)) .nil)))))

/-- After j complete blocks, the remaining m bytes produce exactly the
same leaf as the direct formula for a chunk of length n. -/
theorem feedValue (shape : Leaves ds wide) (bytes : Bytes data) (legal : data.length < 2^64)
    (fits : p+n ≤ data.length) (r : Bool) (m j : Nat) (count : 64*j+m=n) (before : j ≤ (n-1)/64) :
    Gives ds (stepsName wide) (feedArgs data p j m r) ((operations data).leaf p n r).value := by
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    intro env xs actual
    apply (Value.call (by cases wide <;> decide) (by cases wide <;> decide) shape.2.2.1 (by rfl) actual _).mpr
    let ctx := (feedDef wide).params.zip (feedArgs data p j m r)
    have msg : Value ds ctx (arg 1) (.bytes data) := .name rfl
    have pos : AccordTree.Num ds ctx (arg 2) (p+64*j) := .name rfl
    have len : AccordTree.Num ds ctx (arg 3) m := .name rfl
    have ht : p/1024 < 2^64 := by omega
    have finish (small : m ≤ 64) : (operations data).leaf p n r =
        (operations data).block (prior (operations data) p j) (p+64*j) m (p/1024)
          (startFlag j + rootFlag r + 2) := by
      rw [Ops.leaf, show (n-1)/64 = j by omega, show n - 64*j = m by omega]
      rfl
    apply choose (less len (literal 64))
    · intro lt
      rw [finish (by omega)]
      exact lastBlock shape bytes ht j m r (by omega)
        (padValue shape (by omega) (.cons msg (.cons pos (.cons len .nil)))) len rfl
    intro ge
    apply choose (AccordTree.eq len (literal 64))
    · intro full
      subst m
      rw [finish (by omega)]
      exact lastBlock shape bytes ht j 64 r (by decide) (getBlock msg pos (by omega)) (literal 64) rfl
    intro ne
    have hflag : startFlag j < 2^32 := by unfold startFlag; split <;> decide
    refine bindVal (bytesValue shape.1 (prior (operations data) p j) _ _ 64 _ ht (by decide) hflag _
      (wordsOfBytes bytes (p+64*j) 64) (.cons (.name rfl) (.cons (getBlock msg pos (by omega))
        (.cons (.name rfl) (.cons (literal 64) (.cons (.name rfl) .nil)))))) ?_
    apply ih (m-64) (by omega) (j+1) (by omega) (by omega)
    rw [feedArgs, prior, show startFlag (j+1) = 0 by simp [startFlag],
        show p+64*(j+1) = p+64*j+64 by omega]
    exact .cons (.name rfl) (.cons (.name rfl)
      (.cons (add (i := p+64*j) (.name rfl) (literal 64))
        (.cons (sub (i := m) (.name rfl) (literal 64) (by omega))
          (.cons (.name rfl) (.cons (literal 0) (.cons (.name rfl) .nil))))))

theorem leafValue (shape : Leaves ds wide) (bytes : Bytes data) (legal : data.length < 2^64)
    (fits : p+n ≤ data.length) (r : Bool) :
    Gives ds (leafName wide) [.bytes data,.int p,.int n,.int (rootFlag r)] ((operations data).leaf p n r).value := by
  intro env xs actual
  apply (Value.call (by cases wide <;> decide) (by cases wide <;> decide) shape.2.1 (by rfl) actual _).mpr
  refine bindVal (initialValue _ _) ?_
  apply feedValue shape bytes legal fits r n 0 (by omega) (Nat.zero_le _)
  refine .cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl)
    (.cons (asCounter (by omega) ?_) (.cons (literal 1) (.cons (.name rfl) .nil))))))
  exact divide (i:=p) (.name rfl) (literal 1024) (by decide)

/-! The separate formulas for short inputs in both schedules. -/
namespace Syntax
open SExpr

def size := invoke "len" [arg 0]
def readN (n : Nat) := invoke "words" [slice (arg 0) (lit 0) (lit n)]

def zeroPadded (k i : Nat) :=
  let name := "v" ++ toString i
  let loop := "v" ++ toString (i+1)
  letx name (readN (4*k)) (each (ifx (bin "<" (localV (i+1)) (lit k))
      (index (localV i) (localV (i+1))) (wordLit 0)) loop (lit 0) (lit 16))

def shortMessage (wide : Bool) :=
  ifx (bin "==" size (lit 64)) (readN 64) <|
  ifx (bin "==" size (lit 48)) (zeroPadded 12 6) <|
  ifx (bin "==" size (lit 32)) (zeroPadded 8 4) <|
  ifx (bin "==" size (lit 16)) (zeroPadded 4 2) <|
  ifx (bin "==" size (lit 0)) (each (wordLit 0) "v1" (lit 0) (lit 16)) <|
  invoke "words" [invoke (padName wide) [arg 0,lit 0,size]]

def shortDef (wide : Bool) : Def := ⟨smallName wide,["a0"], letx "v0" initialCV <| letx "v8" (shortMessage wide) <|
  invoke "f4" [localV 0,localV 8,invoke "counter" [lit 0],size,lit 11]⟩
end Syntax

open Syntax

abbrev BaseShape (ds : List Def) (wide : Bool) :=
  Matches ds wide ∧ Leaves ds wide ∧ findDef ds (smallName wide) = some (shortDef wide)

/-- Complete words at the beginning of the input. The short-message
formula reads these without constructing a padded array of bytes. -/
private theorem readValue (bytes : Bytes data) (input : Value ds env (arg 0) (.bytes data))
    (k : Nat) (fits : 4*k ≤ data.length) :
    Value ds env (readN (4*k))
      (encoded ((List.range k).map fun i => (little (byteAt data 0 (4*k)) i).val)) := by
  have part := Value.slice input (literal 0) (literal (4*k)) (by omega) (by omega) (by omega)
  simp only [Int.natCast_zero, Int.sub_zero, Int.toNat_natCast, Int.toNat_zero] at part
  rw [prefixBytes (p:=0) (n:=4*k) (data:=data) (by omega)] at part
  refine ownValue (by decide) (by decide) part ?_
  have read := toWordsN _ (byteBound bytes 0 (4*k)) 0 k
  simp only [Val.bytes, List.range_eq_range',List.map_map,Function.comp_def,encoded]
  simp only [Nat.mul_zero] at read
  simp [builtin,read]

private theorem shortWords (shape : Leaves ds wide) (bytes : Bytes data)
    (input : Value ds env (arg 0) (.bytes data)) :
    Value ds env (shortMessage wide) (block data 0 data.length).value := by
  have len : AccordTree.Num ds env size data.length := Value.len (.cons input .nil)
  apply choose (AccordTree.eq len (literal 64))
  · intro n
    rw [n]
    exact readValue bytes input 16 (by omega)
  intro _
  apply choose (AccordTree.eq len (literal 48))
  · intro n
    rw [n]
    exact bindVal (readValue bytes input 12 (by omega)) ⟨6,rfl⟩
  intro _
  apply choose (AccordTree.eq len (literal 32))
  · intro n
    rw [n]
    exact bindVal (readValue bytes input 8 (by omega)) ⟨6,rfl⟩
  intro _
  apply choose (AccordTree.eq len (literal 16))
  · intro n
    rw [n]
    exact bindVal (readValue bytes input 4 (by omega)) ⟨6,rfl⟩
  intro _
  apply choose (AccordTree.eq len (literal 0))
  · intro n
    rw [n]
    exact ⟨4,rfl⟩
  intro _
  refine ownValue (by decide) (by decide)
    (padValue (p:=0) (n:=data.length) shape (by omega)
      (.cons input (.cons (literal 0) (.cons len .nil)))) ?_
  simp [Val.bytes,builtin,wordsOfBytes bytes,Block.value,encoded]

theorem shortValue (shape : BaseShape ds wide) (bytes : Bytes data) (small : data.length ≤ 64) :
    Gives ds (smallName wide) [.bytes data] ((operations data).leaf 0 data.length true).value := by
  intro env xs actual
  apply (Value.call (by cases wide <;> decide) (by cases wide <;> decide) shape.2.2 (by rfl) actual _).mpr
  refine bindVal (initialValue _ _) ?_
  refine bindVal (shortWords shape.2.1 bytes (.name rfl)) ?_
  rw [oneBlock _ _ small]
  exact firstValue shape.2.1.1 iv (block data 0 data.length) 0 data.length 11
    (by decide) (by omega) (by decide) (.cons (.name rfl) (.cons (.name rfl)
      (.cons ⟨3,rfl⟩ (.cons (.len (.cons (.name rfl) .nil)) (.cons (literal 11) .nil)))))

end AccordBlake
