import Schedule

/-! Read the actual compression equations. The mathematical definition
in AccordBlake does not use the expression language or the verifier. -/
namespace AccordBlake
open Ode AccordTree
open AccordTree.Terms (lit)

namespace Syntax
open SExpr

def arg (i : Nat) := name ("a" ++ toString i)
def localV (i : Nat) := name ("v" ++ toString i)
def item (xs : SExpr) (i : Nat) := index xs (lit i)
def args (xs : List SExpr) := xs.foldr cons nil
def invoke (f : String) (xs : List SExpr) := call f (args xs)
def tuple (xs : List SExpr) := list (args xs)
def lets (pairs : List (String × SExpr)) (rest : SExpr) :=
  pairs.foldr (fun (x,e) body => letx x e body) rest

def xorTurn (a b : SExpr) (n : Nat) := bin ">>>" (bin "^" a b) (lit n)

def mixing : Def :=
  let s := item (arg 0)
  ⟨"f7", ["a0", "a1", "a2"], lets [
    ("v0", bin "+" (bin "+" (s 0) (s 1)) (arg 1)),
    ("v1", xorTurn (s 3) (localV 0) 16),
    ("v2", bin "+" (s 2) (localV 1)),
    ("v3", xorTurn (s 1) (localV 2) 12),
    ("v4", bin "+" (bin "+" (localV 0) (localV 3)) (arg 2)),
    ("v5", xorTurn (localV 1) (localV 4) 8),
    ("v6", bin "+" (localV 2) (localV 5)),
    ("v7", xorTurn (localV 3) (localV 6) 7)]
    (tuple ([4,7,6,5].map localV))⟩

def permutation : Def :=
  ⟨"f8", ["a0"], tuple ([2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8].map (item (arg 0)))⟩

def column (i : Nat) := invoke "f7" [tuple ([i,i+4,i+8,i+12].map (item (arg 0))),
  item (arg 1) (2*i), item (arg 1) (2*i+1)]

def diagonal (i : Nat) := invoke "f7" [tuple ([0,1,2,3].map fun j => item (localV ((i+j)%4)) j),
  item (arg 1) (2*i+8), item (arg 1) (2*i+9)]

def roundStep : Def :=
  ⟨"f6", ["a0", "a1"], lets [
    ("v0", column 0), ("v1", column 1), ("v2", column 2), ("v3", column 3),
    ("v4", diagonal 0), ("v5", diagonal 1), ("v6", diagonal 2), ("v7", diagonal 3)]
    (tuple ((List.range 16).map fun i => item (localV (4+(i%4+4-i/4)%4)) (i/4)))⟩

def wordLit (n : Nat) := invoke "word" [lit n]

def initial := tuple (((List.range 8).map (item (arg 0))) ++
  ([1779033703,3144134277,1013904242,2773480762].map wordLit) ++
  [invoke "lo" [arg 2], invoke "hi" [arg 2], invoke "lo" [arg 3], invoke "hi" [arg 3]])

def answer (result initial : SExpr) := tuple (((List.range 8).map fun i =>
    bin "^" (item result i) (item result (8+i))) ++
  ((List.range 8).map fun i => bin "^" (item result (8+i)) (item initial i)))

/-- The serial order starts with a block argument. A parallel lane
first collects its words into v2. The rounds then have the same form. -/
def passes : Nat → Nat → SExpr → SExpr → SExpr → SExpr
  | 0, _, state, _, key => answer state key
  | n+1, i, state, msg, key =>
    letx ("v" ++ toString i) (invoke "f6" [state,msg]) <|
    if n = 0 then answer (localV i) key else
    letx ("v" ++ toString (i+1)) (invoke "f8" [msg]) <|
    passes n (i+2) (localV i) (localV (i+1)) key

def stages (lane : Bool) :=
  passes 7 (if lane then 3 else 1) (localV 0) (if lane then localV 2 else arg 1)
    (if lane then localV 0 else arg 0)

def compression : Def :=
  ⟨"f5", ["a0","a1","a2","a3"], letx "v0" initial (stages false)⟩
end Syntax

open Syntax

def encoded (xs : List Nat) := Val.list (xs.map Val.word)

def Quad.value (q : Quad) := encoded q.words
def CV.value (h : CV) := encoded h.words
def Block.value (m : Block) := encoded m.words

variable {ds : List Def}

/-- Reduce the mixer itself. The witness bounds nesting in the expression,
not the input values. For the round, use this lemma at each of its eight calls. -/
theorem mixValue (shape : findDef ds "f7" = some mixing) (q : Quad) (a b : Word) :
    Gives ds "f7" [q.value, .word a.val, .word b.val] (q.mix a b).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape (by rfl) actual _).mpr
  exact ⟨14, rfl⟩

theorem permuteValue (shape : findDef ds "f8" = some permutation) (m : Block) :
    Gives ds "f8" [m.value] (permute m).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape (by rfl) actual _).mpr
  exact ⟨4, rfl⟩

theorem roundValue (step : findDef ds "f6" = some roundStep) (mix : findDef ds "f7" = some mixing)
    (s m : Block) : Gives ds "f6" [s.value, m.value] (round s m).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) step (by rfl) actual _).mpr
  refine bindVal (mixValue mix ⟨s.a.x,s.b.x,s.c.x,s.d.x⟩ m.a.x m.a.y ⟨4,rfl⟩) ?_
  refine bindVal (mixValue mix ⟨s.a.y,s.b.y,s.c.y,s.d.y⟩ m.a.z m.a.w ⟨4,rfl⟩) ?_
  refine bindVal (mixValue mix ⟨s.a.z,s.b.z,s.c.z,s.d.z⟩ m.b.x m.b.y ⟨4,rfl⟩) ?_
  refine bindVal (mixValue mix ⟨s.a.w,s.b.w,s.c.w,s.d.w⟩ m.b.z m.b.w ⟨4,rfl⟩) ?_
  let q := columns s m
  refine bindVal (mixValue mix ⟨q.a.x,q.b.y,q.c.z,q.d.w⟩ m.c.x m.c.y ⟨4,rfl⟩) ?_
  refine bindVal (mixValue mix ⟨q.b.x,q.c.y,q.d.z,q.a.w⟩ m.c.z m.c.w ⟨4,rfl⟩) ?_
  refine bindVal (mixValue mix ⟨q.c.x,q.d.y,q.a.z,q.b.w⟩ m.d.x m.d.y ⟨4,rfl⟩) ?_
  refine bindVal (mixValue mix ⟨q.d.x,q.a.y,q.b.z,q.c.w⟩ m.d.z m.d.w ⟨4,rfl⟩) ?_
  exact ⟨4, rfl⟩

abbrev Compression (ds : List Def) :=
  findDef ds "f5" = some compression ∧ findDef ds "f6" = some roundStep ∧
  findDef ds "f7" = some mixing ∧ findDef ds "f8" = some permutation

def inArgs (h : CV) (m : Block) (t n fl : Nat) : List Val :=
  [h.value, m.value, .counter t, .counter (n + 2^32 * fl)]

private theorem startValue (ds : List Def) (h : CV) (m : Block) (t n fl : Nat)
    (ht : t < 2^64) (hn : n < 2^32) (hf : fl < 2^32) :
    Value ds (compression.params.zip (inArgs h m t n fl)) initial (start h t n fl).value := by
  have hi : t / 2^32 % 2^32 = t / 2^32 := Nat.mod_eq_of_lt (by omega)
  have lo : (n + 2^32 * fl) % 2^32 = n := by omega
  have high : (n + 2^32 * fl) / 2^32 = fl := by omega
  change Value ds _ _ (encoded (h.words ++ iv.lo.words ++
    [t % 2^32, t / 2^32 % 2^32, n % 2^32, fl % 2^32]))
  have same : [t % 2^32, t / 2^32, (n + 2^32 * fl) % 2^32, (n + 2^32 * fl) / 2^32] =
      [t % 2^32, t / 2^32 % 2^32, n % 2^32, fl % 2^32] := by
    rw [hi, lo, high, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hf]
  rw [← same]
  exact ⟨5, rfl⟩

def startEnv (lane : Bool) (s m : Block) (h : CV) (rest : List (String × Val)) :=
  if lane then ("v2",m.value)::("v0",s.value)::rest
  else ("v0",s.value)::("a0",h.value)::("a1",m.value)::rest

/-- The seven rounds, all six message permutations and the final XORs. -/
theorem stagesValue (shape : Compression ds) (lane : Bool) (rest : List (String × Val))
    (h : CV) (m : Block) (t n fl : Nat) :
    Value ds (startEnv lane (start h t n fl) m h rest) (stages lane) (compress h m t n fl).value := by
  obtain ⟨_,step,mix,permutation⟩ := shape
  let stepValue := roundValue step mix
  let next := permuteValue permutation
  let s := start h t n fl
  refine bindVal (stepValue s m ⟨1,by cases lane <;> rfl⟩) ?_
  let s1 := round s m
  let m1 := permute m
  refine bindVal (next m ⟨1,by cases lane <;> rfl⟩) ?_
  refine bindVal (stepValue s1 m1 ⟨1,by cases lane <;> rfl⟩) ?_
  let s2 := round s1 m1
  let m2 := permute m1
  refine bindVal (next m1 ⟨1,by cases lane <;> rfl⟩) ?_
  refine bindVal (stepValue s2 m2 ⟨1,by cases lane <;> rfl⟩) ?_
  let s3 := round s2 m2
  let m3 := permute m2
  refine bindVal (next m2 ⟨1,by cases lane <;> rfl⟩) ?_
  refine bindVal (stepValue s3 m3 ⟨1,by cases lane <;> rfl⟩) ?_
  let s4 := round s3 m3
  let m4 := permute m3
  refine bindVal (next m3 ⟨1,by cases lane <;> rfl⟩) ?_
  refine bindVal (stepValue s4 m4 ⟨1,by cases lane <;> rfl⟩) ?_
  let s5 := round s4 m4
  let m5 := permute m4
  refine bindVal (next m4 ⟨1,by cases lane <;> rfl⟩) ?_
  refine bindVal (stepValue s5 m5 ⟨1,by cases lane <;> rfl⟩) ?_
  let s6 := round s5 m5
  let m6 := permute m5
  refine bindVal (next m5 ⟨1,by cases lane <;> rfl⟩) ?_
  refine bindVal (stepValue s6 m6 ⟨1,by cases lane <;> rfl⟩) ?_
  exact ⟨5,by cases lane <;> rfl⟩

theorem compressValue (shape : Compression ds) (h : CV) (m : Block) (t n fl : Nat)
    (ht : t < 2^64) (hn : n < 2^32) (hf : fl < 2^32) :
    Gives ds "f5" (inArgs h m t n fl) (compress h m t n fl).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.1 (by rfl) actual _).mpr
  refine bindVal (startValue ds h m t n fl ht hn hf) ?_
  exact stagesValue shape false [("a2",.counter t),("a3",.counter (n+2^32*fl))] h m t n fl

/-! From the sixteen output words of compression to an eight-word
chaining value. Check both conversions between bytes and words. -/
namespace Syntax
open SExpr

def initialCV := tuple ([1779033703,3144134277,1013904242,2773480762,
    1359893119,2600822924,528734635,1541459225].map wordLit)

def firstEight : Def :=
  let ctl := invoke "counter" [bin "+" (arg 3) (bin "*" (lit 4294967296) (arg 4))]
  ⟨"f4",["a0","a1","a2","a3","a4"],
    letx "v0" (invoke "f5" [arg 0,arg 1,arg 2,ctl])
      (each (index (localV 0) (localV 1)) "v1" (lit 0) (lit 8))⟩

def blockBytes : Def :=
  ⟨"f3",["a0","a1","a2","a3","a4"],
    invoke "f4" [arg 0,invoke "words" [arg 1],arg 2,arg 3,arg 4]⟩

def merge : Def :=
  let child i := (List.range 8).map (item (arg i))
  ⟨"f2",["a0","a1","a2"],
    letx "v0" initialCV <| letx "v1" (tuple (child 0 ++ child 1)) <|
    invoke "f3" [localV 0,invoke "bytes_of" [localV 1],invoke "counter" [lit 0],lit 64,arg 2]⟩
end Syntax

open Syntax
abbrev Blocks (ds : List Def) := Compression ds ∧ findDef ds "f4" = some firstEight ∧
  findDef ds "f3" = some blockBytes ∧ findDef ds "f2" = some merge

variable {env : List (String × Val)} {a : SExpr}

theorem ownValue {f : String} {v z : Val} (hf : (f == "len") = false) (ho : own.contains f = true)
    (h : Value ds env a v) (ok : builtin f [v] = some z) : Value ds env (invoke f [a]) z := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1, ?_⟩
  simp only [invoke,args,List.foldr,evalSpec,evalList,hk,hf,ho,ok]
  rfl

theorem initialValue (ds : List Def) (env : List (String × Val)) :
    Value ds env initialCV iv.value := ⟨4, rfl⟩

theorem asCounter {t : Nat} (ht : t < 2^64) (term : Value ds env a (.int t)) :
    Value ds env (invoke "counter" [a]) (.counter t) :=
  ownValue (by decide) (by decide) term (by simp [builtin,Nat.mod_eq_of_lt ht])

theorem firstValue (shape : Blocks ds) (h : CV) (m : Block) (t n fl : Nat)
    (ht : t < 2^64) (hn : n < 2^32) (hf : fl < 2^32) :
    Gives ds "f4" [h.value,m.value,.counter t,.int n,.int fl]
      (compress h m t n fl).first.value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.2.1 (by rfl) actual _).mpr
  refine bindVal (compressValue shape.1 h m t n fl ht hn hf
    (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) (.cons ?_ .nil))))) ?_
  · apply asCounter (by omega)
    refine Value.bin (y := .int (4294967296 * fl : Nat)) (.name rfl)
      (Value.bin (Value.num (by decide)) (.name rfl) ?_) ?_ <;> simp [binop]
  · exact ⟨5,rfl⟩

theorem bytesValue (shape : Blocks ds) (h : CV) (m : Block) (t n fl : Nat)
    (ht : t < 2^64) (hn : n < 2^32) (hf : fl < 2^32)
    (bs : List Val) (bytes : toWords bs = some (m.words.map Val.word)) :
    Gives ds "f3" [h.value,.list bs,.counter t,.int n,.int fl]
      (compress h m t n fl).first.value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.2.2.1 (by rfl) actual _).mpr
  refine firstValue shape h m t n fl ht hn hf
    (.cons (.name rfl) (.cons ?_ (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) .nil)))))
  exact ownValue (v := .list bs) (by decide) (by decide) (.name rfl)
    (by simp [builtin,bytes, Block.value, encoded])

theorem Block.bounds (m : Block) : ∀ w ∈ m.words, w < W32 := by
  simp [Block.words, Quad.words, W32]

theorem outputBytes (ws : List Nat) (ok : ∀ w ∈ ws, w < W32) :
    ofWords (ws.map Val.word) = some (wordBytes ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at ok
    simp [ofWords,ok.1,ih ok.2,wordBytes]

theorem mergeValue (shape : Blocks ds) (l r : CV) (fl : Nat) (limit : fl < 2^32) :
    Gives ds "f2" [l.value,r.value,.int fl]
      (compress iv (parentBlock l r) 0 64 fl).first.value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.2.2.2 (by rfl) actual _).mpr
  let msg := parentBlock l r
  refine bindVal (initialValue _ _) ?_
  refine bindVal (v := msg.value) ⟨4,rfl⟩ ?_
  refine bytesValue shape iv msg 0 64 fl (by decide) (by decide) limit (wordBytes msg.words)
    (toWords_wordBytes _ msg.bounds)
    (.cons (.name rfl) (.cons ?_ (.cons ⟨3,rfl⟩ (.cons ⟨1,rfl⟩ (.cons (.name rfl) .nil)))))
  exact ownValue (v := msg.value) (by decide) (by decide) (.name rfl)
    (by simp [Block.value,encoded,builtin,outputBytes _ msg.bounds])

abbrev Bytes (data : List Nat) : Prop := ∀ b ∈ data, b < 256

def padded (data : List Nat) (p n : Nat) : List Nat := (List.range 64).map (byteAt data p n)

theorem dataWord {f : Nat → Nat} (bytes : ∀ k, f k < 256) (j : Nat) :
    (little f j).val = f (4*j) + 256 * f (4*j+1) + 65536 * f (4*j+2) + 16777216 * f (4*j+3) := by
  have b0 := bytes (4*j)
  have b1 := bytes (4*j+1)
  have b2 := bytes (4*j+2)
  have b3 := bytes (4*j+3)
  exact Nat.mod_eq_of_lt (by omega)

/-- The decoder's grouping of the bytes into words has no dependence
on how the producer read them. -/
theorem toWordsN (f : Nat → Nat) (bytes : ∀ k, f k < 256) (j n : Nat) :
    toWords ((List.range' (4*j) (4*n)).map fun i => Val.int (f i)) =
      some ((List.range' j n).map fun i => Val.word (little f i).val) := by
  induction n generalizing j with
  | zero => simp [toWords]
  | succ n ih =>
    have tail := ih (j+1)
    rw [Nat.mul_succ] at tail
    rw [Nat.mul_succ]
    simp only [List.range'_succ, List.map_cons]
    rw [toWords]
    have below : ∀ k, (f k : Int) < 256 := fun k => by have := bytes k; omega
    rw [ite_eq_left (by simp [below])]
    rw [tail, Option.map_some, dataWord bytes]
    simp

theorem byteBound {data : List Nat} (bytes : Bytes data) (p n j : Nat) : byteAt data p n j < 256 := by
  unfold byteAt
  split
  · cases h : data[p+j]? with
    | none => decide
    | some x => exact bytes x (List.mem_of_getElem? h)
  · decide

theorem wordsOfBytes {data : List Nat} (bytes : Bytes data) (p n : Nat) :
    toWords ((padded data p n).map fun b : Nat => Val.int b) =
      some ((block data p n).words.map Val.word) := by
  have h := toWordsN _ (byteBound bytes p n) 0 16
  simp only [padded, List.range_eq_range', List.map_map, Function.comp_def]
  exact h

theorem prefixBytes {data : List Nat} {p n : Nat} (fits : p+n ≤ data.length) :
    (data.drop p).take n = (List.range n).map (byteAt data p n) := by
  apply List.ext_getElem
  · simp; omega
  intro i _ hi
  have small : i < n := by simpa using hi
  simp [byteAt, small, List.getElem?_eq_getElem (show p+i < data.length by omega)]

theorem fullBytes {data : List Nat} {p : Nat} (fits : p+64 ≤ data.length) :
    (data.drop p).take 64 = padded data p 64 := prefixBytes fits

end AccordBlake
