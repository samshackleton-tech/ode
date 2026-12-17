import AccordGroups

namespace AccordBlake
open Ode AccordTree
open AccordTree.Terms (lit)
open Syntax

section
/-! The two vectors for 32 chunks use the same reversed index, one for
even and one for odd chunk numbers. A pass reads one block per chunk. -/

variable {ds : List Def} {env : List (String × Val)} {data : List Nat} {p j side : Nat}

abbrev Double := Nat → Nat → CV

def twoCV (hs : Double) :=
  tab 256 fun k => .word ((hs (k/128) (k%16)).words.getD (k/16%8) 0)

def chunk (side i : Nat) := 2 * rev i + side

def clock (p side i : Nat) := p/1024 + chunk side i

def twoCT (p : Nat) := tab 64 fun k => countWord (clock p (k/32)) (k%32)

def message (data : List Nat) (p j side i : Nat) :=
  block data (p + 1024 * chunk side i + 64*j) 64

def sideArgs (data : List Nat) (p j fl side : Nat) (hs : Double) : List Val :=
  [twoCV hs, segment data (p+64*j) 31808, twoCT p, .int fl, .int side]

def sideRows (data : List Nat) (p j fl : Nat) (hs : Double) (side : Nat) :=
  results (hs side) (message data p j side) (clock p side) 64 fl

private def sideEnv (data : List Nat) (p j fl side : Nat) (hs : Double) :=
  sideDef.params.zip (sideArgs data p j fl side hs)

private theorem getSide (ds : List Def) (data : List Nat) (p j fl side : Nat) (hs : Double)
    (which : side ≤ 1) : Value ds (("v0",wordRun data (p+64*j) 7952)::sideEnv data p j fl side hs)
    sideCV (cvs (hs side)) := by
  apply buildTable
  intro k hk
  let e := ("v1",Val.int k)::("v0",wordRun data (p+64*j) 7952)::sideEnv data p j fl side hs
  have xs : Value ds e (arg 0) (twoCV hs) := .name rfl
  have s : AccordTree.Num ds e (arg 4) side := .name rfl
  have i : AccordTree.Num ds e (localV 1) k := .name rfl
  have got := useTable xs (add (mul (literal 128) s) i) (by omega)
  rw [show (128*side+k)/128 = side by omega,
      show (128*side+k)%16 = k%16 by omega,show (128*side+k)/16%8 = k/16 by omega] at got
  exact got

private theorem getMessage (shape : Layout ds) (data : List Nat) (p j fl side : Nat) (hs : Double)
    (which : side ≤ 1) : Value ds (("v2",cvs (hs side))::("v0",wordRun data (p+64*j) 7952)::
      sideEnv data p j fl side hs) sideBlock (blocks (message data p j side)) := by
  apply buildTable
  intro k hk
  let e := ("v3",Val.int k)::("v2",cvs (hs side))::("v0",wordRun data (p+64*j) 7952)::
    sideEnv data p j fl side hs
  have i : AccordTree.Num ds e (localV 3) k := .name rfl
  have s : AccordTree.Num ds e (arg 4) side := .name rfl
  have input : Value ds e (localV 0) (wordRun data (p+64*j) 7952) := .name rfl
  have r := reverseValue shape.backwards (k%16) (env:=e) (xs:=args [over 3 "%" 16])
    (.cons (rem i (literal 16) (by decide)) .nil)
  have limit := revBound (k%16) (by omega)
  have pos := add (mul (add (mul (literal 2) r) s) (literal 256)) (divide i (literal 16) (by decide))
  have result := blockIndex input pos (by omega) (by omega)
  rw [show p+64*j+4*((2*rev (k%16)+side)*256) = p+1024*chunk side (k%16)+64*j by unfold chunk; omega] at result
  exact result

private theorem getControl (ds : List Def) (data : List Nat) (p j fl side : Nat) (hs : Double)
    (which : side ≤ 1) : Value ds (("v4",blocks (message data p j side))::("v2",cvs (hs side))::
      ("v0",wordRun data (p+64*j) 7952)::sideEnv data p j fl side hs) sideCtr (controls (clock p side) 64 fl) := by
  refine controlValue _ _ ?_ (fun _ => .name rfl)
  intro k hk
  let e := ("v5",Val.int k)::("v4",blocks (message data p j side))::("v2",cvs (hs side))::
    ("v0",wordRun data (p+64*j) 7952)::sideEnv data p j fl side hs
  have xs : Value ds e (arg 2) (twoCT p) := .name rfl
  have i : AccordTree.Num ds e (localV 5) k := .name rfl
  have s : AccordTree.Num ds e (arg 4) side := .name rfl
  have picked := useTable xs (add (mul (literal 32) s) i) (by omega)
  rw [show (32*side+k)/32 = side by omega,show (32*side+k)%32 = k by omega] at picked
  exact picked

theorem sideValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (step : j < 16) (fl : Nat) (hs : Double) (which : side ≤ 1) :
    Gives ds "f28" (sideArgs data p j fl side hs) (blocks (sideRows data p j fl hs side)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.side (by rfl) actual _).mpr
  refine bindVal (wordRunValue (p:=p+64*j) (count:=7952) bytes (by omega) (.name rfl)) ?_
  refine bindVal (getSide ds data p j fl side hs which) ?_
  refine bindVal (getMessage shape data p j fl side hs which) ?_
  refine bindVal (getControl ds data p j fl side hs which) ?_
  exact groupValue shape (hs side) (message data p j side) (clock p side) 64 fl ⟨1,rfl⟩

def bothRows (data : List Nat) (p j fl : Nat) (hs : Double) : Double :=
  fun side i => (sideRows data p j fl hs side i).first

def bothArgs (data : List Nat) (p j fl : Nat) (hs : Double) : List Val :=
  [twoCV hs,segment data (p+64*j) 31808,twoCT p,.int fl]

theorem bothValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (step : j < 16) (fl : Nat) (hs : Double) :
    Gives ds "f27" (bothArgs data p j fl hs) (twoCV (bothRows data p j fl hs)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.both (by rfl) actual _).mpr
  refine bindVal (sideValue shape bytes fits step fl hs (side:=0) (by decide) ⟨1,rfl⟩) ?_
  refine bindVal (sideValue shape bytes fits step fl hs (side:=1) (by decide) ⟨1,rfl⟩) ?_
  apply buildTable
  intro k hk
  let e := ("v2",Val.int k)::("v1",blocks (sideRows data p j fl hs 1))::
    ("v0",blocks (sideRows data p j fl hs 0))::dualDef.params.zip (bothArgs data p j fl hs)
  have i : AccordTree.Num ds e (localV 2) k := .name rfl
  apply choose (less i (literal 128))
  · intro h
    have low : Value ds e (localV 0) (blocks (sideRows data p j fl hs 0)) := .name rfl
    have pick := useTable low i (by omega)
    rw [show k/128 = 0 by omega, show k/16%8 = k/16 by omega]
    rw [firstEightWords _ _ (by omega)] at pick
    exact pick
  · intro h
    have high : Value ds e (localV 1) (blocks (sideRows data p j fl hs 1)) := .name rfl
    have pick := useTable high (sub i (literal 128) (by omega)) (by omega)
    rw [show k/128 = 1 by omega]
    rw [show (k-128)%16 = k%16 by omega,show (k-128)/16 = k/16%8 by omega,
        firstEightWords _ _ (by omega)] at pick
    exact pick
end

section
/-! Two, four, eight and sixteen blocks in succession. Adjacent blocks
keep their chunk number. Only the two boundary flags change. -/

variable {ds : List Def} {env : List (String × Val)} {data : List Nat} {p j : Nat}

def pairArgs (data : List Nat) (p j k first last : Nat) (hs : Double) : List Val :=
  [twoCV hs,segment data (p+64*j) (31744+64*k),twoCT p,.int first,.int last]

def pairRows (data : List Nat) (p j first last : Nat) (hs : Double) :=
  bothRows data p (j+1) last (bothRows data p j first hs)

def quartet (data : List Nat) (p j first last : Nat) (hs : Double) :=
  pairRows data p (j+2) 0 last (pairRows data p j first 0 hs)

def octet (data : List Nat) (p j first last : Nat) (hs : Double) :=
  quartet data p (j+4) 0 last (quartet data p j first 0 hs)

private theorem subBlock {a : SExpr} (fits : p+32768 ≤ data.length) (k off : Nat)
    (limit : j+2*k ≤ 16) (col : off ≤ k)
    (dataV : Value ds env a (segment data (p+64*j) (31744+64*(2*k)))) :
    Value ds env (.slice a (lit (64*off)) (lit (64*off+31744+64*k)))
      (segment data (p+64*(j+off)) (31744+64*k)) := by
  rw [Nat.add_assoc (64*off),show p+64*(j+off) = p+64*j+64*off by omega]
  exact partValue dataV _ _ (by omega) (by omega)

theorem twoValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (step : j+2 ≤ 16) (hs : Double) (a b : Nat) :
    Gives ds "f26" (pairArgs data p j 2 a b hs) (twoCV (pairRows data p j a b hs)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.two (by rfl) actual _).mpr
  refine bindVal (bothValue shape bytes fits (j:=j) (by omega) a hs ?_) ?_
  · exact .cons (.name rfl) (.cons (subBlock fits 1 0 step (by decide) (.name rfl))
      (.cons (.name rfl) (.cons (.name rfl) .nil)))
  exact bothValue shape bytes fits (j:=j+1) (by omega) b (bothRows data p j a hs)
    (.cons (.name rfl) (.cons (subBlock fits 1 1 step (by decide) (.name rfl))
      (.cons (.name rfl) (.cons (.name rfl) .nil))))

theorem quartetValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (step : j+4 ≤ 16) (hs : Double) (a b : Nat) :
    Gives ds "f25" (pairArgs data p j 4 a b hs) (twoCV (quartet data p j a b hs)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.fourBoth (by rfl) actual _).mpr
  refine bindVal (twoValue shape bytes fits (j:=j) (by omega) hs a 0 ?_) ?_
  · exact .cons (.name rfl) (.cons (subBlock fits 2 0 step (by decide) (.name rfl))
      (.cons (.name rfl) (.cons (.name rfl) (.cons (literal 0) .nil))))
  exact twoValue shape bytes fits (j:=j+2) (by omega) (pairRows data p j a 0 hs) 0 b
    (.cons (.name rfl) (.cons (subBlock fits 2 2 step (by decide) (.name rfl))
      (.cons (.name rfl) (.cons (literal 0) (.cons (.name rfl) .nil)))))

theorem octetValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (step : j+8 ≤ 16) (hs : Double) (a b : Nat) :
    Gives ds "f24" (pairArgs data p j 8 a b hs) (twoCV (octet data p j a b hs)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.eightBoth (by rfl) actual _).mpr
  refine bindVal (quartetValue shape bytes fits (j:=j) (by omega) hs a 0 ?_) ?_
  · exact .cons (.name rfl) (.cons (subBlock fits 4 0 step (by decide) (.name rfl))
      (.cons (.name rfl) (.cons (.name rfl) (.cons (literal 0) .nil))))
  exact quartetValue shape bytes fits (j:=j+4) (by omega) (quartet data p j a 0 hs) 0 b
    (.cons (.name rfl) (.cons (subBlock fits 4 4 step (by decide) (.name rfl))
      (.cons (.name rfl) (.cons (literal 0) (.cons (.name rfl) .nil)))))

private theorem spreadValue (ds : List Def) (env : List (String × Val)) :
    Value ds (("v0",iv.value)::env) repeatBoth (twoCV (fun _ _ => iv)) := by
  apply buildTable
  intro i _
  exact selectWord (xs:=iv.words) (.name rfl)
    (rem (divide (i:=i) (.name rfl) (literal 16) (by decide)) (literal 8) (by decide))
    (by change _ < 8; omega)

def bothNumbers (p : Nat) := tab 32 fun i => .counter (clock p (i/16) (i%16))

theorem clockBound (p side i : Nat) (legal : p < 2^64) (hi : i < 16) (which : side ≤ 1) :
    clock p side i < 2^64 := by
  have h := revBound _ hi
  unfold clock chunk; omega

private def fullEnv (data : List Nat) (p : Nat) :=
  [("v2",twoCV (fun _ _ => iv)),("v0",iv.value),("a0",segment data p 32768),("a1",.int (p/1024 : Nat))]

theorem numbersValue (shape : Layout ds) (data : List Nat) (legal : p < 2^64) :
    Value ds (fullEnv data p) pairNumbers (bothNumbers p) := by
  apply buildTable
  intro i hi
  let e := ("v3",Val.int i)::fullEnv data p
  have pos : AccordTree.Num ds e (localV 3) i := .name rfl
  have ctr : AccordTree.Num ds e (arg 1) (p/1024) := .name rfl
  have r := reverseValue shape.backwards (i%16) (env:=e) (xs:=args [over 3 "%" 16])
    (.cons (rem pos (literal 16) (by decide)) .nil)
  apply asCounter (clockBound _ _ _ legal (by omega) (by omega))
  rw [clock,chunk,← Nat.add_assoc]
  exact add (add ctr (mul (literal 2) r)) (divide pos (literal 16) (by decide))

theorem halvesValue (legal : p < 2^64) :
    Value ds (("v4",bothNumbers p)::env) pairCounters (twoCT p) := by
  apply buildTable
  intro i hi
  let e := ("v5",Val.int i)::("v4",bothNumbers p)::env
  have pos : AccordTree.Num ds e (localV 5) i := .name rfl
  have ctr : Value ds e (localV 4) (bothNumbers p) := .name rfl
  have selected := useTable ctr (add (mul (divide pos (literal 32) (by decide)) (literal 16))
    (rem pos (literal 16) (by decide))) (by omega)
  rw [show (i/32*16+i%16)/16 = i/32 by omega,show (i/32*16+i%16)%16 = i%32%16 by omega] at selected
  apply choose (AccordTree.eq (rem (divide pos (literal 16) (by decide)) (literal 2) (by decide)) (literal 0))
  · intro h; rw [countWord,ite_eq_left (by omega)]; exact loCounter selected
  · intro h; rw [countWord,ite_eq_right (by omega)]
    exact hiCounter selected (clockBound _ _ _ legal (by omega) (by omega))

def bothLeaves (data : List Nat) (p side i : Nat) := chunks (operations data) p (chunk side i) false

theorem fullValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (legal : p < 2^64) : Gives ds "f23" [segment data p 32768,.int (p/1024 : Nat)]
      (twoCV (bothLeaves data p)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.chunkRows (by rfl) actual _).mpr
  refine bindVal (initialValue _ _) ?_
  refine bindVal (spreadValue _ _) ?_
  refine bindVal (numbersValue shape data legal) ?_
  refine bindVal (halvesValue legal) ?_
  let cs := octet data p 0 1 0 (fun _ _ => iv)
  refine bindVal (octetValue shape bytes fits (j:=0) (by decide) (fun _ _ => iv) 1 0 ?_) ?_
  · exact .cons (.name rfl) (.cons (partValue (.name rfl) 0 32256 fits (by decide))
      (.cons (.name rfl) (.cons (literal 1) (.cons (literal 0) .nil))))
  exact octetValue shape bytes fits (j:=8) (by decide) cs 0 2
    (.cons (.name rfl) (.cons (partValue (.name rfl) 512 32256 fits (by decide))
      (.cons (.name rfl) (.cons (literal 0) (.cons (literal 2) .nil)))))

/-- The same pair of lanes supplies the left then the right child. -/
def firstPairs (hs : Double) (i : Nat) := parentBlock (hs 0 i) (hs 1 i)

theorem childOrder (hs : Double) (combine : Block → CV) :
    (fun i => combine (parentBlock (hs 0 i) (hs 1 i))) = (fun i => combine (firstPairs hs i)) := rfl

/-- Join even and odd children as two halves of the same parent block.
No reordering of the lanes is needed for this step. -/
theorem pairedWords (hs : Double) : twoCV hs = blocks (firstPairs hs) := by
  apply tabEq
  intro i hi
  change i < 256 at hi
  have joined : (firstPairs hs (i%16)).words = (hs 0 (i%16)).words ++ (hs 1 (i%16)).words := rfl
  have len : (hs 0 (i%16)).words.length = 8 := rfl
  dsimp only
  rw [joined]
  by_cases side : i < 128
  · rw [show i/128 = 0 by omega,show i/16%8 = i/16 by omega]
    unfold List.getD
    rw [List.getElem?_append_left (by omega)]
  · rw [show i/128 = 1 by omega,show i/16%8 = i/16-8 by omega]
    unfold List.getD
    rw [List.getElem?_append_right (by omega),len]

theorem firstParentValue (shape : Layout ds) (data : List Nat) (hs : Double) :
    Gives ds "f22" [twoCV hs] (cvs (fun i => (operations data).parent (hs 0 i) (hs 1 i) false)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.first (by rfl) actual _).mpr
  rw [pairedWords]
  refine bindVal (initialValue _ _) ?_
  refine bindVal (repeatIV _ _) ?_
  refine bindVal (controlValue (fun _ => 0) 4 ?_ (fun _ => literal 4)) ?_
  · intro k hk
    rw [countWord]
    split <;> exact toWord (literal 0)
  refine bindVal (groupValue shape (fun _ => iv) (firstPairs hs) (fun _ => 0) 64 4 ⟨1,rfl⟩) ?_
  let compressParent := fun m => (compress iv m 0 64 4).first
  change Value ds _ _ (cvs (fun i => compressParent (parentBlock (hs 0 i) (hs 1 i))))
  rw [childOrder hs compressParent]
  exact takeCV (rows:=results (fun _ => iv) (firstPairs hs) (fun _ => 0) 64 4) (fun _ => .name rfl)

/-- Match siblings for any operations, without reducing the hash function. -/
theorem twinOrder {A : Type} (s : Ops A) (p : Nat) :
    twins s (chunks s p) = fun i => s.parent (chunks s p (chunk 0 i) false)
      (chunks s p (chunk 1 i) false) false := rfl

theorem firstLevelValue (shape : Layout ds) (bytes : Bytes data) (fits : p+32768 ≤ data.length)
    (legal : p < 2^64) : Gives ds "f21" [segment data p 32768,.int (p/1024 : Nat)]
      (cvs (twins (operations data) (chunks (operations data) p))) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.joined (by rfl) actual _).mpr
  rw [twinOrder]
  exact firstParentValue shape data (bothLeaves data p) (.cons (fullValue shape bytes fits legal ⟨1,rfl⟩) .nil)

theorem doublePart (shape : Layout ds) (bytes : Bytes data) (legal : data.length < 2^64)
    (p : Nat) (r : Bool) (fits : p+32768 ≤ data.length) :
    Gives ds "f20" [segment data p 32768,.int (p/1024 : Nat),.int (rootFlag r)]
      (lanes (operations data) (chunks (operations data) p) 5 r).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.last (by rfl) actual _).mpr
  refine bindVal (firstLevelValue shape bytes fits (by omega) ⟨1,rfl⟩) ?_
  exact reduceValue shape data p 5 r (.name rfl) (.name rfl)
end

end AccordBlake
