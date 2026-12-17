import AccordLanes

namespace AccordBlake
open Ode AccordTree
open AccordTree.Terms (lit)
open Syntax

section
/-! Four quarter addresses describe every group of 4, 8 or 16 chunks.
Inactive quarters repeat a complete quarter, including its counters. -/

variable {ds : List Def} {env : List (String × Val)} {data : List Nat} {p w j : Nat}

def quarter (width q : Nat) := if width ≥ 16 then q else if width ≥ 8 then q % 2 else 0
def slot (width i : Nat) := 4 * quarter width (rev i / 4) + rev i % 4
def base (p w q : Nat) := p + 4096 * quarter w q
def atBlock (p w j i : Nat) := p + 1024 * slot w i + 64 * j
def indexOf (p w i : Nat) := p/1024 + slot w i

def available (data : List Nat) (p w : Nat) := ∀ q, q < 4 → base p w q + 4096 ≤ data.length

def qbytes (data : List Nat) (p w j n q : Nat) := segment data (base p w q + 64*j) n
def quarters (data : List Nat) (p w j n : Nat) := (List.range 4).map (qbytes data p w j n)
def rowBlocks (data : List Nat) (p w j i : Nat) := block data (atBlock p w j i) 64

/-- Convert byte positions within four quarter slices to positions
within the original message, including repeated quarters. -/
theorem quarterValue (shape : Layout ds) (bytes : Bytes data) (ok : available data p w)
    (step : j < 16) : Gives ds "f16" (quarters data p w j 3136) (blocks (rowBlocks data p w j)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.quarter (by rfl) actual _).mpr
  let ctx := quarterWords.params.zip (quarters data p w j 3136)
  let pieces := fun q => wordRun data (base p w q + 64*j) 784
  have read (q : Nat) (limit : q < 4) (src : Value ds ctx (arg q) (qbytes data p w j 3136 q)) :
      Value ds ctx (invoke "words" [arg q]) (pieces q) :=
    wordRunValue (count:=784) bytes (by have := ok q limit; omega) src
  refine bindVal (v := tab 4 pieces) ?_ ?_
  · apply tupleValue
    exact .cons (read 0 (by decide) (.name rfl)) (.cons (read 1 (by decide) (.name rfl))
      (.cons (read 2 (by decide) (.name rfl)) (.cons (read 3 (by decide) (.name rfl)) .nil)))
  apply buildTable
  intro k hk
  let e := ("v1",Val.int k)::("v0",tab 4 pieces)::ctx
  have i : AccordTree.Num ds e (localV 1) k := .name rfl
  have input : Value ds e (localV 0) (tab 4 pieces) := .name rfl
  have revV := reverseValue shape.backwards (k%16) (env:=e) (xs:=args [over 1 "%" 16])
    (.cons (rem i (literal 16) (by decide)) .nil)
  have limit := revBound (k%16) (by omega)
  have row := useTable input (divide revV (literal 4) (by decide)) (by omega)
  have pos := add (mul (literal 256) (rem revV (literal 4) (by decide))) (divide i (literal 16) (by decide))
  have result := blockIndex row pos (by omega) (by omega)
  have loc : base p w (rev (k%16)/4) + 64*j + 4*(256*(rev (k%16)%4)) = atBlock p w j (k%16) := by
    unfold atBlock slot base; omega
  rw [loc] at result
  exact result

/-- Two counter columns, a column of lengths and one of flags. -/
theorem controlValue {x : String} {c f : SExpr} (ts : Nat → Nat) (fl : Nat)
    (s : ∀ k : Nat, k < 32 → Value ds ((x,.int k)::env) c (countWord ts k))
    (flag : ∀ k : Nat, AccordTree.Num ds ((x,.int k)::env) f fl) :
    Value ds env (.each (.ifx (.bin "<" (.name x) (lit 32)) c
      (.ifx (.bin "<" (.name x) (lit 48)) (wordLit 64) (invoke "word" [f])))
      x (lit 0) (lit 64)) (controls ts 64 fl) := by
  rw [controlWords]
  apply buildTable
  intro k _
  have pos : AccordTree.Num ds ((x,.int k)::env) (.name x) k := .name (by simp [List.lookup])
  apply choose (less pos (literal 32))
  · intro h; rw [ite_eq_left h]; exact s k h
  intro h
  rw [ite_eq_right h]
  apply choose (less pos (literal 48))
  · intro lt; rw [ite_eq_left lt]; exact toWord (literal 64)
  · intro ge; rw [ite_eq_right ge]; exact toWord (flag k)

def advance (data : List Nat) (p w j fl : Nat) (hs : Nat → CV) (i : Nat) : CV :=
  (operations data).block (hs i) (atBlock p w j i) 64 (indexOf p w i) fl

def stepArgs (data : List Nat) (p w j fl : Nat) (hs : Nat → CV) :=
  [cvs hs] ++ quarters data p w j 3136 ++ [counters (indexOf p w),.int fl]

theorem stepValue (shape : Layout ds) (bytes : Bytes data) (ok : available data p w)
    (step : j < 16) (hs : Nat → CV) (fl : Nat) :
    Gives ds "f13" (stepArgs data p w j fl hs) (cvs (advance data p w j fl hs)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.step (by rfl) actual _).mpr
  refine bindVal (controlValue (indexOf p w) fl ?_ (fun _ => .name rfl)) ?_
  · intro k hk
    exact useTable (n:=32) (f:=countWord (indexOf p w)) (.name rfl) (.name rfl) hk
  refine bindVal (groupValue shape hs (rowBlocks data p w j) (indexOf p w) 64 fl
    (.cons (.name rfl) (.cons (quarterValue shape bytes ok step ⟨1,rfl⟩) (.cons (.name rfl) .nil)))) ?_
  exact takeCV (rows:=results hs (rowBlocks data p w j) (indexOf p w) 64 fl) (fun _ => .name rfl)

/-- Starting at block j, take a fixed number of bytes for a later step.
The four aliased quarters obey the same bound as four distinct ones. -/
theorem innerSlice {a : SExpr} (ok : available data p w)
    (q n off count : Nat) (small : q < 4) (fits : 64*j+n ≤ 4096) (part : 64*off+count ≤ n)
    (src : Value ds env a (qbytes data p w j n q)) :
    Value ds env (.slice a (lit (64*off)) (lit (64*off+count)))
      (qbytes data p w (j+off) count q) := by
  have result := partValue src (64*off) count (by have := ok q small; omega) part
  unfold qbytes
  rw [show base p w q + 64*(j+off) = base p w q + 64*j + 64*off by omega]
  exact result

/-- Four successive parameters name the same interval in each quarter.
The remaining arguments carry the counters and flags. -/
private theorem readFour {rest : SExpr} {vs : List Val} {a b c d : SExpr}
    (ok : available data p w) (n off count : Nat) (fits : 64*j+n ≤ 4096) (part : 64*off+count ≤ n)
    (ha : Value ds env a (qbytes data p w j n 0)) (hb : Value ds env b (qbytes data p w j n 1))
    (hc : Value ds env c (qbytes data p w j n 2)) (hd : Value ds env d (qbytes data p w j n 3))
    (tail : Values ds env rest vs) :
    let piece s := SExpr.slice s (lit (64*off)) (lit (64*off+count))
    Values ds env (.cons (piece a) (.cons (piece b) (.cons (piece c) (.cons (piece d) rest))))
      (quarters data p w (j+off) count ++ vs) := by
  exact .cons (innerSlice ok 0 n off count (by decide) fits part ha)
    (.cons (innerSlice ok 1 n off count (by decide) fits part hb)
    (.cons (innerSlice ok 2 n off count (by decide) fits part hc)
    (.cons (innerSlice ok 3 n off count (by decide) fits part hd) tail)))

def fourArgs (data : List Nat) (p w j first last : Nat) (hs : Nat → CV) :=
  [cvs hs] ++ quarters data p w j 3328 ++ [counters (indexOf p w),.int first,.int last]

def fourRows {A : Type} (s : Ops A) (p w j first last : Nat) (hs : Nat → A) : Nat → A :=
  fun i => stripe s (p+1024*slot w i) (indexOf p w i) j first last (hs i)

theorem fourValue (shape : Layout ds) (bytes : Bytes data) (ok : available data p w)
    (j : Nat) (step : j+4 ≤ 16) (hs : Nat → CV) (first last : Nat) :
    Gives ds "f12" (fourArgs data p w j first last hs)
      (cvs (fourRows (operations data) p w j first last hs)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.four (by rfl) actual _).mpr
  let a := advance data p w j first hs
  let b := advance data p w (j+1) 0 a
  let c := advance data p w (j+2) 0 b
  refine bindVal (stepValue (j:=j+0) shape bytes ok (by omega) hs first ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=j) ok 3328 0 3136 (by omega) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (.name rfl) .nil)))
  refine bindVal (stepValue (j:=j+1) shape bytes ok (by omega) a 0 ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=j) ok 3328 1 3136 (by omega) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (literal 0) .nil)))
  refine bindVal (stepValue (j:=j+2) shape bytes ok (by omega) b 0 ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=j) ok 3328 2 3136 (by omega) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (literal 0) .nil)))
  exact stepValue (j:=j+3) shape bytes ok (by omega) c last
    (.cons (.name rfl) (readFour (j:=j) ok 3328 3 3136 (by omega) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (.name rfl) .nil))))
end

section
/-! Which chunk is in each lane? Select a quarter and a chunk within
that quarter by the same reversal for the data and for the counter. -/

variable {ds : List Def} {env : List (String × Val)} {data : List Nat} {p w : Nat}

theorem repeatIV (ds : List Def) (env : List (String × Val)) :
    Value ds (("v0",iv.value)::env) spreadIV (cvs (fun _ => iv)) := by
  apply buildTable
  intro i hi
  exact selectWord (xs:=iv.words) (.name rfl) (divide (i:=i) (.name rfl) (literal 16) (by decide))
    (by change _ < 8; omega)

def qTime (p w q : Nat) := p/1024 + 4*quarter w q

def timeTable (p w : Nat) := tab 4 (fun q => .int (qTime p w q))
def counts16 (ts : Nat → Nat) := tab 16 fun i => .counter (ts i)

theorem indexBound (p w i : Nat) (legal : p < 2^64) (hi : i < 16) : indexOf p w i < 2^64 := by
  have h := revBound i hi
  unfold indexOf slot quarter
  split <;> (try split) <;> omega

theorem selectValue (shape : Layout ds) (legal : p < 2^64) :
    Value ds (("v3",timeTable p w)::env) selectCounters (counts16 (indexOf p w)) := by
  apply buildTable
  intro i hi
  have hit := revBound i hi
  let e := ("v4",Val.int i)::("v3",timeTable p w)::env
  have r := reverseValue shape.backwards i (env:=e) (xs:=args [localV 4]) ⟨1,rfl⟩
  apply asCounter (indexBound _ _ _ legal hi)
  have entry := useTable (n:=4) (f:=fun q => Val.int (qTime p w q)) (a:=localV 3) (.name rfl)
    (divide r (literal 4) (by decide)) (by omega)
  rw [indexOf,slot,← Nat.add_assoc]
  exact add (i:=qTime p w (rev i / 4)) entry (rem r (literal 4) (by decide))

theorem loCounter {a : SExpr} {t : Nat} (h : Value ds env a (.counter t)) :
    Value ds env (invoke "lo" [a]) (.word (word t).val) := ownValue (by decide) (by decide) h rfl

theorem hiCounter {a : SExpr} {t : Nat} (h : Value ds env a (.counter t)) (small : t < 2^64) :
    Value ds env (invoke "hi" [a]) (.word (word (t/2^32)).val) := by
  refine ownValue (by decide) (by decide) h ?_
  simp [builtin,word,W32,Nat.mod_eq_of_lt (show t/2^32 < 2^32 by omega)]

theorem splitValue (legal : p < 2^64) :
    Value ds (("v5",counts16 (indexOf p w))::env) splitCounters (counters (indexOf p w)) := by
  apply buildTable
  intro i hi
  let ctx := ("v6",Val.int i)::("v5",counts16 (indexOf p w))::env
  have num : AccordTree.Num ds ctx (localV 6) i := .name rfl
  have counts : Value ds ctx (localV 5) (counts16 (indexOf p w)) := .name rfl
  apply choose (less num (literal 16))
  · intro h; rw [countWord,ite_eq_left h,Nat.mod_eq_of_lt h]
    have picked := useTable counts num h
    exact loCounter picked
  · intro h; rw [countWord,ite_eq_right h,show i%16 = i-16 by omega]
    have picked := useTable counts (sub num (literal 16) (by omega)) (by omega)
    exact hiCounter picked (indexBound _ _ _ legal (by omega))

def sixteenArgs (data : List Nat) (p w : Nat) :=
  quarters data p w 0 4096 ++ (List.range 4).map (fun q => Val.int (qTime p w q))

/-- Settle the row order and the counters before instantiating compression. -/
theorem rowOrder {A : Type} (s : Ops A) (p w : Nat) :
    input (chunks s p) w =
      let a := fourRows s p w 0 1 0 (fun _ => s.iv)
      let b := fourRows s p w 4 0 0 a
      let c := fourRows s p w 8 0 0 b
      fourRows s p w 12 0 2 c := rfl

theorem sixteenValue (shape : Layout ds) (bytes : Bytes data) (legal : p < 2^64)
    (ok : available data p w) : Gives ds "f10" (sixteenArgs data p w)
      (cvs (input (chunks (operations data) p) w)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.sixteen (by rfl) actual _).mpr
  refine bindVal (initialValue _ _) ?_
  refine bindVal (repeatIV _ _) ?_
  refine bindVal (v:=timeTable p w) ⟨3,rfl⟩ ?_
  refine bindVal (selectValue (w:=w) shape legal) ?_
  refine bindVal (splitValue (w:=w) legal) ?_
  let s := operations data
  let a := fourRows s p w 0 1 0 (fun _ => iv)
  let b := fourRows s p w 4 0 0 a
  let c := fourRows s p w 8 0 0 b
  refine bindVal (fourValue shape bytes ok 0 (by decide) (fun _ => iv) 1 0 ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=0) ok 4096 0 3328 (by decide) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (literal 1) (.cons (literal 0) .nil))))
  refine bindVal (fourValue shape bytes ok 4 (by decide) a 0 0 ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=0) ok 4096 4 3328 (by decide) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (literal 0) (.cons (literal 0) .nil))))
  refine bindVal (fourValue shape bytes ok 8 (by decide) b 0 0 ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=0) ok 4096 8 3328 (by decide) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (literal 0) (.cons (literal 0) .nil))))
  refine bindVal (fourValue shape bytes ok 12 (by decide) c 0 2 ?_) ?_
  · exact .cons (.name rfl) (readFour (j:=0) ok 4096 12 3328 (by decide) (by decide)
      (.name rfl) (.name rfl) (.name rfl) (.name rfl) (.cons (.name rfl) (.cons (literal 0) (.cons (literal 2) .nil))))
  rw [rowOrder]
  exact .name rfl
end

section
/-! Reduction from parallel rows to one root. The 4-, 8- and 16-chunk
cases take only the quarters they need. The same reduction follows the
first parent step of the 32-chunk case. -/

variable {ds : List Def} {env : List (String × Val)} {data : List Nat} {a b : SExpr} {p h : Nat}

theorem reduceValue (shape : Layout ds) (data : List Nat) (p h : Nat) (r : Bool)
    (cv : Value ds env a (cvs (if h = 5 then twins (operations data) (chunks (operations data) p)
      else input (chunks (operations data) p) (2^h))))
    (root : AccordTree.Num ds env b (rootFlag r)) :
    Value ds env (combine a b h) (lanes (operations data) (chunks (operations data) p) h r).value := by
  let s := operations data
  let v := if h = 5 then twins s (chunks s p) else input (chunks s p) (2^h)
  let x := pair s v 8
  let y := pair s x 4
  let z := pair s y 2
  let step a w := invoke "f18" [a,lit w]
  have first : Value ds env (step a 8) (cvs x) := pairsValue shape data v 8 (.cons cv (.cons (literal 8) .nil))
  have second : Value ds env (step (step a 8) 4) (cvs y) :=
    pairsValue shape data x 4 (.cons first (.cons (literal 4) .nil))
  have third : Value ds env (step (step (step a 8) 4) 2) (cvs z) :=
    pairsValue shape data y 2 (.cons second (.cons (literal 2) .nil))
  unfold combine lanes
  by_cases small : h = 2
  · simp only [small,ite_true]
    subst h
    exact finishValue shape data x r 4 (by decide) (.cons first (.cons root (.cons (literal 4) .nil)))
  by_cases mid : h = 3
  · rw [ite_eq_right small,ite_eq_left mid,ite_eq_right small,ite_eq_left mid]
    exact finishValue shape data y r 2 (by decide) (.cons second (.cons root (.cons (literal 2) .nil)))
  · rw [ite_eq_right small,ite_eq_right mid,ite_eq_right small,ite_eq_right mid]
    exact finishValue shape data z r 1 (by decide) (.cons third (.cons root (.cons (literal 1) .nil)))

private theorem later (msg : Value ds env (arg 0) (.bytes data))
    (pos : AccordTree.Num ds env (arg 1) p) (i : Nat) (ok : p + 4096*(i+1) ≤ data.length) :
    Value ds env (.slice (arg 0) (.bin "+" (arg 1) (lit (4096*i)))
      (.bin "+" (arg 1) (lit (4096*(i+1))))) (segment data (p+4096*i) 4096) :=
  sliceValue msg (add pos (literal (4096*i))) (add pos (literal (4096*(i+1)))) (by omega) ok

theorem groupPart (shape : Layout ds) (bytes : Bytes data) (legal : data.length < 2^64)
    (p h : Nat) (r : Bool) (used : h ∈ [2,3,4]) (fits : p + cap h ≤ data.length) :
    Gives ds "f9" [.bytes data,.int p,.int (cap h),.int (rootFlag r)]
      (lanes (operations data) (chunks (operations data) p) h r).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.small (by rfl) actual _).mpr
  let ctx := quarterDef.params.zip [Val.bytes data,.int p,.int (cap h),.int (rootFlag r)]
  have off : AccordTree.Num ds ctx (arg 1) p := .name rfl
  refine bindVal (divide off (literal 1024) (by decide)) ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  have counts : h = 2 ∧ cap h = 4096 ∨ h = 3 ∧ cap h = 8192 ∨ h = 4 ∧ cap h = 16384 := by
    rcases used with rfl | rfl | rfl <;> decide
  let e := ("v0",Val.int (p/1024 : Nat))::ctx
  have msg : Value ds e (arg 0) (.bytes data) := .name rfl
  have pos : AccordTree.Num ds e (arg 1) p := .name rfl
  refine bindVal (sliceValue (m:=4096) msg pos (add pos (literal 4096)) rfl (by omega)) ?_
  let e1 := ("v1",segment data p 4096)::e
  have n : AccordTree.Num ds e1 (arg 2) (cap h) := .name rfl
  have hi : p < 2^64 := by omega
  apply choose (ge n (literal 16384))
  · intro k
    have eq : h = 4 := by omega
    subst h
    have ok : available data p 16 := by
      intro q hq; simp [base,quarter]; omega
    refine bindVal (later (data:=data) (p:=p) (.name rfl) (.name rfl) 1 (by omega)) ?_
    refine bindVal (later (data:=data) (p:=p) (.name rfl) (.name rfl) 2 (by omega)) ?_
    refine bindVal (later (data:=data) (p:=p) (.name rfl) (.name rfl) 3 (by omega)) ?_
    refine bindVal (sixteenValue shape bytes hi ok
       (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl)
       (.cons (.name rfl) (.cons (add (i:=p/1024) (.name rfl) (literal 4))
       (.cons (add (i:=p/1024) (.name rfl) (literal 8))
       (.cons (add (i:=p/1024) (.name rfl) (literal 12)) .nil))))))))) ?_
    exact reduceValue shape data p 4 r (.name rfl) (.name rfl)
  intro small
  apply choose (ge n (literal 8192))
  · intro k
    have eq : h = 3 := by omega
    subst h
    have ok : available data p 8 := by
      intro q hq; simp [base,quarter]; omega
    refine bindVal (later (data:=data) (p:=p) (.name rfl) (.name rfl) 1 (by omega)) ?_
    refine bindVal (sixteenValue shape bytes hi ok
       (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl)
       (.cons (.name rfl) (.cons (add (i:=p/1024) (.name rfl) (literal 4))
       (.cons (.name rfl) (.cons (add (i:=p/1024) (.name rfl) (literal 4)) .nil))))))))) ?_
    exact reduceValue shape data p 3 r (.name rfl) (.name rfl)
  · intro k
    have eq : h = 2 := by omega
    subst h
    have ok : available data p 4 := by
      intro q hq; simp [base,quarter]; omega
    refine bindVal (sixteenValue shape bytes hi ok ⟨1,rfl⟩) ?_
    exact reduceValue shape data p 2 r (.name rfl) (.name rfl)
end

end AccordBlake
