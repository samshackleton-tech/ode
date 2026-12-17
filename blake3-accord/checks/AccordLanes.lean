import AccordLayout

namespace AccordBlake
open Ode AccordTree
open AccordTree.Terms (lit)
open Syntax

section
/-! Word columns and the sixteen independent lanes of a parallel
compression. The group operation takes whole columns, but every output
word comes from one row of the mathematical compression. -/

variable {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}

def tab (n : Nat) (f : Nat → Val) : Val := .list ((List.range n).map f)

theorem tabEq {f g : Nat → Val} (n : Nat) (h : ∀ i, i < n → f i = g i) : tab n f = tab n g := by
  unfold tab
  exact congrArg Val.list (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem useTable {n : Nat} {f : Nat → Val} (table : Value ds env a (tab n f))
    (pos : AccordTree.Num ds env b i) (ok : i < n) : Value ds env (.index a b) (f i) := by
  obtain ⟨k,hk⟩ := table
  obtain ⟨m,hm⟩ := pos
  refine ⟨max k m+1,?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds k hk _ (Nat.le_max_left ..), evalSpec_mono ds m hm _ (Nat.le_max_right ..)]
  simp [tab,ok]

theorem selectWord {xs : List Nat} (table : Value ds env a (encoded xs))
    (pos : AccordTree.Num ds env b i) (ok : i < xs.length) :
    Value ds env (.index a b) (.word (xs.getD i 0)) := by
  obtain ⟨k,hk⟩ := table
  obtain ⟨m,hm⟩ := pos
  refine ⟨max k m+1,?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds k hk _ (Nat.le_max_left ..), evalSpec_mono ds m hm _ (Nat.le_max_right ..)]
  simp [encoded,List.getD,ok]

private theorem evalRange {x : String} {body : SExpr} (f : Nat → Val) :
    ∀ n first : Nat, (∀ i, first ≤ i → i < first+n → Value ds ((x,.int i)::env) body (f i)) →
      ∃ k, evalEach (fun i => evalSpec ds k ((x,.int i)::env) body) n first =
        some ((List.range' first n).map f)
  | 0, _, _ => ⟨0,rfl⟩
  | n+1, first, h => by
    obtain ⟨k,hk⟩ := h first (Nat.le_refl _) (by omega)
    obtain ⟨m,hm⟩ := evalRange f n (first+1) (fun i lo hi => h i (by omega) (by omega))
    refine ⟨max k m,?_⟩
    simp only [evalEach]
    rw [evalSpec_mono ds k hk _ (Nat.le_max_left _ _)]
    have ih := evalEach_mono (ev' := fun i => evalSpec ds (max k m) ((x,.int i)::env) body)
      (fun i v hv => evalSpec_mono ds m hv _ (Nat.le_max_right _ _)) n _ hm
    rw [show ((first+1 : Nat) : Int) = (first : Int)+1 by omega] at ih
    rw [ih]
    rfl

theorem buildTable {x : String} {body : SExpr} (n : Nat) (f : Nat → Val)
    (h : ∀ i, i < n → Value ds ((x,.int i)::env) body (f i)) :
    Value ds env (.each body x (lit 0) (lit n)) (tab n f) := by
  obtain ⟨m,hm⟩ := evalRange (ds:=ds) (env:=env) (x:=x) (body:=body) f n 0 (fun i _ hi => h i (by omega))
  refine ⟨m+1+1,?_⟩
  have kh := evalEach_mono (ev' := fun i => evalSpec ds (m+1) ((x,.int i)::env) body)
    (fun i v hv => evalSpec_mono ds m hv _ (Nat.le_succ _)) n _ hm
  have lo : evalSpec ds (m+1) env (lit 0) = some (.int 0) := by simp [Terms.lit,evalSpec]
  have hi : evalSpec ds (m+1) env (lit n) = some (.int n) := by simp [Terms.lit,evalSpec]
  rw [evalSpec,lo,hi]
  simp only [Int.sub_zero,Int.toNat_natCast]
  rw [Int.natCast_zero] at kh
  rw [kh]
  simp [tab,List.range_eq_range']

theorem tupleValue {es : List SExpr} {vs : List Val} (hs : Values ds env (args es) vs) :
    Value ds env (tuple es) (.list vs) := by
  obtain ⟨k,hk⟩ := hs
  exact ⟨k+1,by simp [tuple,evalSpec,hk]⟩

theorem mul (l : AccordTree.Num ds env a i) (r : AccordTree.Num ds env b j) :
    AccordTree.Num ds env (.bin "*" a b) (i*j) := Value.bin l r (by simp [binop])

theorem rem (l : AccordTree.Num ds env a i) (r : AccordTree.Num ds env b j) (ok : 0 < j) :
    AccordTree.Num ds env (.bin "%" a b) (i%j) := Value.bin l r (by simp [binop,ok,Int.natCast_emod])

/-- Column j contains word j from all sixteen messages. -/
def grid (count : Nat) (words : Nat → List Nat) : Val :=
  tab (16*count) (fun k => .word ((words (k%16)).getD (k/16) 0))

def cvs (hs : Nat → CV) := grid 8 (fun i => (hs i).words)
def blocks (ms : Nat → Block) := grid 16 (fun i => (ms i).words)
def controls (ts : Nat → Nat) (n fl : Nat) := grid 4 fun i =>
  [(word (ts i)).val, (word (ts i / 2^32)).val, (word n).val, (word fl).val]

theorem gridAt {count p : Nat} {words : Nat → List Nat}
    (xs : Value ds env a (grid count words)) (pos : AccordTree.Num ds env b p)
    (hi : i < 16) (hj : j < count) (atWord : p = 16*j + i) :
    Value ds env (.index a b) (.word ((words i).getD j 0)) := by
  have h := useTable xs pos (by omega)
  rw [show p%16 = i by omega, show p/16 = j by omega] at h
  exact h

theorem reverseValue (shape : findDef ds "f11" = some reversing) (i : Nat) :
    Gives ds "f11" [.int i] (.int (rev i)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape (by rfl) actual _).mpr
  have num : AccordTree.Num ds (reversing.params.zip [.int i]) (arg 0) i := .name rfl
  exact add (add (add (mul (rem num (literal 2) (by decide)) (literal 8))
    (mul (rem (divide num (literal 2) (by decide)) (literal 2) (by decide)) (literal 4)))
    (mul (rem (divide num (literal 4) (by decide)) (literal 2) (by decide)) (literal 2)))
    (divide num (literal 8) (by decide))

theorem revBound (i : Nat) (h : i < 16) : rev i < 16 := by unfold rev; omega

theorem wordsTab {ws : List Nat} {n : Nat} (len : ws.length = n) :
    encoded ws = tab n (fun j => .word (ws.getD j 0)) := by
  unfold encoded tab
  congr 1
  apply List.ext_getElem
  · simp [len]
  intro i hi _
  have bound : i < ws.length := by simpa using hi
  simp [List.getD,bound]

variable {hs : Nat → CV} {ms : Nat → Block} {ts : Nat → Nat} {n fl : Nat}

theorem onLaneValue {count : Nat} {words : Nat → List Nat} (xs : Value ds env a (grid count words))
    (pos : AccordTree.Num ds env (arg 3) i) (hi : i < 16) (j : Nat) (hj : j < count) :
    Value ds env (onLane a j) (.word ((words i).getD j 0)) := by
  unfold onLane
  split
  · next hz => exact gridAt xs pos hi hj (by simp at hz; simp [hz])
  · exact gridAt xs (add pos (literal (16*j))) hi hj (by omega)

theorem laneStart (xs : Value ds env (arg 0) (cvs hs))
    (ctl : Value ds env (arg 2) (controls ts n fl))
    (pos : AccordTree.Num ds env (arg 3) i) (hi : i < 16) :
    Value ds env laneInit (start (hs i) (ts i) n fl).value := by
  have x := onLaneValue xs pos hi
  have m := onLaneValue ctl pos hi
  apply tupleValue
  exact .cons (x 0 (by decide)) (.cons (x 1 (by decide)) (.cons (x 2 (by decide))
    (.cons (x 3 (by decide)) (.cons (x 4 (by decide)) (.cons (x 5 (by decide))
    (.cons (x 6 (by decide)) (.cons (x 7 (by decide)) (.cons ⟨3,rfl⟩ (.cons ⟨3,rfl⟩
    (.cons ⟨3,rfl⟩ (.cons ⟨3,rfl⟩ (.cons (m 0 (by decide)) (.cons (m 1 (by decide))
    (.cons (m 2 (by decide)) (.cons (m 3 (by decide)) .nil)))))))))))))))

theorem laneMessage (xs : Value ds env (arg 1) (blocks ms))
    (pos : AccordTree.Num ds env (arg 3) i) (hi : i < 16) :
    Value ds env laneBlock (ms i).value := by
  rw [Block.value, wordsTab (n:=16) (by rfl)]
  apply buildTable
  intro j hj
  have col : AccordTree.Num ds (("v1",.int j)::env) (localV 1) j := .name rfl
  have row : AccordTree.Num ds (("v1",.int j)::env) (arg 3) i := by
    obtain ⟨k,hk⟩ := pos
    cases k <;> simp [arg,evalSpec] at hk
    exact .name hk
  have src : Value ds (("v1",.int j)::env) (arg 1) (blocks ms) := by
    obtain ⟨k,hk⟩ := xs
    cases k <;> simp [arg,evalSpec] at hk
    exact .name hk
  exact gridAt src (add (mul (literal 16) col) row) hi hj rfl

def laneArgs (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl i : Nat) : List Val :=
  [cvs hs, blocks ms, controls ts n fl, .int i]

theorem oneValue (shape : Layout ds) (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat)
    (n fl i : Nat) (hi : i < 16) : Gives ds "f15" (laneArgs hs ms ts n fl i)
      (compress (hs i) (ms i) (ts i) n fl).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.one (by rfl) actual _).mpr
  refine bindVal (laneStart (hs:=hs) (ts:=ts) (n:=n) (fl:=fl) (.name rfl) (.name rfl) (.name rfl) hi) ?_
  refine bindVal (laneMessage (ms:=ms) (.name rfl) (.name rfl) hi) ?_
  exact stagesValue shape.core.1 true (oneLane.params.zip (laneArgs hs ms ts n fl i))
    (hs i) (ms i) (ts i) n fl

theorem flattenValue {n : Nat} (words : Nat → List Nat)
    (width : ∀ i, i < 16 → (words i).length = n) :
    Value ds (("v1",tab 16 (fun i => encoded (words i)))::env) (flatten n) (grid n words) := by
  apply buildTable
  intro k hk
  have pos : AccordTree.Num ds (("v2",.int k)::("v1",tab 16 (fun i => encoded (words i)))::env)
      (localV 2) k := .name rfl
  have lane := rem pos (literal 16) (by decide)
  have column := divide pos (literal 16) (by decide)
  exact selectWord (xs := words (k%16))
    (useTable (n:=16) (f:=fun i => encoded (words i)) (.name rfl) lane (by omega))
    column (by rw [width _ (by omega)]; omega)

def results (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl i : Nat) :=
  compress (hs i) (ms i) (ts i) n fl

theorem groupValue (shape : Layout ds) (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl : Nat) :
    Gives ds "f14" [cvs hs,blocks ms,controls ts n fl] (blocks (results hs ms ts n fl)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.all (by rfl) actual _).mpr
  refine bindVal (buildTable 16 (fun i => (results hs ms ts n fl i).value) ?_) ?_
  · exact fun i hi => oneValue shape hs ms ts n fl i hi ⟨1,rfl⟩
  · exact flattenValue (n:=16) (fun i => (results hs ms ts n fl i).words) (fun _ _ => rfl)

/-! ## Slices and full blocks -/

def segment (data : List Nat) (p n : Nat) := Val.bytes ((data.drop p).take n)

theorem sliceValue {data : List Nat} {lo hi : SExpr} {m : Nat}
    (src : Value ds env a (.bytes data)) (l : AccordTree.Num ds env lo i) (r : AccordTree.Num ds env hi j)
    (width : j = i + m) (fits : j ≤ data.length) :
    Value ds env (.slice a lo hi) (segment data i m) := by
  have h := Value.slice src l r (by omega) (by omega) (by omega)
  rw [Int.toNat_natCast, show ((j : Int)-i).toNat = m by omega] at h
  exact h

theorem partValue {data : List Nat} {p n : Nat} (src : Value ds env a (segment data p n))
    (off count : Nat) (fits : p+n ≤ data.length) (inside : off+count ≤ n) :
    Value ds env (.slice a (lit off) (lit (off+count))) (segment data (p+off) count) := by
  have h := sliceValue (data:=(data.drop p).take n) src (literal off) (literal (off+count))
    rfl (by simp; omega)
  unfold segment at *
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)] at h
  exact h

def wordRun (data : List Nat) (p count : Nat) : Val :=
  tab count fun i => .word (little (byteAt data p (4*count)) i).val

theorem wordRunValue {data : List Nat} {p count : Nat} (bytes : Bytes data)
    (fits : p + 4*count ≤ data.length) (item : Value ds env a (segment data p (4*count))) :
    Value ds env (invoke "words" [a]) (wordRun data p count) := by
  refine ownValue (by decide) (by decide) item ?_
  have h := toWordsN _ (byteBound bytes p (4*count)) 0 count
  simp only [Nat.mul_zero] at h
  simp only [segment, Val.bytes, prefixBytes fits, wordRun, tab, List.range_eq_range',
    List.map_map, Function.comp_def]
  simp [builtin,h]

theorem blockIndex {data : List Nat} {p count off : Nat}
    (xs : Value ds env a (wordRun data p count)) (pos : AccordTree.Num ds env b (off+j))
    (bound : off+16 ≤ count) (wordPos : j < 16) :
    Value ds env (.index a b) (.word ((block data (p+4*off) 64).words.getD j 0)) := by
  have got := useTable xs pos (by omega)
  have bytes (k : Nat) (hk : k < 4) :
      byteAt data p (4*count) (4*(off+j)+k) = byteAt data (p+4*off) 64 (4*j+k) := by
    rw [byteAt, ite_eq_left (by omega), byteAt, ite_eq_left (by omega),
        show p+(4*(off+j)+k) = p+4*off+(4*j+k) by omega]
  have shape : (block data (p+4*off) 64).words =
      (List.range 16).map fun k => (little (byteAt data (p+4*off) 64) k).val := rfl
  rw [shape]
  simp only [List.getD, List.getElem?_map, List.getElem?_range, wordPos, Option.map_some,
    Option.getD_some]
  have e : little (byteAt data p (4*count)) (off+j) = little (byteAt data (p+4*off) 64) j := by
    unfold little
    rw [show byteAt data p (4*count) (4*(off+j)) = byteAt data (p+4*off) 64 (4*j) from bytes 0 (by decide),
      bytes 1 (by decide), bytes 2 (by decide), bytes 3 (by decide)]
  rw [e] at got
  exact got

/-- Each group operation computes sixteen words, but the next block
and the next tree level take only the first eight. -/
theorem firstEightWords (b : Block) (j : Nat) (hj : j < 8) :
    b.words.getD j 0 = b.first.words.getD j 0 := by
  change ((b.first.words ++ b.c.words) ++ b.d.words).getD j 0 = _
  have h : b.first.words.length = 8 := rfl
  simp only [List.getD, List.getElem?_append_left (show j < b.first.words.length by omega),
    List.getElem?_append_left (show j < (b.first.words ++ b.c.words).length by simp [h]; omega)]

theorem takeCV {rows : Nat → Block} {x : String}
    (src : ∀ j : Nat, Value ds ((x,.int j)::env) a (blocks rows)) :
    Value ds env (.each (.index a (.name x)) x (lit 0) (lit 128))
      (cvs (fun i => (rows i).first)) := by
  apply buildTable
  intro j hj
  have h := useTable (src j) (b:=.name x) (i:=j) (.name (by simp [List.lookup])) (by omega)
  rw [firstEightWords _ _ (by omega)] at h
  exact h

def countWord (ts : Nat → Nat) (i : Nat) :=
  Val.word (word (if i < 16 then ts (i%16) else ts (i%16) / 2^32)).val

def counters (ts : Nat → Nat) := tab 32 (countWord ts)

theorem controlWords (ts : Nat → Nat) (n fl : Nat) :
    controls ts n fl = tab 64 (fun j => if j < 32 then countWord ts j
      else if j < 48 then .word (word n).val else .word (word fl).val) := by
  apply tabEq
  intro j hj
  change j < 64 at hj
  unfold countWord
  by_cases a : j < 16
  · rw [show j/16 = 0 by omega, ite_eq_left (show j < 32 by omega), ite_eq_left a]; rfl
  by_cases b : j < 32
  · rw [show j/16 = 1 by omega, ite_eq_left b, ite_eq_right a]; rfl
  by_cases c : j < 48
  · rw [show j/16 = 2 by omega, ite_eq_right b, ite_eq_left c]; rfl
  · rw [show j/16 = 3 by omega, ite_eq_right b, ite_eq_right c]; rfl

theorem toWord (h : AccordTree.Num ds env a n) : Value ds env (invoke "word" [a]) (.word (word n).val) :=
  ownValue (by decide) (by decide) h (by simp [builtin,word,W32])

theorem ge (l : AccordTree.Num ds env a i) (r : AccordTree.Num ds env b j) :
    Value ds env (.bin ">=" a b) (.bool (decide (i ≥ j))) := Value.bin l r (by simp [binop])
end

section
/-! Read the two children in the required positions. Each ordinary
parent uses flag 4. Only the final call may also set the root flag. -/

variable {ds : List Def} {env : List (String × Val)} {hs : Nat → CV} {a pos : SExpr} {x : String}

theorem getCV (i : Nat) (hi : i < 16)
    (xs : ∀ k : Nat, Value ds ((x,.int k)::env) a (cvs hs))
    (atWord : ∀ k : Nat, AccordTree.Num ds ((x,.int k)::env) pos (16*k+i)) :
    Value ds env (.each (.index a pos) x (lit 0) (lit 8)) (hs i).value := by
  rw [CV.value, wordsTab (n:=8) (by rfl)]
  apply buildTable
  exact fun k hk => gridAt (xs k) (atWord k) hi hk rfl

def leftSlot (w i : Nat) := if w ≥ 8 then i%8 else if w ≥ 4 then i%4 else i/4*4+i%2
def rightSlot (w l : Nat) := if w ≥ 8 then l+8 else if w ≥ 4 then l+4 else l+2

theorem pairValue (shape : Layout ds) (data : List Nat) (hs : Nat → CV) (w i : Nat) (ok : i < 16) :
    Gives ds "f19" [cvs hs,.int w,.int i] (pair (operations data) hs w i).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.parent (by rfl) actual _).mpr
  let ctx := pairDef.params.zip [cvs hs,.int w,.int i]
  have width : AccordTree.Num ds ctx (arg 1) w := .name rfl
  have index : AccordTree.Num ds ctx (arg 2) i := .name rfl
  let l := leftSlot w i
  let r := rightSlot w l
  have valid : l < 16 ∧ r < 16 := by
    unfold r rightSlot l leftSlot
    split <;> (try split) <;> omega
  refine bindVal (v := .int l) ?_ ?_
  · apply choose (ge width (literal 8))
    · intro h; unfold l leftSlot; rw [ite_eq_left h]; exact rem index (literal 8) (by decide)
    intro h
    apply choose (ge width (literal 4))
    · intro f; unfold l leftSlot; rw [ite_eq_right h,ite_eq_left f]; exact rem index (literal 4) (by decide)
    intro f
    unfold l leftSlot; rw [ite_eq_right h,ite_eq_right f]
    exact add (mul (divide index (literal 4) (by decide)) (literal 4)) (rem index (literal 2) (by decide))
  have wide : AccordTree.Num ds (("v0",.int l)::ctx) (arg 1) w := .name rfl
  have prev : AccordTree.Num ds (("v0",.int l)::ctx) (localV 0) l := .name rfl
  refine bindVal (v := .int r) ?_ ?_
  · apply choose (ge wide (literal 8))
    · intro h; unfold r rightSlot; rw [ite_eq_left h]; exact add prev (literal 8)
    intro h
    apply choose (ge wide (literal 4))
    · intro f; unfold r rightSlot; rw [ite_eq_right h,ite_eq_left f]; exact add prev (literal 4)
    · intro f; unfold r rightSlot; rw [ite_eq_right h,ite_eq_right f]; exact add prev (literal 2)
  refine mergeValue shape.core (hs l) (hs r) 4 (by decide) (.cons ?_ (.cons ?_ (.cons (literal 4) .nil)))
  · apply getCV l valid.1 (fun _ => .name rfl)
    exact fun k => add (mul (literal 16) (.name rfl)) (.name rfl)
  · apply getCV r valid.2 (fun _ => .name rfl)
    exact fun k => add (mul (literal 16) (.name rfl)) (.name rfl)

theorem pairsValue (shape : Layout ds) (data : List Nat) (hs : Nat → CV) (w : Nat) :
    Gives ds "f18" [cvs hs,.int w] (cvs (pair (operations data) hs w)) := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.parents (by rfl) actual _).mpr
  let joined := pair (operations data) hs w
  refine bindVal (buildTable 16 (fun i => (joined i).value) ?_) ?_
  · exact fun i hi => pairValue shape data hs w i hi ⟨1,rfl⟩
  · exact flattenValue (n:=8) (fun i => (joined i).words) (fun _ _ => rfl)

private theorem rightValue (ds : List Def) (hs : Nat → CV) (root : Bool) (gap : Nat)
    (allowed : gap ∈ [1,2,4]) :
    Value ds (("v1",(hs 0).value)::finishDef.params.zip [cvs hs,.int (rootFlag root),.int gap])
      rightChild (hs gap).value := by
  let e := ("v1",(hs 0).value)::finishDef.params.zip [cvs hs,.int (rootFlag root),.int gap]
  have num : AccordTree.Num ds e (arg 2) gap := .name rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  apply choose (ge num (literal 4))
  · intro big; have h : gap = 4 := by omega
    subst gap
    apply getCV 4 (by decide) (fun _ => .name rfl)
    intro k; rw [Nat.mul_comm 16 k]; exact add (mul (.name rfl) (literal 16)) (literal 4)
  intro small
  apply choose (ge num (literal 2))
  · intro lo; have h : gap = 2 := by omega
    subst gap
    apply getCV 2 (by decide) (fun _ => .name rfl)
    intro k; rw [Nat.mul_comm 16 k]; exact add (mul (.name rfl) (literal 16)) (literal 2)
  · intro lo; have h : gap = 1 := by omega
    subst gap
    apply getCV 1 (by decide) (fun _ => .name rfl)
    intro k; rw [Nat.mul_comm 16 k]; exact add (mul (.name rfl) (literal 16)) (literal 1)

theorem finishValue (shape : Layout ds) (data : List Nat) (hs : Nat → CV)
    (root : Bool) (gap : Nat) (allowed : gap ∈ [1,2,4]) :
    Gives ds "f17" [cvs hs,.int (rootFlag root),.int gap]
      (AccordTree.finish (operations data) hs gap root).value := by
  intro env xs actual
  apply (Value.call (by decide) (by decide) shape.top (by rfl) actual _).mpr
  refine bindVal (v := (hs 0).value) ?_ ?_
  · apply getCV 0 (by decide) (fun _ => .name rfl)
    intro k; rw [Nat.add_zero, Nat.mul_comm 16 k]; exact mul (.name rfl) (literal 16)
  refine bindVal (rightValue ds hs root gap allowed) ?_
  exact mergeValue shape.core (hs 0) (hs gap) (rootFlag root+4) (by cases root <;> decide)
    (.cons (.name rfl) (.cons (.name rfl) (.cons (add (i:=rootFlag root) (.name rfl) (literal 4)) .nil)))
end

end AccordBlake
