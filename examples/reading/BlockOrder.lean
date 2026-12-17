import AccordCompression

/-! Including one closed contract in another can change the numbers of the
functions in the canonical text. A swap acts on the name of a definition
and on call targets, never on the variables bound in an expression. -/
namespace AccordNames
open Ode

abbrev Swaps := List (String × String)

def flip (f : String) (p : String × String) :=
  if f = p.1 then p.2 else if f = p.2 then p.1 else f

def label (moves : Swaps) (f : String) := moves.foldl flip f

private theorem undo (f : String) (p : String × String) : flip (flip f p) p = f := by
  by_cases left : f = p.1
  · rw [left]; by_cases h : p.2 = p.1 <;> simp [flip,h]
  by_cases right : f = p.2
  · subst f; simp [flip,left]
  simp [flip,left,right]

private theorem distinct (moves : Swaps) (f g : String) :
    label moves f = label moves g ↔ f = g := by
  induction moves generalizing f g with
  | nil => exact Iff.rfl
  | cons a t ih =>
    change label t (flip f a) = label t (flip g a) ↔ _
    rw [ih]
    exact ⟨fun e => (undo f a).symm.trans ((congrArg (flip · a) e).trans (undo g a)),
      fun e => e ▸ rfl⟩

def Keeps (moves : Swaps) : Prop := ∀ f ∈ "len" :: own, label moves f = f

variable (moves : Swaps)

def expression : SExpr → SExpr
  | .num n => .num n
  | .name x => .name x
  | .bin op a b => .bin op (expression a) (expression b)
  | .ifx c a b => .ifx (expression c) (expression a) (expression b)
  | .index a i => .index (expression a) (expression i)
  | .call f a => .call (label moves f) (expression a)
  | .list a => .list (expression a)
  | .nil => .nil
  | .cons a b => .cons (expression a) (expression b)
  | .letx x a b => .letx x (expression a) (expression b)
  | .each e x a b => .each (expression e) x (expression a) (expression b)
  | .slice a i j => .slice (expression a) (expression i) (expression j)
  | .withx a b => .withx (expression a) (expression b)
  | .record xs a => .record xs (expression a)
  | .field a x => .field (expression a) x
  | .theNumber g x a b c => .theNumber g x (expression a) (expression b) (expression c)
  | .thePower g x c => .thePower g x (expression c)

def changeDef (d : Def) : Def := ⟨label moves d.name, d.params, expression moves d.body⟩
def renamed (ds : List Def) := ds.map (changeDef moves)

theorem lookup (ds : List Def) (f : String) :
    findDef (renamed moves ds) (label moves f) = (findDef ds f).map (changeDef moves) := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have test : ((changeDef moves a).name == label moves f) = (a.name == f) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq]
      exact distinct moves a.name f
    simp only [findDef, renamed, List.map_cons, List.find?_cons, test]
    cases (a.name == f) <;> first | exact ih | rfl

private theorem items (ev ev' : SExpr → Option Val)
    (h : ∀ e, ev' (expression moves e) = ev e) (l : SExpr) :
    evalList ev' (expression moves l) = evalList ev l := by
  induction l <;> simp [expression, evalList, *]

private theorem ownEq (ok : Keeps moves) (f : String) :
    own.contains (label moves f) = own.contains f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  constructor
  · intro member
    have e := ok _ (List.mem_cons_of_mem _ member)
    rw [(distinct moves _ _).mp e] at member
    exact member
  · intro member
    rw [ok _ (List.mem_cons_of_mem _ member)]
    exact member

/-- The two orders give exactly the same result at each depth, including
when evaluation has no result. This also covers recursive calls. -/
theorem same (ok : Keeps moves) (ds : List Def) (fuel : Nat) (env : List (String × Val)) (e : SExpr) :
    evalSpec (renamed moves ds) fuel env (expression moves e) = evalSpec ds fuel env e := by
  induction fuel generalizing env e with
  | zero => rfl
  | succ n ih =>
    have listEq := items moves _ _ (ih env)
    cases e <;> simp only [expression, evalSpec, ih, listEq]
    case call f xs =>
      cases evalList (evalSpec ds n env) xs with
      | none => rfl
      | some vs =>
        by_cases prim : f ∈ "len" :: own
        · rw [ok _ prim]
          rcases List.mem_cons.mp prim with rfl|h
          · simp
          · simp [h]
        have hlen : label moves f ≠ "len" := fun h =>
          prim (List.mem_cons.mpr (.inl ((distinct moves f "len").mp
            (h.trans (ok _ (by simp)).symm))))
        have hf : f ≠ "len" := fun h => prim (List.mem_cons.mpr (.inl h))
        have no : f ∉ own := fun h => prim (List.mem_cons_of_mem _ h)
        simp only [ownEq moves ok, beq_iff_eq, hlen, hf, List.contains_iff_mem, no, ite_false, lookup]
        cases findDef ds f <;> simp [changeDef, ih]

theorem value (ok : Keeps moves) (ds : List Def) (env : List (String × Val)) (e : SExpr) (v : Val) :
    Value (renamed moves ds) env (expression moves e) v ↔ Value ds env e v := by
  unfold Value; simp only [same moves ok]

end AccordNames

/-! ## The standalone compression order

The same four equations get the numbers 0–3 on their own and 5–8 in the
hash order. Change the names in the mathematical question, never in the
job given to the verifier. The result below is all sixteen words, including
the eight a chaining value would discard. -/

namespace BlockOrder
open Ode AccordNames AccordBlake AccordBlake.Syntax

def moves : Swaps := [("f0","f5"),("f1","f6"),("f2","f7"),("f3","f8")]
theorem preserves : Keeps moves := by unfold Keeps; decide

abbrev Shape (ds : List Def) := Compression (renamed moves ds)

def request := invoke "f0" [invoke "words" [arg 1],invoke "words" [arg 2],
  invoke "counter" [arg 3],invoke "counter" [arg 4]]

def promise : EnsureW := ⟨"a0",invoke "bytes_of" [request],none⟩
def order (arm : Bool) : Contract :=
  { arm64 := arm, args := [("a0",.out 64),("a1",.bytesConst 32),("a2",.bytesConst 64),
      ("a3",.number),("a4",.number)],
    returns := none, stack := 0, hidden := ["a1","a2","a3","a4"],
    disjoint := [("a0","a1",1),("a0","a2",1)], needs := if arm then [] else ["avx"], ensuresW := [promise] }

def byte (st : State) (reg i : Nat) := (st.mem (st.reg reg + i)).val

def quad (data : Nat → Nat) (i : Nat) : Quad :=
  ⟨little data i,little data (i+1),little data (i+2),little data (i+3)⟩

def key (arm : Bool) (st : State) : CV :=
  let data := byte st (if arm then 1 else 6)
  ⟨quad data 0,quad data 4⟩

def message (st : State) : Block :=
  let data := byte st 2
  ⟨quad data 0,quad data 4,quad data 8,quad data 12⟩

def counter (arm : Bool) (st : State) := st.reg (if arm then 3 else 1)
-- In the machine model register number 31 denotes AArch64 x4.
def control (arm : Bool) (st : State) := st.reg (if arm then 31 else 8)

def expected (arm : Bool) (st : State) :=
  let c := control arm st
  compress (key arm st) (message st) (counter arm st) (c % 2^32) (c / 2^32)

def Written (arm : Bool) (initial final : State) : Prop :=
  ∃ bs : List Nat, bs.length = 64 ∧
    bs.map (fun (b : Nat) => Val.int b) = wordBytes (expected arm initial).words ∧
    ∀ i (ok : i < bs.length), (final.mem (initial.reg (if arm then 0 else 7) + i)).val = bs[i]

private theorem numbers (st : State) (reg n : Nat) :
    builtin "words" [.bytes ((List.range (4*n)).map (byte st reg))] =
      some (.list ((List.range' 0 n).map fun i => Val.word (little (byte st reg) i).val)) := by
  have words := toWordsN (byte st reg) (fun i => (st.mem _).isLt) 0 n
  simp only [Val.bytes, List.range_eq_range', List.map_map, Function.comp_def, builtin]
  simp [words]

variable {arm : Bool} {ds : List Def} {initial final : State} {pr : Program}

private theorem calculated (h : Shape ds) (pre : (order arm).pre pr initial) :
    Value ds ((order arm).envW initial) request (expected arm initial).value := by
  apply (AccordNames.value moves preserves _ _ _ _).mp
  let t := counter arm initial
  let c := control arm initial
  have ht : t < 2^64 := pre.2.1 _
  have hc : c < 2^64 := pre.2.1 _
  let env := (order arm).envW initial
  let defs := renamed moves ds
  have src (a r n : Nat) (given : Value defs env (arg a) (.bytes ((List.range (4*n)).map (byte initial r)))) :=
    ownValue (f:="words") (by decide) (by decide) given (numbers initial r n)
  have k := src 1 (if arm then 1 else 6) 8 (by apply Value.name; cases arm <;> rfl)
  have m := src 2 2 16 (by apply Value.name; cases arm <;> rfl)
  have time : Value defs env (arg 3) (.int t) := by apply Value.name; cases arm <;> rfl
  have mask : Value defs env (arg 4) (.int c) := by apply Value.name; cases arm <;> rfl
  have ctl := asCounter hc mask
  rw [show Val.counter c = .counter (c % 2^32 + 2^32 * (c / 2^32)) by rw [Nat.mod_add_div]] at ctl
  change Value defs env (invoke "f5" [invoke "words" [arg 1],invoke "words" [arg 2],
    invoke "counter" [arg 3],invoke "counter" [arg 4]]) _
  exact compressValue h (key arm initial) (message initial) t (c % 2^32) (c / 2^32) ht (by omega) (by omega)
    (.cons k (.cons m (.cons (asCounter ht time) (.cons ctl .nil))))

theorem observed (h : Shape ds) (pre : (order arm).pre pr initial)
    (post : (order arm).post ds initial final) : Written arm initial final := by
  have preV : (order arm).preVals ds initial := by
    simp [Contract.preVals,show (order arm).valArrays = [] by cases arm <;> rfl]
  have promised := (post.2.2.2.2.2.2.1 preV).2 promise (by simp [order])
  obtain ⟨r,n,bs,out,vs,lenB,wrote⟩ := (EnsureW.holds_whole (e := promise) rfl).mp promised
  rw [show (order arm).outs = [("a0", if arm then 0 else 7, 64)] by cases arm <;> rfl] at out
  cases List.mem_singleton.mp out
  obtain ⟨fuel,ws,formula,_,repr⟩ := bytes_of_inv vs
  have equal := (calculated h pre).unique ⟨fuel,formula⟩
  have words := congrArg (List.map AccordTree.number) (Val.list.inj equal)
  simp [List.map_map, Function.comp_def, AccordTree.number] at words
  subst ws
  exact ⟨bs,lenB,repr,wrote⟩
end BlockOrder

#print axioms AccordNames.same
#print axioms BlockOrder.observed
