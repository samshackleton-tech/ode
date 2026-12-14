import StateFacts

/-! A table needs only one occurrence of its argument. Start with the
inputs in a band above the possible answers. Move the highest remaining
input to its answer, leaving every lower word alone. Repeat. -/
namespace StateChain
open Ode

/-- Count additions and remainders by literals on the right. -/
inductive Chain (bound : Nat) : Nat → SExpr → Prop where
  | input : Chain bound 0 (.name "s")
  | add {m k : Nat} {e : SExpr} : Chain bound m e → k ≤ bound →
      Chain bound (m+1) (.bin "+" e (.num k))
  | rem {m k : Nat} {e : SExpr} : Chain bound m e → 0 < k → k ≤ bound →
      Chain bound (m+1) (.bin "%" e (.num k))

/-- Count name leaves in an arithmetic expression. -/
def uses : SExpr → Nat
  | .name _ => 1
  | .bin _ a b => uses a + uses b
  | _ => 0

theorem form {k m e} (h : Chain k m e) : StateTerm.unary e ∧ uses e = 1 := by
  induction h <;> simp_all [uses,StateTerm.unary]

variable {d : List Def} {env : List (String × Val)} {e : SExpr} {x n : Nat}

private theorem add (h : Value d env e (.int x)) (k : Nat) :
    Value d env (.bin "+" e (.num k)) (.int (x + k : Nat)) := by
  apply Value.bin h (Value.num (Int.natCast_nonneg k)); simp [binop]

private theorem rem (h : Value d env e (.int x)) {k : Nat} (pos : 0 < k) :
    Value d env (.bin "%" e (.num k)) (.int (x % k : Nat)) := by
  apply Value.bin h (Value.num (Int.natCast_nonneg k)); simp [binop,Int.natCast_emod,pos]

/-- To send t to r, first add b = t − r. Only t wraps to zero.
Adding r gives r there and x + t elsewhere. Reduce by t. -/
def move (t r : Nat) (arg : SExpr) :=
  let b := t - r
  let shifted := SExpr.bin "%" (.bin "+" arg (.num b)) (.num (t+b : Nat))
  SExpr.bin "%" (.bin "+" shifted (.num r)) (.num t)

theorem top {t r : Nat} (low : r < t) (le : x ≤ t) (h : Value d env e (.int x)) :
    Value d env (move t r e) (.int (if x = t then r else x : Nat)) := by
  let b := t-r
  have val := rem (add (rem (add h b) (show 0 < t+b by omega)) r) (show 0 < t by omega)
  have eq : ((x+b) % (t+b) + r) % t = if x = t then r else x := by
    split
    next same => rw [same,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt low]
    · rw [Nat.mod_eq_of_lt (show x+b < t+b by omega),show x+b+r=x+t by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at val
  exact val

/-- Install count consecutive rows, starting at index i, highest first. -/
private def rows (base : Nat) (a : Nat → Nat) : Nat → Nat → SExpr
  | 0, _ => .bin "+" (.name "s") (.num base)
  | count+1, i => move (base+i) (a i) (rows base a count (i+1))

private theorem enter (base : Nat) (a : Nat → Nat) (low : ∀ i, a i < base)
    (count i s : Nat) (lt : s < i + count) :
    Value d [("s", .int s)] (rows base a count i) (.int (if s < i then base+s else a s : Nat)) := by
  induction count generalizing i with
  | zero =>
    have start : Value d [("s", .int s)] (.name "s") (.int s) := Value.name rfl
    rw [ite_eq_left (show s < i by omega),Nat.add_comm]
    exact add start base
  | succ count ih =>
    have prior := ih (i+1) (by omega)
    have less : a s < base := low s
    have fits : (if s < i+1 then base+s else a s) ≤ base+i := by split <;> omega
    have step := top (t := base+i) (show a i < base+i from Nat.lt_add_right _ (low i)) fits prior
    by_cases same : s = i
    · subst s; simpa [rows] using step
    · have other : (if s < i+1 then base+s else a s) ≠ base+i := by split <;> omega
      rw [ite_eq_right other] at step
      simp only [show s < i+1 ↔ s < i by omega] at step
      exact step

private theorem shape (a : Nat → Nat) (low : ∀ i, a i ≤ n) (pos : 0 < n)
    (count i : Nat) (bound : i + count ≤ n) : Chain (4*n) (4*count+1) (rows (n+1) a count i) := by
  induction count generalizing i with
  | zero => exact Chain.add .input (by omega)
  | succ count ih =>
    rw [rows,show 4*(count+1)+1 = 4*count+1+1+1+1+1 by omega]
    have small := low i
    refine .rem (.add (.rem (.add (ih (i+1) ?_) ?_) ?_ ?_) ?_) ?_ ?_ <;> omega

/-- Values through n fit. Zero can therefore stand for a missing
entry and each storage result can be increased by one. -/
def table (f : Fin n → Nat) : SExpr :=
  rows (n+1) (fun i => if h : i < n then f ⟨i,h⟩ else 0) n 0

theorem total (pos : 0 < n) (f : Fin n → Nat) (small : ∀ i, f i ≤ n) :
    Chain (4*n) (4*n+1) (table f) ∧
      ∀ (d : List Def) (s : Fin n), Value d [("s", .int s.val)] (table f) (.int (f s)) := by
  let a := fun i => if h : i < n then f ⟨i,h⟩ else 0
  have le (i) : a i ≤ n := by unfold a; split; exact small _; omega
  refine ⟨shape a le pos n 0 (by omega),?_⟩
  intro d s
  have val := enter (d := d) (n+1) a (fun i => Nat.lt_succ_of_le (le i)) n 0 s.val (by omega)
  simpa [a,s.isLt,table] using val

private def entry : Option (Fin n) → Nat
  | none => 0
  | some i => i.val + 1

/-- A final subtraction suffices for an arbitrary partial table. -/
theorem gaps (pos : 0 < n) (f : Fin n → Option (Fin n)) :
    ∃ t, Chain (4*n) (4*n+1) t ∧ ∀ (d : List Def) (s : Fin n) v,
      Value d [("s", .int s.val)] (.bin "-" t (.num 1)) v ↔ ∃ u, f s = some u ∧ v = .int u.val := by
  have low (s) : entry (f s) ≤ n := by cases f s <;> simp [entry] <;> omega
  obtain ⟨shape,rows⟩ := total pos (fun s => entry (f s)) low
  refine ⟨_,shape,?_⟩
  intro d s v
  have unit : Value d [("s",.int s.val)] (.num 1) (.int 1) := Value.num (by decide)
  constructor
  · intro h
    obtain ⟨_,_,a,b,e⟩ := StateTerm.binary.mp h
    rw [Value.unique a (rows d s),Value.unique b unit] at e
    cases p : f s with
    | none => simp [binop,entry,p] at e
    | some k => simp [binop,entry,p] at e ⊢; exact e.2.symm
  · rintro ⟨t,p,rfl⟩
    apply Value.bin (rows d s) unit
    simp [binop,p,entry]; omega

open SessionOrder LawReading OneAnswer StateFacts

private theorem constant {t : SExpr} (h : uses t = 0) (a b : SExpr) :
    StateTerm.fill t a = StateTerm.fill t b := by
  induction t <;> simp_all [uses,StateTerm.fill]

/-- Two distinct initial readings need two distinct starting states.
An expression ignoring its argument cannot fix both. -/
theorem required {d : Bodies} {t : SExpr} (all : Total (ops d n))
    (ok : StateTerm.unary t) (truth : TrueAt d n t) : 0 < uses t := by
  apply Nat.pos_of_ne_zero
  intro h
  have law := interpret ok all truth
  obtain ⟨s,_,x,u⟩ := law.start 0
  obtain ⟨r,_,y,v⟩ := law.start 1
  have fixed (a : Fin n) (f : Fixed d t a) :
      Value (dictionary d) [] (StateTerm.fill t (.num a.val)) (.int a.val) :=
    (StateTerm.replace ok (Value.num (Int.natCast_nonneg a.val)) _).mpr f
  have left := fixed s u
  rw [constant h _ (.num r.val)] at left
  have same : s = r := Fin.ext (Int.ofNat_inj.mp (Val.int.inj (left.unique (fixed r v))))
  subst r
  exact absurd ((single d n).readout x y) (by decide)

/-- One occurrence suffices for any lawful reading. The expression
has a storage result on every input, so no subtraction is needed. -/
theorem sufficient {d : Bodies} {R : Fin n → B → Prop} (law : Law (ops d n) R) :
    ∃ t, Chain (4*n) (4*n+1) t ∧ TrueAt d n t ∧ Reading d t = R ∧
      ∀ s : Fin n, ∃ u : Fin n, Value (dictionary d) (stored s.val) t (.int u.val) ∧ Fixed d t u := by
  obtain ⟨z,_,_⟩ := law.start 0
  obtain ⟨g,_,stable,inside,same⟩ := LiveStates.realize (single d n) law
  obtain ⟨chain,word⟩ := total (Nat.zero_lt_of_lt z.isLt) (fun i => (g i).val)
    (fun i => Nat.le_of_lt (g i).isLt)
  let t := table (fun i => (g i).val)
  have gives (s : Fin n) : Value (dictionary d) (stored s.val) t (.int (g s).val) := word _ s
  have fixes (s : Fin n) : Fixed d t s ↔ g s = s := by
    refine ⟨fun h => Fin.ext (Int.ofNat_inj.mp (Val.int.inj ((gives s).unique h))),?_⟩
    intro eq
    have value := gives s; rw [eq] at value; exact value
  refine ⟨t,chain,certify law (form chain).1 ?_ ?_,?_,?_⟩
  · exact fun s x h => (fixes s).mpr ((inside s).mpr ⟨x,h⟩)
  · intro s v h
    obtain ⟨x,r⟩ := (inside (g s)).mp (stable s)
    exact ⟨g s,x,r,h.unique (gives s)⟩
  · rw [← same]
    funext s x; apply propext
    unfold Reading LiveStates.Reading
    rw [fixes, LiveStates.point (P := LiveStates.graph g) (LiveStates.single g) s]
    exact and_comm.trans (and_congr eq_comm Iff.rfl)
  · exact fun s => ⟨g s,gives s,(fixes _).mpr (stable s)⟩

/-- All links use the same operation. In a Chain the right operand
is always a literal. -/
def only (op : String) : SExpr → Prop
  | .bin name a _ => op = name ∧ only op a
  | _ => True

private def Gives (d : List Def) (t : SExpr) (x y : Nat) :=
  Value d [("s", .int x)] t (.int y)

/-- A sum cannot fall, a remainder cannot rise. If a chain with only
one operation fixes x, each link must fix it and every smaller number. -/
private theorem below {k m op} (h : Chain k m e) (one : only op e) (d : List Def) (x : Nat) :
    ∃ y, Gives d e x y ∧ (op = "+" → x ≤ y) ∧ (op = "%" → y ≤ x) ∧
      (y = x → ∀ s ≤ x, Gives d e s s) := by
  induction h with
  | input => exact ⟨x,Value.name rfl,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _,
                    fun _ _ _ => Value.name rfl⟩
  | @add m i a prev _ ih =>
    obtain ⟨rfl,caseA⟩ := one
    obtain ⟨y,v,up,_,fix⟩ := ih caseA
    have := up rfl
    refine ⟨y+i,add v i,fun _ => by omega,by intro; contradiction,?_⟩
    intro eq s le
    have val := add (fix (by omega) s le) i
    rw [show s+i=s by omega] at val
    exact val
  | @rem m i a prev pos _ ih =>
    obtain ⟨rfl,caseR⟩ := one
    obtain ⟨y,v,_,down,fix⟩ := ih caseR
    have small := Nat.le_trans (Nat.mod_le y i) (down rfl)
    refine ⟨y%i,rem v pos,by intro; contradiction,fun _ => small,?_⟩
    intro eq s le
    have := down rfl
    have low := Nat.mod_le y i
    have val := rem (fix (by omega) s le) pos
    have bound := Nat.mod_lt y pos
    rw [Nat.mod_eq_of_lt (show s < i by omega)] at val
    exact val

/-- If a bad state lies below a reachable one, neither single
operation suffices, no matter how many links there are. -/
theorem gap {d : Bodies} {s t : Fin n} {x : B} {k m : Nat}
    (chain : Chain k m e) (all : Total (ops d n)) (truth : TrueAt d n e)
    (reach : LiveStates.Reached (ops d n) s x) (le : t.val ≤ s.val)
    (bad : ¬ ∃ y, LiveStates.Future (ops d n) t y) (op : String) : ¬ only op e := by
  intro one
  have law := interpret (form chain).1 all truth
  have keep := (LiveStates.necessary (single d n) law reach).2
  obtain ⟨y,v,_,_,less⟩ := below chain one (dictionary d) s.val
  have eq : y = s.val := Int.ofNat_inj.mp (Val.int.inj (Value.unique v keep))
  obtain ⟨z,r⟩ := all.readout t
  exact bad ⟨z,LiveStates.sufficient (single d n) law ⟨r,less eq _ le⟩⟩

end StateChain

#print axioms StateChain.form
#print axioms StateChain.top
#print axioms StateChain.total
#print axioms StateChain.gaps
#print axioms StateChain.required
#print axioms StateChain.sufficient
#print axioms StateChain.gap
