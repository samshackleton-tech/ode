import Meets
import FnRead
/-!
# A contract that `fn_contract` reads, as `accord-verify-lean` translates it

These contracts have a small syntax. Here it is as a type, with what `accord-verify-lean` makes of each part once it has parsed it.
-/

namespace OdeVerify

open Ode (Contract Def SExpr Val Value)
open Ode.AccordRead (OExpr OType OSpecFn Defs Scope Ty lower lowerSpecFn defTypes constOf typeOf isTest)

/-! ## The syntax -/

/-- A number, or `f3()`. -/
inductive Atom where
  | num (v : Nat)
  | ref (k : Nat)

/-- An atom, and more of them, each added (`true`) or taken away. -/
structure Sum' where
  first : Atom
  more : List (Bool × Atom) := []

/-- `spec fn f3() -> nat { SUM }`, or `-> u64`. -/
structure DefS where
  k : Nat
  nat : Bool
  sum : Sum'

/-- `[vartime] u64 [in LO..HI]`. -/
structure TypeS where
  vartime : Bool
  range : Option (Nat × Nat)

/-- A parameter, or the result. -/
structure ParamS extends TypeS where
  name : String

inductive EnsuresS where
  | param (k : Nat)
  | sum (s : Sum')

structure ContractS where
  defs : List DefS
  params : List TypeS
  ret : TypeS
  ensures : EnsuresS
  stack : Nat

def fname (k : Nat) : String := "f" ++ toString k

/-! ## Sums -/

def sign (plus : Bool) : String := if plus then "+" else "-"

def Atom.expr : Atom → OExpr
  | .num v => .num v
  | .ref k => .call (fname k) []
def Sum'.expr (s : Sum') : OExpr := s.more.foldl (fun e (p, a) => .bin (sign p) e a.expr) s.first.expr

def Atom.term : Atom → SExpr
  | .num v => .num v
  | .ref k => .call (fname k) .nil
def Sum'.term (s : Sum') : SExpr := s.more.foldl (fun e (p, a) => .bin (sign p) e a.term) s.first.term

/-- There is no test in it, so it needs no name where it is a result. -/
theorem Sum'.plain (s : Sum') : Ode.FnRead.tests s.term = false := by
  have atom : ∀ a : Atom, Ode.FnRead.tests a.term = false := fun a => by cases a <;> rfl
  have go : ∀ (l : List (Bool × Atom)) (e : SExpr), Ode.FnRead.tests e = false → Ode.FnRead.tests (l.foldl (fun e (p, a) => .bin (sign p) e a.term) e) = false := by
    intro l; induction l with
    | nil => intro e h; exact h
    | cons a l ih =>
      intro e h; refine ih _ ?_
      have h' := atom a.2
      unfold Ode.FnRead.tests at h h' ⊢
      simp only [Ode.FnRead.within, List.any_cons, List.any_append, h, h', Bool.or_self]
  exact go s.more _ (atom s.first)

/-- The definitions as `accord-verify-lean` keeps them while it translates: each takes nothing. -/
structure Plainly (ds : Defs) (ks : List Nat) : Prop where
  types : ∀ k ∈ ks, ∃ t, (t = .int 64 ∨ t = .nat) ∧ ds.lookup (fname k) = some ([], t)

def Atom.uses : Atom → List Nat
  | .num _ => []
  | .ref k => [k]
def Sum'.uses (s : Sum') : List Nat := s.first.uses ++ s.more.flatMap fun a => a.2.uses

theorem fname_plain (k : Nat) : ∀ s ∈ ["old", "u8", "u16", "u32", "u64", "select", "words", "bytes_of", "le_bytes", "len", "word"], fname k ≠ s := by
  intro s hs e
  have h := congrArg String.toList e
  unfold fname at h
  rw [String.toList_append, show ("f" : String).toList = ['f'] from rfl] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (List.cons.inj h).1 (by decide)

section
variable {ds : Defs} {ks : List Nat} {sc : Scope}

/-- The expression e lowers to x (for any scalar expected type). -/
def Lowers (ds : Defs) (sc : Scope) (e : OExpr) (x : SExpr) : Prop := ∀ want : Option Ty, lower ds sc want e = .ok x

theorem atom_lower (D : Plainly ds ks) {a : Atom} (h : ∀ k ∈ a.uses, k ∈ ks) : Lowers ds sc a.expr a.term := by
  intro want
  cases a with
  | num v => unfold lower; rfl
  | ref k =>
    obtain ⟨t, ht, look⟩ := D.types k (h k (by simp [Atom.uses]))
    have ne := fname_plain k
    have na : t.isArr = false := by rcases ht with rfl | rfl <;> rfl
    have hca : ∀ x, Ode.AccordRead.adaptArr want t x = .ok x := fun x => by cases want <;> simp [Ode.AccordRead.adaptArr, na]
    have none' : Ode.AccordRead.lowerArgs ds sc [] [] = .ok [] := by unfold Ode.AccordRead.lowerArgs; rfl
    unfold lower
    simp [Atom.expr, Atom.term, ne, look, hca, none', bind, Except.bind, pure, Except.pure]; rfl

theorem bin_lower {p : Bool} {a b : OExpr} {x y : SExpr} (ha : Lowers ds sc a x) (hb : Lowers ds sc b y) : Lowers ds sc (.bin (sign p) a b) (.bin (sign p) x y) := by
  intro want
  unfold lower
  cases p <;> simp [sign, isTest, ha none, hb none, bind, Except.bind, pure, Except.pure]

theorem sum_lower (D : Plainly ds ks) {s : Sum'} (h : ∀ k ∈ s.uses, k ∈ ks) : Lowers ds sc s.expr s.term := by
  have go : ∀ (l : List (Bool × Atom)) (e : OExpr) (x : SExpr), (∀ k ∈ l.flatMap fun a => a.2.uses, k ∈ ks) → Lowers ds sc e x →
      Lowers ds sc (l.foldl (fun e (p, a) => .bin (sign p) e a.expr) e) (l.foldl (fun e (p, a) => .bin (sign p) e a.term) x) := by
    intro l
    induction l with
    | nil => intro e x _ h; exact h
    | cons a l ih =>
      intro e x hl he
      simp only [List.flatMap_cons, List.mem_append] at hl
      exact ih _ _ (fun k hk => hl k (.inr hk)) (bin_lower he (atom_lower D fun k hk => hl k (.inl hk)))
  exact go s.more _ _ (fun k hk => h k (List.mem_append_right _ hk)) (atom_lower D fun k hk => h k (List.mem_append_left _ hk))

def DefS.parsed (d : DefS) : OSpecFn := ⟨fname d.k, [], .prim (if d.nat then "nat" else "u64"), d.sum.expr⟩
def DefS.made (d : DefS) : Def := ⟨fname d.k, [], d.sum.term⟩

/-- A definition, translated. -/
theorem def_lower (D : Plainly ds ks) {d : DefS} (h : ∀ k ∈ d.sum.uses, k ∈ ks) : lowerSpecFn ds d.parsed = .ok d.made := by
  have na : (OType.prim (if d.nat then "nat" else "u64")).value.isArr = false := by cases d.nat <;> rfl
  have e := sum_lower (sc := []) D h none
  unfold lowerSpecFn DefS.parsed
  simp only [List.zip_nil_left, List.map_nil, na, Bool.false_eq_true, ite_false, e, bind, Except.bind, pure, Except.pure]; rfl

/-! ## What a sum is worth -/

/-- What an atom is, where `f3()` is `D 3`. -/
def Atom.worth (D : Nat → Nat) : Atom → Nat
  | .num v => v
  | .ref k => D k

/-- What sums of so many atoms come to, if nothing on the way is below zero. -/
def add (D : Nat → Nat) : Nat → List (Bool × Atom) → Option Nat
  | x, [] => some x
  | x, (p, a) :: l => if p then add D (x + a.worth D) l else if a.worth D ≤ x then add D (x - a.worth D) l else none
def Sum'.worth (D : Nat → Nat) (s : Sum') : Option Nat := add D (s.first.worth D) s.more

/-- Every definition is worth what D says. -/
def Worth (defs : List Def) (D : Nat → Nat) (ks : List Nat) : Prop := ∀ k ∈ ks, ∀ env, Value defs env (.call (fname k) .nil) (.int (D k))

theorem value_more {defs : List Def} {env : List (String × Val)} {f g : Nat} {e : SExpr} {v : Val} (h : f ≤ g) (hv : Ode.evalSpec defs f env e = some v) : Ode.evalSpec defs g env e = some v :=
  Ode.evalSpec_mono defs f hv g h

theorem bin_value {defs : List Def} {env : List (String × Val)} {p : Bool} {x y : SExpr} {a b : Nat} (hx : Value defs env x (.int a)) (hy : Value defs env y (.int b)) (h : p = false → b ≤ a) :
    Value defs env (.bin (sign p) x y) (.int ((if p then a + b else a - b : Nat) : Int)) := by
  obtain ⟨f, hx⟩ := hx
  obtain ⟨g, hy⟩ := hy
  refine ⟨max f g + 1, ?_⟩
  simp only [Ode.evalSpec, value_more (Nat.le_max_left f g) hx, value_more (Nat.le_max_right f g) hy]
  cases p
  · have := h rfl; simp [Ode.binop, sign, this]; omega
  · simp [Ode.binop, sign]

theorem sum_value {defs : List Def} {D : Nat → Nat} {ks : List Nat} (W : Worth defs D ks) {s : Sum'} (h : ∀ k ∈ s.uses, k ∈ ks) {v : Nat} (hv : s.worth D = some v) (env : List (String × Val)) :
    Value defs env s.term (.int v) := by
  have atom : ∀ a : Atom, (∀ k ∈ a.uses, k ∈ ks) → Value defs env a.term (.int (a.worth D)) := fun a ha => by
    cases a with
    | num v => exact ⟨1, by simp [Atom.term, Atom.worth, Ode.evalSpec]⟩
    | ref k => exact W k (ha k (by simp [Atom.uses])) env
  have go : ∀ (l : List (Bool × Atom)) (x : SExpr) (n : Nat), (∀ k ∈ l.flatMap fun a => a.2.uses, k ∈ ks) → Value defs env x (.int n) → add D n l = some v →
      Value defs env (l.foldl (fun e (p, a) => .bin (sign p) e a.term) x) (.int v) := by
    intro l
    induction l with
    | nil => intro x n _ h e; cases e; exact h
    | cons a l ih =>
      intro x n hl hx e
      obtain ⟨p, a⟩ := a
      simp only [List.flatMap_cons, List.mem_append] at hl
      unfold add at e
      have ha := atom a fun k hk => hl k (.inl hk)
      cases p with
      | true => exact ih _ _ (fun k hk => hl k (.inr hk)) (bin_value (p := true) hx ha (by simp)) e
      | false =>
        simp only [Bool.false_eq_true, ite_false] at e
        split at e
        next c => exact ih _ _ (fun k hk => hl k (.inr hk)) (bin_value (p := false) hx ha fun _ => c) e
        · cases e
  exact go s.more _ _ (fun k hk => h k (List.mem_append_right _ hk)) (atom s.first fun k hk => h k (List.mem_append_left _ hk)) hv

end

/-! ## The contract -/

open Ode (ResultRange Kind M64)
open Ode.FnRead (Param OContract contractOf require bitsOf resultBits conj promise fieldBound stackOf entryOnly nameResult tests within Places placeIn named namedAll)
open Ode.AccordRead (nodes)

def asParam (q : ParamS) : Param := { name := q.name, ty := .prim "u64", vartime := q.vartime, range := q.range }
theorem param_ok (q : ParamS) : (asParam q).ok = true := by simp [asParam, Param.ok]
theorem param_flat (q : ParamS) : (asParam q).isArray = false := by simp [asParam, Param.isArray]
theorem param_args (q : ParamS) : (asParam q).args = [(q.name, .number)] := by simp [asParam, Param.args]

theorem flat_one {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun a => [f a]) = l.map f := by induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, ih]; rfl
theorem look_all {l : List ParamS} {β : Type} {v : β} {q : ParamS} (h : q ∈ l) : (l.map fun a => (a.name, v)).lookup q.name = some v := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases e : q.name = a.name
    · simp [e]
    · have : (q.name == a.name) = false := by simpa using e
      rw [this]; exact ih ((List.mem_cons.mp h).resolve_left fun h => e (h ▸ rfl))
theorem same_name {l : List ParamS} (nd : (l.map (·.name)).Nodup) {a b : ParamS} (ha : a ∈ l) (hb : b ∈ l) (e : a.name = b.name) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with h3 | h3 <;> rcases List.mem_cons.mp hb with h4 | h4
    · rw [h3, h4]
    · subst h3; exact absurd (List.mem_map.mpr ⟨b, h4, e.symm⟩) h1
    · subst h4; exact absurd (List.mem_map.mpr ⟨a, h3, e⟩) h1
    · exact ih h2 h3 h4
theorem map_some {α β : Type} (l : List α) (f : α → β) : l.filterMap (fun x => some (f x)) = l.map f := by induction l with | nil => rfl | cons a l ih => simp

theorem loop {α σ : Type} {l : List α} {f : α → σ → Except String (ForInStep σ)} {g : σ → α → σ} (h : ∀ a ∈ l, ∀ s, f a s = .ok (.yield (g s a))) (s : σ) : forIn l s f = .ok (l.foldl g s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a List.mem_cons_self]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _
theorem idle {α σ : Type} {l : List α} {f : α → σ → Except String (ForInStep σ)} (h : ∀ a ∈ l, ∀ s, f a s = .ok (.yield s)) (s : σ) : forIn l s f = .ok s := by
  rw [loop (g := fun s _ => s) h]; congr 1; induction l with | nil => rfl | cons a l ih => exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem require_lo {k : Contract} {nums : List String} {x : String} {n : Nat} (h : x ∈ nums) (hn : n < 2 ^ 64) : require k nums (.bin ">=" (.name x) (.num n)) = .ok { k with atLeast := k.atLeast ++ [(x, n)] } := by
  have : (n : Int) < (Ode.M64 : Int) := by unfold Ode.M64; omega
  simp [require, h, this, pure, Except.pure]
theorem require_hi {k : Contract} {nums : List String} {x : String} {n : Nat} (h : x ∈ nums) (hn : n < 2 ^ 64) : require k nums (.bin "<" (.name x) (.num n)) = .ok { k with bounds := k.bounds ++ [(x, n)] } := by
  have : (n : Int) < (Ode.M64 : Int) := by unfold Ode.M64; omega
  simp [require, h, this, pure, Except.pure]

/-- What a range adds to the contract. -/
def bound (s : Contract) (p : Param) : Contract := match p.range with
  | some (lo, hi) => { s with atLeast := if lo > 0 then s.atLeast ++ [(p.name, lo)] else s.atLeast, bounds := if hi < 2 ^ 64 then s.bounds ++ [(p.name, hi)] else s.bounds }
  | none => s
def lows (qs : List ParamS) : List (String × Nat) := qs.flatMap fun q => match q.range with | some (lo, _) => if lo > 0 then [(q.name, lo)] else [] | none => []
def highs (qs : List ParamS) : List (String × Nat) := qs.flatMap fun q => match q.range with | some (_, hi) => [(q.name, hi)] | none => []
theorem bounds_are {qs : List ParamS} (small : ∀ q ∈ qs, ∀ lo hi, q.range = some (lo, hi) → lo < hi ∧ hi ≤ 4294967296) (k : Contract) :
    (qs.map asParam).foldl bound k = { k with atLeast := k.atLeast ++ lows qs, bounds := k.bounds ++ highs qs } := by
  induction qs generalizing k with
  | nil => simp [lows, highs]
  | cons q qs ih =>
    rw [List.map_cons, List.foldl_cons, ih fun q hq => small q (List.mem_cons_of_mem _ hq)]
    have small := small q List.mem_cons_self
    obtain ⟨⟨vt, rg⟩, nm⟩ := q
    cases rg with
    | none => simp [bound, asParam, lows, highs]
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have s1 := small lo hi rfl
      by_cases h0 : lo > 0 <;> simp [bound, asParam, lows, highs, h0, show hi < 2 ^ 64 by omega]
theorem entry_is {qs : List ParamS} {a b c d f g h} (p : Bool) (e : OExpr) : entryOnly ⟨qs.map asParam, a, b, c, d, f, g, h⟩ p e = true := by
  unfold entryOnly; simp [asParam]
theorem none_all {α β : Type} (l : List α) : l.filterMap (fun _ => (none : Option β)) = [] := by simp
theorem stack_num (number : OExpr → Except String SExpr) (nums : List String) {N : Nat} (few : N < 2 ^ 63) :
    stackOf number nums (.num N) = .ok (N, none) := by
  unfold stackOf; simp [constOf, Option.filter, show N < 9223372036854775808 from few]; rfl
theorem no_field (a b : OExpr) (ps : List Param) : fieldBound ps (.bin "==" a b) = .ok none := by unfold fieldBound; rfl
theorem any_no {α : Type} (l : List α) : l.any (fun _ => false) = false := by simp

theorem placeIn_none (e : OExpr) : placeIn [] e = none := by unfold placeIn; split <;> simp

mutual
/-- Where nothing is written, no element gets a name. -/
theorem named_none : ∀ (e : OExpr) (k : Places), named [] e k = .ok (e, k)
  | .num _, _ | .bool _, _ | .ident _, _ | .const _ _, _ => by unfold named; rw [placeIn_none]; rfl
  | .un _ a, k | .field a _, k => by unfold named; rw [placeIn_none]; simp [named_none a k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  | .bin _ a b, k | .index a b, k | .letx _ _ a b, k => by
    unfold named; rw [placeIn_none]; simp [named_none a k, named_none b k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  | .slice a b c, k | .comp a _ b c, k | .ifx a b c, k => by
    unfold named; rw [placeIn_none]; simp [named_none a k, named_none b k, named_none c k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  | .list es, k => by unfold named; rw [placeIn_none]; simp [namedAll_none es k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  | .withx a es, k => by unfold named; rw [placeIn_none]; simp [named_none a k, namedAll_none es k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  | .call f es, k => by
    unfold named; rw [placeIn_none]
    by_cases h : f = "old"
    · subst h; rfl
    · simp [h, namedAll_none es k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem namedAll_none : ∀ (es : List OExpr) (k : Places), namedAll [] es k = .ok (es, k)
  | [], _ => by unfold namedAll; rfl
  | e :: es, k => by unfold namedAll; simp [named_none e k, namedAll_none es k, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
end

theorem run_named (e : OExpr) (k : Places) : (named [] e).run k = .ok (e, k) := named_none e k
theorem no_name (l : List OExpr) (p : OExpr → Bool) (h : ∀ e, p e = false) : l.any p = false := by simp [h]

/-- The range of a result. -/
def rangeOf : Option (Nat × Nat) → ResultRange
  | some (lo, hi) => ⟨lo, some hi⟩
  | none => {}

/-- What `contractOf` makes of a contract without definitions of its own. -/
def contractMade (arm : Bool) (qs : List ParamS) (r : ParamS) (N : Nat) (x : SExpr) : Contract :=
  { args := qs.map fun q => (q.name, .number), returns := some x, retRange := rangeOf r.range, stack := N, bounds := highs qs, atLeast := lows qs,
    hidden := (qs.filter fun q => !q.vartime).map (·.name), arm64 := arm }

theorem contractOf_is (arm : Bool) (fns : List OSpecFn) (qs : List ParamS) (r : ParamS) (v : OExpr) (N : Nat)
   (nd : (qs.map (·.name)).Nodup)
   (noRes : ∀ q ∈ qs, q.name ≠ "result")
   (fit : qs.length ≤ 6)
   (small : ∀ q ∈ qs, ∀ lo hi, q.range = some (lo, hi) → lo < hi ∧ hi ≤ 4294967296)
   (small' : ∀ lo hi, r.range = some (lo, hi) → hi ≤ 4294967296) (x : SExpr) (noIf : tests x = false)
   (hv : ∀ sc : Scope, (∀ q ∈ qs, sc.lookup q.name = some (.int 64)) → lower (defTypes fns) sc none v = .ok x)
   (clean : r.vartime = true → (contractMade arm qs r N x).traceClean x = true)
   (few : N < 2 ^ 63) (hN : ∀ sc, lower (defTypes fns) sc none (.num N) = .ok (.num N))
   (defs : List Def) (hd : fns.mapM (lowerSpecFn (defTypes fns)) = .ok defs) :
   contractOf arm fns { params := qs.map asParam, ret := some (asParam r), ensures := [.bin "==" (.ident "result") v], stack := some (.num N) } =
     .ok (defs, contractMade arm qs r N x) := by
  have ok := param_ok; have flat := param_flat; have args := param_args
  have mode : ∀ q, (asParam q).mode = "" := fun _ => rfl
  have name : ∀ q, (asParam q).name = q.name := fun _ => rfl
  have preds : ∀ q, (asParam q).preds = [] := fun _ => rfl
  have e1 : conj (.bin "==" (.ident "result") v) = [.bin "==" (.ident "result") v] := rfl
  have w0 : (qs.map asParam).filter (fun p => p.mode != "") = [] := by rw [List.filter_eq_nil_iff]; intro p h; obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; rw [mode]; decide
  have a0 : (qs.map asParam).filter (fun p => p.isArray) = [] := by rw [List.filter_eq_nil_iff]; intro p h; obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; simp [param_flat]
  have a1 : qs.flatMap (fun a => [(a.name, Kind.number)]) = qs.map fun a => (a.name, Kind.number) := by exact flat_one qs _
  have hres : (qs.map asParam).any (fun p => p.name == "result") = false := by
    rw [List.any_eq_false]; intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [asParam, beq_iff_eq]; exact noRes q hq
  have hfit : ¬ (qs.map fun a => (a.name, Kind.number)).length > (Contract.argRegs { args := qs.map fun a => (a.name, Kind.number), returns := none, stack := 0, arm64 := arm, needs := [] }).length := by
    rw [List.length_map]; cases arm <;> simp [Contract.argRegs, Ode.argRegsX86, Ode.argRegsArm] <;> omega
  unfold contractOf
  simp only [w0, a0, hres, List.map_map, Function.comp_def, name, nd, Bool.false_eq_true, ite_false]
  rw [loop (l := qs.map asParam) (g := fun s _ => s)]
  rotate_left
  · intro p h s; obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; rw [ok]; rfl
  simp only [List.flatMap_cons, List.flatMap_nil, e1, List.append_nil, List.mapM_cons, List.mapM_nil, promise, List.any_nil, List.nil_append, List.filterMap_nil, List.any_map, List.flatMap_map, Function.comp_def, mode, args, flat, preds,
    bind, Except.bind, pure, Except.pure, List.filterMap_cons, id, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false, not_true, List.forIn_nil, List.filterMap_map, List.filterMap_nil, map_some, a1, List.map_map, nd, hfit]
  rw [loop (l := qs.map asParam) (g := bound)]
  rotate_left
  · intro p h s; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    have mem : q.name ∈ qs.map (·.name) := List.mem_map.mpr ⟨q, hq, rfl⟩
    have small := small q hq
    obtain ⟨⟨vt, rg⟩, nm⟩ := q
    cases rg with
    | none => simp [bound, asParam, Param.isArray] <;> rfl
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have s1 := small lo hi rfl
      by_cases h0 : lo > 0 <;> by_cases h1 : hi < 2 ^ 64 <;> simp [bound, asParam, Param.isArray, h0, h1, require_lo (n := lo) mem (by omega), require_hi (n := hi) mem (by omega)] <;> rfl
  simp only [bounds_are small]
  rw [idle]
  rotate_left
  · intro x hx s
    have hx : x.1 ∈ qs.map asParam := by obtain ⟨p, i⟩ := x; exact (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
    obtain ⟨q, -, e⟩ := List.mem_map.mp hx
    rw [idle]
    intro p hp s; rw [← e, flat]; rfl
  simp only [entry_is, Bool.not_true, Bool.false_eq_true, ite_false, List.eraseDups_nil, List.any_nil, Bool.or_self, any_no, Bool.false_and, none_all, stack_num _ _ few, hd, List.forIn_cons, List.forIn_nil, no_field, List.nil_append, Option.isSome_some, Option.isNone_none, Bool.and_self, ite_true, run_named]
  rw [no_name _ _ (fun e => by cases e <;> rfl)]
  simp only [Bool.not_false, Bool.and_self, ite_true]
  rw [hv]
  rotate_left
  · intro q hq
    have : ∀ f : ParamS → Scope, (∀ a, f a = [(a.name, Ty.int 64)]) → (qs.flatMap f).lookup q.name = some (.int 64) := fun f h => by
      rw [show f = fun a => [(a.name, Ty.int 64)] from funext h, flat_one]; exact look_all hq
    refine this _ ?_
    intro a; obtain ⟨⟨vt, rg⟩, nm⟩ := a; rfl
  simp only [ok, bind, Except.bind, pure, Except.pure, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil, Option.isNone_some, Bool.false_and, List.map_map, List.filter_map, Function.comp_def, name, mode, List.filter_nil, List.map_nil, List.nil_append]
  have hh : qs.filter (fun x => !((qs.filter fun x => (asParam x).vartime && "" != "out").map (·.name) ++ (qs.filter fun x => !qs.any fun y => y.name == x.name).map (·.name)).contains x.name) = qs.filter fun q => !q.vartime := by
    refine List.filter_congr fun q hq => ?_
    have none' : (qs.filter fun x => !qs.any fun y => y.name == x.name) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp only [Bool.not_eq_true', Bool.not_eq_false]; exact List.any_eq_true.mpr ⟨x, hx, by simp⟩
    rw [none', List.map_nil, List.append_nil]
    congr 1
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
      rw [← same_name nd h1 hq e]; simpa [asParam] using h2
    · intro h; exact ⟨q, List.mem_filter.mpr ⟨hq, by simpa [asParam] using h⟩, rfl⟩
  rw [hh]
  have unnamed : ∀ vt k, nameResult vt k x = ([], k) := fun _ _ => by unfold nameResult; rw [noIf]; rfl
  obtain ⟨⟨vt, rg⟩, nm⟩ := r
  cases rg with
  | none => simp [asParam, resultBits, bitsOf, rangeOf, unnamed, contractMade]; exact clean
  | some lh => obtain ⟨lo, hi⟩ := lh; have := small' lo hi rfl; simp [asParam, resultBits, bitsOf, rangeOf, unnamed, contractMade, show hi < 18446744073709551616 by omega]; exact clean

end OdeVerify
