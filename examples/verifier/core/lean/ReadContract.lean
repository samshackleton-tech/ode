import Meets
import FnRead
/-!
# A contract that `fn_contract` reads, as `odeverify` translates it

These contracts have a small syntax. Here it is as a type, with what `odeverify` makes of each part once it has parsed it.
-/

namespace OdeVerify

open Ode (Contract Def SExpr Val Value)
open Ode.ExecRead (OExpr OType OSpecFn Defs Scope Ty Form lower lowerNumber lowerSpecFn constOf typeOf isTest toForm)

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

/-- `[vartime] u64 [in LO..HI]`, or `[vartime] usize`. -/
structure TypeS where
  usize : Bool := false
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

/-- The definitions as `odeverify` keeps them while it translates: each takes nothing. -/
structure Plainly (ds : Defs) (ks : List Nat) : Prop where
  types : ∀ k ∈ ks, ∃ t, (t = .int 64 ∨ t = .nat) ∧ ds.types.lookup (fname k) = some ([], t)
  words : ds.onWords = ["words"]

def Atom.uses : Atom → List Nat
  | .num _ => []
  | .ref k => [k]
def Sum'.uses (s : Sum') : List Nat := s.first.uses ++ s.more.flatMap fun a => a.2.uses

theorem fname_plain (k : Nat) : ∀ s ∈ ["old", "u8", "u16", "u32", "u64", "select", "lo", "hi", "counter", "words", "bytes_of", "le_bytes", "len", "word", "number.le"], fname k ≠ s := by
  intro s hs e
  have h := congrArg String.toList e
  unfold fname at h
  rw [String.toList_append, show ("f" : String).toList = ['f'] from rfl] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (List.cons.inj h).1 (by decide)

section
variable {ds : Defs} {ks : List Nat} {sc : Scope}

/-- The expression e is a number, and x is what it is translated to. -/
def Lowers (ds : Defs) (sc : Scope) (e : OExpr) (x : SExpr) : Prop := (∃ t, lower ds sc false e = .ok (x, t, .number)) ∧ lowerNumber ds sc e = .ok x

theorem lowers {e : OExpr} {x : SExpr} {t : Ty} (h : lower ds sc false e = .ok (x, t, .number)) (ne : ∀ a, e ≠ .call "counter" [a]) : Lowers ds sc e x := by
  refine ⟨⟨t, h⟩, ?_⟩
  rw [lowerNumber]
  · rw [h]; rfl
  · exact ne

theorem atom_lower (D : Plainly ds ks) {a : Atom} (h : ∀ k ∈ a.uses, k ∈ ks) : Lowers ds sc a.expr a.term := by
  cases a with
  | num v => exact lowers (e := .num v) (t := .lit) (by rw [lower]; rfl) fun a h => by cases h
  | ref k =>
    obtain ⟨t, ht, look⟩ := D.types k (h k (by simp [Atom.uses]))
    have ne := fname_plain k
    refine lowers (e := .call (fname k) []) (t := t) ?_ fun a h => by injection h with _ h; cases h
    rw [lower]
    · have none' : Ode.ExecRead.lowerArgs ds sc [] [] = .ok [] := by rw [Ode.ExecRead.lowerArgs]; intro _ _ _ _ _ h; cases h
      have given : t.given = .number := by rcases ht with rfl | rfl <;> rfl
      have elem : ¬ (fname k ∈ ds.onWords) := fun hw => by rw [D.words] at hw; exact ne _ (by decide) (List.mem_singleton.mp hw)
      simp [ne, look, elem, none', given, bind, Except.bind, pure, Except.pure]
      rfl
    all_goals (intros; rename_i h; cases h)

theorem bin_lower {p : Bool} {a b : OExpr} {x y : SExpr} (ha : Lowers ds sc a x) (hb : Lowers ds sc b y) : Lowers ds sc (.bin (sign p) a b) (.bin (sign p) x y) := by
  refine lowers (t := typeOf ds sc (.bin (sign p) a b)) ?_ fun a h => by cases h
  rw [lower]
  cases p <;> simp only [sign, Bool.false_eq_true, ite_true, ite_false] <;> simp [isTest, ha.2, hb.2, bind, Except.bind, pure, Except.pure] <;> cases constOf b <;> rfl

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

theorem term_plain (s : Sum') : ∀ v x r, s.term ≠ .letx v x r := by
  have go : ∀ (l : List (Bool × Atom)) (x : SExpr), (∀ v y r, x ≠ .letx v y r) → ∀ v y r, l.foldl (fun e (p, a) => .bin (sign p) e a.term) x ≠ .letx v y r := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun x _ => ih _ fun _ _ _ h => by cases h
  exact go s.more _ (by intro v x r h; cases h' : s.first <;> rw [h'] at h <;> cases h)

def DefS.parsed (d : DefS) : OSpecFn := ⟨fname d.k, [], .prim (if d.nat then "nat" else "u64"), d.sum.expr⟩
def DefS.made (d : DefS) : Def := ⟨fname d.k, [], d.sum.term⟩

/-- A definition, translated. -/
theorem def_lower (D : Plainly ds ks) {d : DefS} (h : ∀ k ∈ d.sum.uses, k ∈ ks) : lowerSpecFn ds d.parsed = .ok d.made := by
  obtain ⟨⟨t, e⟩, -⟩ := sum_lower (sc := []) D h
  have elem : ds.onWords.contains (fname d.k) = false := by rw [D.words]; simpa using fname_plain d.k "words" (by decide)
  have flat : (OType.prim (if d.nat then "nat" else "u64")).value.isArr = false := by cases d.nat <;> rfl
  unfold lowerSpecFn DefS.parsed
  simp only [elem, List.zip_nil_left, List.map_nil, e, bind, Except.bind, flat, Bool.false_eq_true, ite_false, pure, Except.pure]
  have under : ∀ f : SExpr → Except String SExpr, Ode.ExecRead.underLets f d.sum.term = f d.sum.term := fun f => by
    cases h : d.sum.term <;> first | rfl | exact absurd h (term_plain _ _ _ _)
  rw [under]
  rfl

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
open Ode.FnRead (Param OContract contractOf require bitsOf conj promise fieldBound stackOf entryOnly subst)
open Ode.ExecRead (computeWordModeFns countersOf takes nodes)

theorem words_is (fns : List OSpecFn) (h : ∀ f ∈ fns, f.name ≠ "words" ∧ f.params = [] ∧ (f.retTy = .prim "nat" ∨ f.retTy = .prim "u64")) : computeWordModeFns fns = ["words"] := by
  have a : fns.any (fun sf => sf.name == "words") = false := by simpa using fun f hf => (h f hf).1
  have b : ∀ g : OSpecFn → Option String, (∀ f ∈ fns, g f = none) → fns.filterMap g = [] := fun g hg => List.filterMap_eq_nil_iff.mpr hg
  have w : ∀ f ∈ fns, f.retTy.isWordArray = false ∧ (f.retTy == .prim "u32") = false := fun f hf => by rcases (h f hf).2.2 with e | e <;> rw [e] <;> exact ⟨rfl, by decide⟩
  unfold computeWordModeFns
  dsimp only
  rw [a, b _ fun f hf => by simp [w f hf]]
  cases fns with
  | nil => rfl
  | cons f l =>
    show computeWordModeFns.prop _ (l.length + 1) _ = _
    unfold computeWordModeFns.prop
    dsimp only
    rw [b _ fun f hf => by simp [w f hf]]
    rfl
theorem counters_is (fns : List OSpecFn) (h : ∀ f ∈ fns, f.params = []) : countersOf fns = [] := by
  have : (fns.map (·.params.length)).sum = 0 := by
    induction fns with
    | nil => rfl
    | cons f l ih => simp only [List.map_cons, List.sum_cons, h f List.mem_cons_self]; rw [ih fun g hg => h g (List.mem_cons_of_mem _ hg)]; rfl
  unfold countersOf; rw [this]; rfl

def asParam (q : ParamS) : Param := { name := q.name, ty := .prim (if q.usize then "usize" else "u64"), vartime := q.vartime, range := q.range }
theorem param_ok (q : ParamS) : (asParam q).ok = true := by cases h : q.usize <;> simp [asParam, Param.ok, h, bitsOf]
theorem param_flat (q : ParamS) : (asParam q).isArray = false := by simp [asParam, Param.isArray]
theorem param_noWord (q : ParamS) : (asParam q).ty.isWordArray = false := by simp [asParam, OType.isWordArray]
theorem param_args (q : ParamS) (b : Bool) : (asParam q).args b = [(q.name, .number)] := by simp [asParam, Param.args]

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
    obtain ⟨⟨u, vt, rg⟩, nm⟩ := q
    cases rg with
    | none => simp [bound, asParam, lows, highs]
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have s1 := small lo hi rfl
      by_cases h0 : lo > 0 <;> simp [bound, asParam, lows, highs, h0, show hi < 2 ^ 64 by omega]
theorem entry_is {qs : List ParamS} {a b c d f g h} (p : Bool) (e : OExpr) : entryOnly ⟨qs.map asParam, a, b, c, d, f, g, h⟩ p e = true := by
  unfold entryOnly; simp [asParam]
theorem subst_nil : ∀ e : SExpr, subst [] e = e
  | .name x => rfl
  | .num n => rfl
  | .nil => rfl
  | .bin op a b => by simp only [subst, subst_nil a, subst_nil b]
  | .ifx c a b => by simp only [subst, subst_nil a, subst_nil b, subst_nil c]
  | .index a b => by simp only [subst, subst_nil a, subst_nil b]
  | .call f a => by simp only [subst, subst_nil a]
  | .list a => by simp only [subst, subst_nil a]
  | .cons a b => by simp only [subst, subst_nil a, subst_nil b]
  | .letx x a b => by simp only [subst, List.filter_nil, subst_nil a, subst_nil b]
  | .each e x a b => by simp only [subst, List.filter_nil, subst_nil a, subst_nil b, subst_nil e]
  | .slice a b c => by unfold subst; cases a <;> simp only [List.lookup_nil, subst_nil b, subst_nil c, subst_nil (.num _), subst_nil .nil, subst_nil (.bin _ _ _), subst_nil (.ifx _ _ _), subst_nil (.index _ _), subst_nil (.call _ _), subst_nil (.list _), subst_nil (.cons _ _), subst_nil (.letx _ _ _), subst_nil (.each _ _ _ _), subst_nil (.slice _ _ _), subst_nil (.withx _ _), subst_nil (.record _ _), subst_nil (.field _ _)]
  | .withx a b => by simp only [subst, subst_nil a, subst_nil b]
  | .record n a => by simp only [subst, subst_nil a]
  | .field a n => by simp only [subst, subst_nil a]
theorem none_all {α β : Type} (l : List α) : l.filterMap (fun _ => (none : Option β)) = [] := by simp
theorem stack_num (nums : List String) (N : Nat) : stackOf nums (.num N) = .ok (N, none) := rfl
theorem no_field (a b : OExpr) (ps : List Param) : fieldBound ps (.bin "==" a b) = .ok none := by unfold fieldBound; rfl
theorem any_no {α : Type} (l : List α) : l.any (fun _ => false) = false := by simp

/-- The range of a result. -/
def rangeOf : Option (Nat × Nat) → ResultRange
  | some (lo, hi) => ⟨lo, some hi⟩
  | none => {}

theorem contractOf_is (arm : Bool) (fns : List OSpecFn) (qs : List ParamS) (r : ParamS) (v : OExpr) (N : Nat)
   (hf : ∀ f ∈ fns, f.name ≠ "words" ∧ f.params = [] ∧ (f.retTy = .prim "nat" ∨ f.retTy = .prim "u64")) (nd : (qs.map (·.name)).Nodup) (small : ∀ q ∈ qs, ∀ lo hi, q.range = some (lo, hi) → lo < hi ∧ hi ≤ 4294967296) 
   (small' : ∀ lo hi, r.range = some (lo, hi) → hi ≤ 4294967296) (x : SExpr) (hv : ∀ sc : Scope, (∀ q ∈ qs, sc.lookup q.name = some (.int 64, .number, none)) → lowerNumber ⟨fns.map fun sf => (sf.name, takes ["words"] [] sf, sf.retTy.value), ["words"]⟩ sc v = .ok x)
   (hN : ∀ sc, lowerNumber ⟨fns.map fun sf => (sf.name, takes ["words"] [] sf, sf.retTy.value), ["words"]⟩ sc (.num N) = .ok (.num N))
   (defs : List Def) (hd : fns.mapM (lowerSpecFn ⟨fns.map fun sf => (sf.name, takes ["words"] [] sf, sf.retTy.value), ["words"]⟩) = .ok defs) :
   contractOf arm fns { params := qs.map asParam, ret := some (asParam r), ensures := [.bin "==" (.ident "result") v], stack := some (.num N) } =
     .ok (defs, { args := qs.map fun q => (q.name, .number), returns := some x, retRange := rangeOf r.range, stack := N, bounds := highs qs, atLeast := lows qs,
                  hidden := (qs.filter fun q => !q.vartime).map (·.name), arm64 := arm }) := by
  have ok := param_ok; have flat := param_flat; have noWord := param_noWord; have args := param_args
  have mode : ∀ q, (asParam q).mode = "" := fun _ => rfl
  have name : ∀ q, (asParam q).name = q.name := fun _ => rfl
  have align : ∀ q, (asParam q).align = 0 := fun _ => rfl
  have preds : ∀ q, (asParam q).preds = [] := fun _ => rfl
  have e1 : conj (.bin "==" (.ident "result") v) = [.bin "==" (.ident "result") v] := rfl
  have w0 : (qs.map asParam).filter (fun p => p.mode != "") = [] := by rw [List.filter_eq_nil_iff]; intro p h; obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; rw [mode]; decide
  have a0 : (qs.map asParam).filter (fun p => p.isArray) = [] := by rw [List.filter_eq_nil_iff]; intro p h; obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; simp [param_flat]
  have a1 : qs.flatMap (fun a => [(a.name, Kind.number)]) = qs.map fun a => (a.name, Kind.number) := by exact flat_one qs _
  unfold contractOf
  simp only [words_is fns hf, counters_is fns fun f h => (hf f h).2.1, w0, a0, List.map_map, Function.comp_def, name, nd]
  rw [loop (l := qs.map asParam) (g := fun s _ => s)]
  rotate_left
  · intro p h s; obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; rw [ok]; rfl
  simp only [List.flatMap_cons, List.flatMap_nil, e1, List.append_nil, List.mapM_cons, List.mapM_nil, promise, List.any_nil, List.nil_append, List.filterMap_nil, List.any_map, List.flatMap_map, Function.comp_def, mode, noWord, args, flat, preds,
    bind, Except.bind, pure, Except.pure, List.filterMap_cons, id, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false, not_true, List.forIn_nil, List.filterMap_map, List.filterMap_nil, map_some, a1, List.map_map, nd]
  rw [loop (l := qs.map asParam) (g := bound)]
  rotate_left
  · intro p h s; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    have mem : q.name ∈ qs.map (·.name) := List.mem_map.mpr ⟨q, hq, rfl⟩
    have small := small q hq
    obtain ⟨⟨u, vt, rg⟩, nm⟩ := q
    cases rg with
    | none => cases u <;> simp [bound, asParam, bitsOf, Param.isArray] <;> rfl
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      have s1 := small lo hi rfl
      by_cases h0 : lo > 0 <;> by_cases h1 : hi < 2 ^ 64 <;> cases u <;> simp [bound, asParam, bitsOf, Param.isArray, h0, h1, require_lo (n := lo) mem (by omega), require_hi (n := hi) mem (by omega)] <;> rfl
  simp only [bounds_are small]
  rw [idle]
  rotate_left
  · intro x hx s
    have hx : x.1 ∈ qs.map asParam := by obtain ⟨p, i⟩ := x; exact (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
    obtain ⟨q, -, e⟩ := List.mem_map.mp hx
    rw [idle]
    intro p hp s; rw [← e, flat]; rfl
  simp only [entry_is, Bool.not_true, Bool.false_eq_true, ite_false, List.eraseDups_nil, List.any_nil, Bool.or_self, any_no, Bool.false_and, none_all, subst_nil, hN, hd, stack_num, List.forIn_cons, List.forIn_nil, no_field, List.nil_append, Option.isSome_some, Option.isNone_none, Bool.and_self, ite_true]
  rw [hv]
  rotate_left
  · intro q hq
    have : ∀ f : ParamS → Scope, (∀ a, f a = [(a.name, Ty.int 64, .number, none)]) → (qs.flatMap f).lookup q.name = some (.int 64, .number, none) := fun f h => by
      rw [show f = fun a => [(a.name, Ty.int 64, .number, none)] from funext h, flat_one]; exact look_all hq
    refine this _ ?_
    intro a; obtain ⟨⟨u, vt, rg⟩, nm⟩ := a; cases u <;> rfl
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
  obtain ⟨⟨u, vt, rg⟩, nm⟩ := r
  cases rg with
  | none => cases u <;> simp [asParam, bitsOf, rangeOf]
  | some lh => obtain ⟨lo, hi⟩ := lh; have := small' lo hi rfl; cases u <;> simp [asParam, bitsOf, rangeOf, show hi < 18446744073709551616 by omega]

end OdeVerify
