import SoundAccord1Same
import SoundMade
import SoundSpec
/-!
# What a yes of `bytes` means

The restated contract says of an array which bytes it is, and the contract of Accord 1 which numbers. `bytes_right`: where
`bytes` says yes, the bytes are those of the numbers.
-/
namespace Accord

open Ode (SExpr Def)
open Same

/-- The bytes `l` are the numbers `ds`, `w` bytes for each, the lowest first. -/
def Stands (l : List Nat) (w : Nat) (ds : List Nat) : Prop :=
  l.length = w * ds.length ∧ ∀ i (h : i < ds.length), Ode.digits (l.map fun (b : Nat) => .int b) w (w * i) = some (ds[i] : Int)

theorem Stands.of_ints {w : Nat} {xs : List Ode.Val} {l : List Nat} (h : Ode.ofIntsLE w xs = some (l.map fun (b : Nat) => .int b)) :
    ∃ ds : List Nat, xs = ds.map (fun (n : Nat) => .int n) ∧ Stands l w ds := by
  obtain ⟨ns, rfl, small, len, get⟩ := Ode.ofIntsLE_spec w h
  refine ⟨ns, rfl, by simpa [Nat.mul_comm] using len, fun i hi => ?_⟩
  rw [Ode.digits_bytes (w := ns[i]) w fun j hj => ?_, Nat.mod_eq_of_lt (small _ (List.getElem_mem hi))]
  have := get i hi j hj
  rw [List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨b, hb, e⟩ := this
  rw [Nat.mul_comm w i, hb]
  simp only [Ode.Val.int.injEq] at e
  exact congrArg some (by exact_mod_cast e)

/-- A number of one byte is its byte. -/
theorem Stands.one (l : List Nat) : Stands l 1 l := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp [Ode.digits, hi]

/-- Where the bytes stand in memory, a number is what is loaded from its place. -/
theorem Stands.load {l ds : List Nat} {w : Nat} (h : Stands l w ds) {mem : Nat → Ode.Byte} {base : Nat} (there : ∀ k (h : k < l.length), (mem (base + k)).val = l[k])
    (i : Nat) (hi : i < ds.length) : Ode.load mem (base + i * w) w = ds[i] := by
  have main : ∀ (w o : Nat) (d : Int), Ode.digits (l.map fun (b : Nat) => .int b) w o = some d → (Ode.load mem (base + o) w : Int) = d := by
    intro w
    induction w with
    | zero => intro o d h; simp only [Ode.digits, Option.some.injEq] at h; simp [Ode.load, ← h]
    | succ w ih =>
      intro o d h
      simp only [Ode.digits] at h
      split at h
      · rename_i x more hx hm
        rw [List.getElem?_map, Option.map_eq_some_iff] at hx
        obtain ⟨b, hb, e⟩ := hx
        cases e
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
        have := ih _ _ hm
        cases h
        simp only [Ode.load, Int.natCast_add, Int.natCast_mul, there o lt]
        rw [show base + o + 1 = base + (o + 1) by omega, this]; rfl
      · cases h
  have := main w (w * i) _ (h.2 i hi)
  rw [Nat.mul_comm i w]; exact_mod_cast this

section
variable {defs : List Definition} {K : Known} {E : Env} {olds : List Def} {env : List (String × Ode.Val)}

/-! ## Names inside -/

theorem param_to {E' : Env} (h : E'.params = E.params) (k : Nat) : To defs E E' (.param k) (.param k) := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n => simp only [eval] at hn; exact Has.param (by rw [h]; exact hn)

theorem old_to {E' : Env} (h : E'.old = E.old) (k : Nat) : To defs E E' (.old k) (.old k) := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n => simp only [eval] at hn; exact Has.old (by rw [h]; exact hn)

/-- Inside a list that is made one by one, `v` is the variable. -/
theorem variable_related (R : Related K defs E env) (vars : K.vars = []) (last : K.last = none) (v : String) (i : Int) :
    Related { K with vars := [(v, 0)] } defs { E with vars := [.int i] } ((v, .int i) :: env) := by
  have other {x : String} (h : List.lookup x [(v, 0)] = none) : (x == v) = false := by
    cases e : x == v with | false => rfl | true => simp [List.lookup_cons, e] at h
  have look {x : String} {u : Ode.Val} (h : List.lookup x [(v, 0)] = none) (there : env.lookup x = some u) : List.lookup x ((v, .int i) :: env) = some u := by
    simp only [List.lookup_cons, other h]; exact there
  have reg {x : String} {k : Nat} (h : ({ K with vars := [(v, 0)] } : Known).register x k = true) : List.lookup x [(v, 0)] = none ∧ K.register x k = true := by
    simp only [Known.register, Bool.and_eq_true, Option.isNone_iff_eq_none] at h ⊢
    exact ⟨h.1.1.2, ⟨⟨h.1.1.1, by rw [vars]; rfl⟩, h.1.2⟩, h.2⟩
  refine { array := ?_, var := ?_, lets := ?_, result := ?_, len := ?_, register := ?_, flag := ?_, last := ?_, here := R.here, small := fun h => R.small h }
  · intro e x w h
    obtain ⟨k, l, c, hx, hv, hd, ht, w0⟩ := Known.array_iff.mp h
    obtain ⟨bs, vs, there, has, rest⟩ := R.array (Known.array_iff.mpr ⟨k, l, c, hx, by rw [vars]; rfl, hd, ht, w0⟩)
    refine ⟨bs, vs, look hv there, ?_, rest⟩
    rcases c with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact param_to (E := E) (E' := { E with vars := [.int i] }) rfl k _ has
    · exact old_to (E := E) (E' := { E with vars := [.int i] }) rfl k _ has
  · intro x u h
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; exact ⟨i, by simp only [List.lookup_cons, e], rfl⟩
    · simp at h
  · intro x d hv h
    obtain ⟨n, there, has⟩ := R.lets (by rw [vars]; rfl) h
    exact ⟨n, look hv there, has⟩
  · intro x hv hd h
    obtain ⟨n, there, has⟩ := R.result (by rw [vars]; rfl) hd h
    exact ⟨n, look hv there, has⟩
  · intro x k hv hd hr h
    obtain ⟨n, there, h1, h2⟩ := R.len (by rw [vars]; rfl) hd hr h
    exact ⟨n, look hv there, (param_to (E := E) (E' := { E with vars := [.int i] }) rfl k).len _ h1, (old_to (E := E) (E' := { E with vars := [.int i] }) rfl k).len _ h2⟩
  · intro x k w h ht
    obtain ⟨n, there, rest⟩ := R.register (reg h).2 ht
    exact ⟨n, look (reg h).1 there, rest⟩
  · intro x k h ht
    obtain ⟨n, there, rest⟩ := R.flag (reg h).2 ht
    exact ⟨n, look (reg h).1 there, rest⟩
  · intro x u h; rw [show ({ K with vars := [(v, 0)] } : Known).last = K.last from rfl, last] at h; cases h

/-- Behind a `let`, its name is what it stands for. -/
theorem let_related (R : Related K defs E env) (vars : K.vars = []) (last : K.last = none) (y : String) {d : Expr} {n : Int} (h : ∀ vs, Has defs { E with vars := vs } d (.int n)) :
    Related { K with lets := (y, d) :: K.lets } defs E ((y, .int n) :: env) := by
  have other {x : String} (h : List.lookup x ((y, d) :: K.lets) = none) : (x == y) = false ∧ K.lets.lookup x = none := by
    cases e : x == y with | false => simpa [List.lookup_cons, e] using h | true => simp [List.lookup_cons, e] at h
  have look {x : String} {u : Ode.Val} (h : List.lookup x ((y, d) :: K.lets) = none) (there : env.lookup x = some u) : List.lookup x ((y, .int n) :: env) = some u := by
    simp only [List.lookup_cons, (other h).1]; exact there
  have reg {x : String} {k : Nat} (h : ({ K with lets := (y, d) :: K.lets } : Known).register x k = true) : List.lookup x ((y, d) :: K.lets) = none ∧ K.register x k = true := by
    simp only [Known.register, Bool.and_eq_true, Option.isNone_iff_eq_none] at h ⊢
    exact ⟨h.1.2, ⟨⟨h.1.1.1, h.1.1.2⟩, (other h.1.2).2⟩, h.2⟩
  refine { array := ?_, var := ?_, lets := ?_, result := ?_, len := ?_, register := ?_, flag := ?_, last := ?_, here := R.here, small := fun h => R.small h }
  · intro e x w h
    obtain ⟨k, l, c, hx, hv, hd, ht, w0⟩ := Known.array_iff.mp h
    obtain ⟨bs, vs, there, rest⟩ := R.array (Known.array_iff.mpr ⟨k, l, c, hx, hv, (other hd).2, ht, w0⟩)
    exact ⟨bs, vs, look hd there, rest⟩
  · intro x u h; rw [show ({ K with lets := (y, d) :: K.lets } : Known).vars = K.vars from rfl, vars] at h; simp at h
  · intro x d' hv h'
    simp only [List.lookup_cons] at h'
    split at h'
    · rename_i e; cases h'; exact ⟨n, by simp only [List.lookup_cons, e], h⟩
    · rename_i e
      obtain ⟨m, there, has⟩ := R.lets hv h'
      exact ⟨m, by simp only [List.lookup_cons, e]; exact there, has⟩
  · intro x hv hd h
    obtain ⟨m, there, has⟩ := R.result hv (other hd).2 h
    exact ⟨m, look hd there, has⟩
  · intro x k hv hd hr h
    obtain ⟨m, there, rest⟩ := R.len hv (other hd).2 hr h
    exact ⟨m, look hd there, rest⟩
  · intro x k w h ht
    obtain ⟨m, there, rest⟩ := R.register (reg h).2 ht
    exact ⟨m, look (reg h).1 there, rest⟩
  · intro x k h ht
    obtain ⟨m, there, rest⟩ := R.flag (reg h).2 ht
    exact ⟨m, look (reg h).1 there, rest⟩
  · intro x u h; rw [show ({ K with lets := (y, d) :: K.lets } : Known).last = K.last from rfl, last] at h; cases h

/-! ## Elements -/

theorem Each.imp {α β : Type} {R S : α → β → Prop} (f : ∀ {a b}, R a b → S a b) : ∀ {as : List α} {bs : List β}, Each R as bs → Each S as bs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (f h) (t.imp f)

theorem Each.of_get {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, as.length = bs.length → (∀ i (h1 : i < as.length) (h2 : i < bs.length), R as[i] bs[i]) → Each R as bs
  | [], [], _, _ => .nil
  | a :: as, b :: bs, len, h => .cons (h 0 (by simp) (by simp)) (Each.of_get (by simpa using len) fun i h1 h2 => h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

/-- `list v in l of body`, from what `body` is for each element. -/
theorem Has.each {l body : Expr} {xs ys : List Val} (hl : Has defs E l (.list xs)) (h : Each (fun x y => Has defs { E with vars := E.vars ++ [x] } body y) xs ys) :
    Has defs E (.through .list l body) (.list ys) := by
  have some_ : ∃ n, Each (fun x y => eval defs n { E with vars := E.vars ++ [x] } body = some y) xs ys := by
    clear hl
    induction h with
    | nil => exact ⟨0, .nil⟩
    | cons h _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := h
      exact ⟨max n m, .cons (eval_mono (Nat.le_max_right ..) hm) (hn.imp fun h => eval_mono (Nat.le_max_left ..) h)⟩
  obtain ⟨n, hn⟩ := some_
  obtain ⟨m, hm⟩ := hl
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_right n m) hm, Through.apply]
  have there : (xs.map fun v => eval defs (max n m) { E with vars := E.vars ++ [v] } body) = ys.map some := by
    clear hm h
    induction hn with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons]; rw [eval_mono (Nat.le_max_left ..) h, ih]
  have all : ∀ ys : List Val, (ys.map some).mapM id = some ys := by
    intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.mapM_cons, ih]
  rw [there, all]; rfl

theorem ints_of : ∀ {xs : List Ode.Val}, (∀ i (h : i < xs.length), ∃ d : Int, xs[i] = .int d) → ∃ ds : List Int, xs = ds.map .int
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨d, hd⟩ := h 0 (by simp)
    obtain ⟨ds, rfl⟩ := ints_of (xs := xs) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)
    exact ⟨d :: ds, by simp at hd; simp [hd]⟩

/-- Where each element that the one side makes is that of the other, the other side has the list. -/
theorem elem_right {env : Nat → List (String × Ode.Val)} (R : ∀ i : Nat, Related K defs { E with vars := [.int (i : Int)] } (env i)) (vars : E.vars = []) {fuel n w : Nat} (pos : 0 < n) :
    ∀ {depth : Nat} {e : Expr} {s : SExpr} {xs : List Ode.Val}, elem defs K fuel n w depth e s = true → xs.length = n → (∀ i (h : i < xs.length), Is olds (env i) s xs[i]) →
      ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ xs = ds.map .int
  | 0, _, _, _, h, _, _ => by simp [elem] at h
  | depth + 1, e, s, xs, h, len, all => by
    have whole {k : Nat} {e : Expr} (he : e = .param k ∨ e = .old k) (h : (isKind K.takes[k]? (.list (some n) (.unsigned w)) && number defs K fuel (.index e (.var 0)) s) = true) :
        ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ xs = ds.map .int := by
      simp only [Bool.and_eq_true] at h
      obtain ⟨hk, hs⟩ := h
      have one (i : Nat) (hi : i < xs.length) : ∃ (d : Int) (l : List Val), xs[i] = .int d ∧ (E.params[k]? = some (.list l) ∨ E.old[k]? = some (.list l)) ∧ Has defs E e (.list l) ∧ l[i]? = some (.int d) := by
        obtain ⟨d, e1, hd⟩ := number_right (R i) fuel hs (all i hi)
        obtain ⟨l, j, hl, hj, el⟩ := hd.index_inv
        cases hj.unique (Has.var (v := .int (i : Int)) rfl)
        have el : l[i]? = some (.int d) := by simpa [element] using el
        rcases he with rfl | rfl
        · have hl : Has defs E (.param k) (.list l) := param_to (E := { E with vars := [.int (i : Int)] }) (E' := E) rfl k _ hl
          obtain ⟨m, hm⟩ := hl
          cases m with | zero => simp [eval] at hm | succ m => simp only [eval] at hm; exact ⟨d, l, e1, .inl hm, Has.param hm, el⟩
        · have hl : Has defs E (.old k) (.list l) := old_to (E := { E with vars := [.int (i : Int)] }) (E' := E) rfl k _ hl
          exact ⟨d, l, e1, .inr hl.old_inv, hl, el⟩
      obtain ⟨_, l, _, there, hl, _⟩ := one 0 (by omega)
      obtain ⟨vs, same, _, hlen⟩ := (R 0).small (isKind_eq hk) _ there
      cases same
      have hlen := hlen n rfl
      refine ⟨vs.map fun (n : Nat) => (n : Int), by simpa [Function.comp_def] using hl, List.ext_getElem (by simp [len, hlen]) fun i h1 h2 => ?_⟩
      obtain ⟨d, l', e1, _, hl', el⟩ := one i h1
      cases hl.unique hl'
      rw [e1]
      simp only [List.getElem?_map, Option.map_eq_some_iff, Val.int.injEq] at el
      obtain ⟨x, hx, rfl⟩ := el
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      simp
    unfold elem at h
    split at h
    · -- an `if`, on a flag
      rename_i c a b
      split at h
      · rename_i t x y
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hc, ha⟩, hb⟩ := h
        obtain ⟨b0, has, _⟩ := flag_right (olds := olds) (R 0) hc
        have test (i : Nat) : ∀ v, Is olds (env i) t v → v = .bool b0 := by
          obtain ⟨bi, hi, only⟩ := flag_right (olds := olds) (R i) hc
          cases (hi []).unique (has [])
          exact only
        cases b0 with
        | true =>
          obtain ⟨ds, hd, e⟩ := elem_right R vars pos ha len fun i hi => by
            rcases (all i hi).ifx with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · cases test i _ h
          exact ⟨ds, (has E.vars).ite (by simpa using hd), e⟩
        | false =>
          obtain ⟨ds, hd, e⟩ := elem_right R vars pos hb len fun i hi => by
            rcases (all i hi).ifx with ⟨h, _⟩ | ⟨_, h⟩
            · cases test i _ h
            · exact h
          exact ⟨ds, (has E.vars).ite (by simpa using hd), e⟩
      · cases h
    · -- `list v in 0 ..< n of body`
      rename_i lo hi body
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
      have one (i : Nat) (hi : i < xs.length) := number_right (R i) fuel hs (all i hi)
      obtain ⟨ds, rfl⟩ := ints_of fun i hi => let ⟨d, e, _⟩ := one i hi; ⟨d, e⟩
      have len : ds.length = n := by simpa using len
      refine ⟨ds, Has.each (xs := (List.range n).map fun (k : Nat) => .int (k : Int)) ((Has.num 0).op (Has.num n) (by simp [Op.apply])) (Each.of_get (by simp [len]) fun i h1 h2 => ?_), rfl⟩
      obtain ⟨d, e, hd⟩ := one i (by simpa using h2)
      simp only [List.getElem_map, Ode.Val.int.injEq] at e
      simp only [List.getElem_map, List.getElem_range, e, vars, List.nil_append]
      exact hd
    · exact whole (.inl rfl) h
    · exact whole (.inr rfl) h
    · cases h

/-- A list that is made one by one. -/
theorem made_right (R : Related K defs E env) (vars : E.vars = []) {fuel n w : Nat} (pos : 0 < n) {e : Expr} {s : SExpr} {xs : List Ode.Val}
    (h : made defs K fuel n w e s = true) (i : Is olds env s (.list xs)) : ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ xs = ds.map .int ∧ ds.length = n := by
  unfold made at h
  split at h
  · rename_i x v lo m
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, kv⟩, kl⟩, h⟩ := h
    obtain ⟨len, all⟩ := Ode.Value.each_inv i
    obtain ⟨ds, hd, rfl⟩ := elem_right (env := fun i => (v, .int (i : Int)) :: env) (fun i => variable_related R kv kl v i) vars pos h len all
    exact ⟨ds, hd, rfl, by simpa using len⟩
  · cases h

/-- Numbers that are written out. -/
theorem listed_right (R : Related K defs E env) {fuel : Nat} : ∀ {e : Expr} {s : SExpr} {vs : List Ode.Val}, listed defs K fuel e s = true → Ode.Values olds env s vs →
    ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ vs = ds.map .int ∧ ∀ l, e.toList = some l → l.length = ds.length := by
  intro e
  induction e with
  | nil =>
    intro s vs h i
    cases s <;> simp only [listed, Bool.false_eq_true] at h
    cases i.nil_inv
    exact ⟨[], Has.nil, rfl, fun l hl => by cases hl; rfl⟩
  | cons a r _ ih =>
    intro s vs h i
    cases s <;> simp only [listed, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨v, rest, rfl, hv, hr⟩ := i.cons_inv
    obtain ⟨d, rfl, hd⟩ := number_right R fuel h.1 hv
    obtain ⟨ds, hds, rfl, len⟩ := ih h.2 hr
    refine ⟨d :: ds, hd.cons hds, rfl, fun l hl => ?_⟩
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
    simp [len l' hl']
  | _ => intro s vs h; simp [listed] at h

/-! ## Bytes -/

theorem Is.letx {x : String} {e rest : SExpr} {v : Ode.Val} (h : Is olds env (.letx x e rest) v) : ∃ u, Is olds env e u ∧ Is olds ((x, u) :: env) rest v := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf
  · rename_i u hu; exact ⟨u, ⟨f, hu⟩, ⟨f, hf⟩⟩
  · cases hf

theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by cases o <;> simp_all

theorem ints_inj : ∀ {ds : List Int} {ns : List Nat}, ds.map Ode.Val.int = ns.map (fun (n : Nat) => Ode.Val.int n) → ds.map Val.int = ns.map fun (n : Nat) => Val.int n
  | [], [], _ => rfl
  | d :: ds, n :: ns, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    cases h1
    rw [List.map_cons, List.map_cons, ints_inj h2]

theorem hasAll_unsigned {w : Nat} : ∀ {vs : List Nat}, (∀ x ∈ vs, x < 256 ^ w) → (Kind.unsigned w).hasAll (vs.map fun (n : Nat) => .int n) = true
  | [], _ => by simp [Kind.hasAll]
  | v :: vs, h => by
    have small : (v : Int) < 256 ^ w := by
      have := Int.ofNat_lt.mpr (h v List.mem_cons_self)
      rw [Int.natCast_pow] at this; exact this
    simp only [List.map_cons, Kind.hasAll, unsigned_has (Int.natCast_nonneg v) small, Bool.true_and]
    exact hasAll_unsigned fun x hx => h x (by simp [hx])

end

/-- **Where `bytes` says yes, the bytes are those of the list that the other side has.** -/
theorem bytes_right {defs : List Definition} {olds : List Def} {fuel : Nat} : ∀ {depth : Nat} {K : Known} {E : Env} {env : List (String × Ode.Val)} {n w : Nat} {e : Expr} {s : SExpr} {l : List Nat},
    bytes defs olds fuel depth K n w e s = true → Related K defs E env → E.vars = [] → 0 < n → Is olds env s (.list (l.map fun (b : Nat) => .int b)) →
      ∃ ds : List Nat, Has defs E e (.list (ds.map fun (n : Nat) => .int n)) ∧ ds.length = n ∧ Stands l w ds
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [bytes] at h
  | depth + 1, K, E, env, n, w, e, s, l, h, R, vars, pos, i => by
    unfold bytes at h
    split at h
    · -- `le_bytes(w, …)`
      rename_i f m l'
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, _⟩, h⟩ := h
      obtain ⟨vs, hvs, hb⟩ := (Ode.Value.own_iff (by decide) (by decide)).mp i
      obtain ⟨x, _, rfl, hx, hr⟩ := hvs.cons_inv
      obtain ⟨y, _, rfl, hy, hr⟩ := hr.cons_inv
      cases hr.nil_inv
      cases (Is.num hx).1
      cases y with
      | list xs =>
        simp only [Ode.builtin, Int.toNat_natCast] at hb
        split at hb
        · obtain ⟨bs, hbs, e1⟩ := Option.map_eq_some_iff.mp hb
          cases e1
          obtain ⟨ds, rfl, stands⟩ := Stands.of_ints hbs
          have : ∃ ds' : List Int, Has defs E e (.list (ds'.map .int)) ∧ ds.map (fun (n : Nat) => Ode.Val.int n) = ds'.map .int ∧ ds'.length = n := by
            rcases Bool.or_eq_true_iff.mp h with h | h
            · exact made_right R vars pos h hy
            · split at h
              · rename_i items xs'
                simp only [Bool.and_eq_true] at h
                obtain ⟨g, hg⟩ := hy
                cases g with | zero => simp [Ode.evalSpec] at hg | succ g =>
                simp only [Ode.evalSpec] at hg
                obtain ⟨vs, hvs, e2⟩ := Option.map_eq_some_iff.mp hg
                cases e2
                obtain ⟨ds', hd, same, len⟩ := listed_right R h.2 ⟨g, hvs⟩
                obtain ⟨it, hit, hlen⟩ := any_some h.1
                exact ⟨ds', hd.list, same, by rw [← len it hit]; simpa using hlen⟩
              · cases h
          obtain ⟨ds', hd, same, len⟩ := this
          refine ⟨ds, by rw [← ints_inj same.symm]; exact hd, ?_, stands⟩
          have := congrArg List.length same
          simpa [len] using this
        · cases hb
      | _ => simp [Ode.builtin] at hb
    · -- a name that `where` gives
      rename_i x d rest
      split at h
      · rename_i k hf
        simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨kv, kl⟩, h⟩ := h
        have there := List.find?_some hf
        obtain ⟨e', he', hs⟩ := any_some there
        obtain ⟨u, hu, hr⟩ := i.letx
        obtain ⟨m, rfl, hm⟩ := number_right R fuel hs hu
        have named : ∀ vs, Has defs { E with vars := vs } (.here k) (.int m) := fun vs =>
          Has.here (e := e') (by rw [show ({ E with vars := vs } : Env).names = E.names from rfl, R.here]; exact he') (by
            have : ({ { E with vars := vs } with vars := [] } : Env) = E := by rw [← vars]
            rw [this]; exact hm)
        exact bytes_right h (let_related R kv kl x named) vars pos hr
      · cases h
    · -- a definition of one array
      rename_i f x
      split at h
      · rename_i k a
        split at h
        · rename_i d o j hd ho hj
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨⟨⟨⟨⟨own, ha⟩, hp⟩, hq⟩, hop⟩, hkind⟩, h⟩ := h
          obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp ha
          obtain ⟨j', l', ca, _, _, _, ht, _⟩ := Known.array_iff.mp hw'
          have same : j' = j := by rcases ca with ⟨rfl, o⟩ | ⟨rfl, o⟩ <;> simpa [Known.named?, o] using hj
          subst same
          obtain ⟨q, hq'⟩ := List.length_eq_one_iff.mp hp
          obtain ⟨p, hp'⟩ := List.length_eq_one_iff.mp hop
          rw [ht, hq'] at hkind
          split at hkind
          · rename_i m u q' e1 e2
            cases e1; cases e2
            cases Kind.same_eq hkind
            obtain ⟨vs, hvs, _, hbody⟩ := i.call own ho (ss := [.name x]) rfl
            cases hvs with | cons hx t =>
            cases t
            obtain ⟨bs, ns, there, hns, rest⟩ := R.array hw'
            cases hx.name.symm.trans there
            have small : (∀ x ∈ ns, x < 256 ^ w') ∧ ns.length = m := by
              have : E.params[j']? = some (.list (ns.map fun (n : Nat) => .int n)) ∨ E.old[j']? = some (.list (ns.map fun (n : Nat) => .int n)) := by
                rcases ca with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · obtain ⟨g, hg⟩ := hns
                  cases g with | zero => simp [eval] at hg | succ g => simp only [eval] at hg; exact .inl hg
                · exact .inr hns.old_inv
              obtain ⟨ns', same, lt, len⟩ := R.small ht _ this
              have same : ns = ns' := by
                have := Val.list.inj same
                exact (List.map_inj_right (fun a b h => Int.ofNat_inj.mp (Val.int.inj h))).mp this
              subst same
              exact ⟨lt, len m rfl⟩
            have inside : Related { takes := d.params, names := o.params.map fun p => (p, 0), here := d.names } defs { params := [.list (ns.map fun (n : Nat) => .int n)], names := d.names } (o.params.zip [.list bs]) := by
              rw [hq', hp']
              refine { array := ?_, var := ?_, lets := ?_, result := ?_, len := ?_, register := ?_, flag := ?_, last := ?_, here := rfl, small := ?_ }
              · intro e x w h
                obtain ⟨k, l, c, hx, _, _, ht, _⟩ := Known.array_iff.mp h
                simp only [List.map_cons, List.map_nil, List.lookup_cons, List.lookup_nil] at hx
                split at hx
                · rename_i ex
                  cases hx
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Kind.list.injEq, Kind.unsigned.injEq] at ht
                  obtain ⟨_, rfl⟩ := ht
                  rcases c with ⟨rfl, _⟩ | ⟨_, c⟩
                  · exact ⟨bs, ns, by simp [List.lookup_cons, ex], Has.param rfl, rest⟩
                  · cases c
                · cases hx
              · intro _ _ h; simp at h
              · intro _ _ _ h; simp at h
              · intro _ _ _ h; cases h
              · intro _ _ _ _ _ h; simp at h
              · intro x k w _ h
                cases k <;> simp at h
              · intro x k _ h
                cases k <;> simp at h
              · intro _ _ h; cases h
              · intro k l w h v hv
                cases k with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq, Kind.list.injEq, Kind.unsigned.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rcases hv with hv | hv
                  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
                    exact ⟨ns, hv.symm, small.1, fun m' h => by cases h; exact small.2⟩
                  · simp at hv
                | succ k => simp at h
            obtain ⟨ds, hds, len, stands⟩ := bytes_right h inside rfl pos hbody
            refine ⟨ds, Has.use hd (hns.cons Has.nil) (by rw [hq']; rfl) (fun x hx => ?_) (by rw [hq]; simp) hds, len, stands⟩
            rw [hq'] at hx
            simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hx
            subst hx
            simp [Kind.has, small.2, hasAll_unsigned small.1]
          · cases hkind
        · cases h
      · cases h
    · -- bytes that are made one by one
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ds, hd, same, len⟩ := made_right R vars pos h i
      refine ⟨l, by rw [← ints_inj same.symm]; exact hd, ?_, Stands.one l⟩
      have := congrArg List.length same
      simpa [len] using this

end Accord
