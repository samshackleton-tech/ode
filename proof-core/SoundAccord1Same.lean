import SoundAccord1
import Accord1Same
import SoundMade
import SoundSpec
/-!
# What a yes of `restates` means

A restated contract is about values of `Contract.lean`, where an array is its bytes, and a contract of Accord 1 about values
of `Accord1.lean`, where it is its elements. `Related` is what the names on the two sides have to do with each other.
-/
namespace Accord

open Ode (SExpr Def)

/-- Two lists of one length, whose members belong together one by one. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each R [] []
  | cons {a b as bs} (h : R a b) (t : Each R as bs) : Each R (a :: as) (b :: bs)

/-! ## Values of expressions, from the values of their parts -/

section
variable {defs : List Definition} {E : Env}

theorem Has.num (n : Nat) : Has defs E (.num n) (.int n) := ⟨1, rfl⟩
theorem Has.truth (b : Bool) : Has defs E (.truth b) (.bool b) := ⟨1, rfl⟩
theorem Has.param {k : Nat} {v : Val} (h : E.params[k]? = some v) : Has defs E (.param k) v := ⟨1, h⟩
theorem Has.old {k : Nat} {v : Val} (h : E.old[k]? = some v) : Has defs E (.old k) v := ⟨1, h⟩
theorem Has.var {k : Nat} {v : Val} (h : E.vars[k]? = some v) : Has defs E (.var k) v := ⟨1, h⟩
theorem Has.result {v : Val} (h : E.result = some v) : Has defs E .result v := ⟨1, h⟩
theorem Has.nil : Has defs E .nil (.list []) := ⟨1, rfl⟩

theorem Has.here {k : Nat} {e : Expr} {v : Val} (h : E.names[k]? = some e) (x : Has defs { E with vars := [] } e v) : Has defs E (.here k) v := by
  obtain ⟨n, hn⟩ := x
  exact ⟨n + 1, by simp only [eval, h]; exact hn⟩

/-- Two values that are there within some steps each are there within the same. -/
theorem Has.together {E' : Env} {a b : Expr} {x y : Val} (ha : Has defs E a x) (hb : Has defs E' b y) :
    ∃ n, eval defs n E a = some x ∧ eval defs n E' b = some y := by
  obtain ⟨n, hn⟩ := ha; obtain ⟨m, hm⟩ := hb
  exact ⟨max n m, eval_mono (Nat.le_max_left ..) hn, eval_mono (Nat.le_max_right ..) hm⟩

theorem Has.op {o : Op} {a b : Expr} {x y v : Val} (ha : Has defs E a x) (hb : Has defs E b y) (h : o.apply x y = some v) : Has defs E (.op o a b) v := by
  obtain ⟨n, hx, hy⟩ := ha.together hb
  refine ⟨n + 1, ?_⟩
  cases o
  case and => cases x <;> simp [Op.apply] at h
  case or => cases x <;> simp [Op.apply] at h
  all_goals simp only [eval, hx, hy]; exact h

theorem Has.cons {a r : Expr} {v : Val} {vs : List Val} (ha : Has defs E a v) (hr : Has defs E r (.list vs)) : Has defs E (.cons a r) (.list (v :: vs)) := by
  obtain ⟨n, hx, hy⟩ := ha.together hr
  exact ⟨n + 1, by simp only [eval, hx, hy]⟩

theorem Has.list {a : Expr} {v : Val} (h : Has defs E a v) : Has defs E (.list a) v := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, by simp only [eval]; exact hn⟩

theorem Has.len {a : Expr} {l : List Val} (h : Has defs E a (.list l)) : Has defs E (.len a) (.int l.length) := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, by simp only [eval, hn]⟩

theorem Has.index {a i : Expr} {l : List Val} {k v : Val} (ha : Has defs E a (.list l)) (hi : Has defs E i k) (h : element l k = some v) : Has defs E (.index a i) v := by
  obtain ⟨n, hx, hy⟩ := ha.together hi
  exact ⟨n + 1, by simp only [eval, hx, hy]; exact h⟩

theorem Has.ite {c a b : Expr} {t : Bool} {v : Val} (hc : Has defs E c (.bool t)) (h : Has defs E (if t then a else b) v) : Has defs E (.ite c a b) v := by
  obtain ⟨n, hx, hy⟩ := hc.together h
  cases t <;> exact ⟨n + 1, by simp only [eval, hx]; simpa using hy⟩

/-- A definition applied to values of its kinds, where what it requires is true. -/
theorem Has.use {k : Nat} {d : Definition} {args : Expr} {vs : List Val} {v : Val} (hd : defs[k]? = some d) (ha : Has defs E args (.list vs))
    (hl : d.params.length = vs.length) (hk : ∀ x ∈ d.params.zip vs, x.1.has x.2 = true)
    (hr : ∀ r ∈ d.requires, True' defs { params := vs, names := d.names } r) (h : Has defs { params := vs, names := d.names } d.body v) : Has defs E (.use k args) v := by
  have all : ∃ n, ∀ r ∈ d.requires, eval defs n { params := vs, names := d.names } r = some (.bool true) := by
    generalize d.requires = rs at hr
    induction rs with
    | nil => exact ⟨0, by simp⟩
    | cons r rs ih =>
      obtain ⟨n, hn⟩ := ih fun r m => hr r (List.mem_cons_of_mem _ m)
      obtain ⟨m, hm⟩ := hr r List.mem_cons_self
      refine ⟨max n m, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact eval_mono (Nat.le_max_right ..) hm
      · exact eval_mono (Nat.le_max_left ..) (hn x hx)
  obtain ⟨m, hm⟩ := all
  obtain ⟨n, hx, hy⟩ := ha.together h
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, hd, eval_mono (Nat.le_max_left n m) hx]
  rw [ite_eq_left]
  · exact eval_mono (Nat.le_max_left n m) hy
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, isTrue_iff]
    exact ⟨⟨hl, fun x hx => hk x hx⟩, fun r hr => eval_mono (Nat.le_max_right n m) (hm r hr)⟩

/-- The number that an expression of numbers alone is. -/
theorem Expr.const_has : ∀ {e : Expr} {n : Nat}, e.const = some n → Has defs E e (.int n)
  | .num _, _, h => by cases h; exact Has.num _
  | .op o a b, n, h => by
    cases o <;> simp only [Expr.const, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq] at h
    case add => obtain ⟨x, hx, y, hy, e⟩ := h; cases e; exact (Expr.const_has hx).op (Expr.const_has hy) (by simp [Op.apply])
    case mul => obtain ⟨x, hx, y, hy, e⟩ := h; cases e; exact (Expr.const_has hx).op (Expr.const_has hy) (by simp [Op.apply])
    case sub =>
      obtain ⟨x, hx, y, hy, e⟩ := h
      split at e <;> cases e
      exact (Expr.const_has hx).op (Expr.const_has hy) (by simp [Op.apply]; omega)
    case div =>
      obtain ⟨x, hx, y, hy, e⟩ := h
      split at e <;> cases e
      rename_i pos
      have pos : (0 : Int) < (y : Int) := by omega
      exact (Expr.const_has hx).op (Expr.const_has hy) (by simp only [Op.apply, pos, ite_true]; rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos)]; rfl)
    case mod =>
      obtain ⟨x, hx, y, hy, e⟩ := h
      split at e <;> cases e
      rename_i pos
      have pos : (0 : Int) < (y : Int) := by omega
      exact (Expr.const_has hx).op (Expr.const_has hy) (by simp only [Op.apply, pos, ite_true]; rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)]; rfl)
    case pow =>
      obtain ⟨x, hx, y, hy, e⟩ := h
      split at e <;> cases e
      exact (Expr.const_has hx).op (Expr.const_has hy) (by simp [Op.apply])
  | .truth _, _, h | .param _, _, h | .old _, _, h | .result, _, h | .var _, _, h | .here _, _, h | .not _, _, h | .neg _, _, h | .ite .., _, h
  | .through .., _, h | .len _, _, h | .index .., _, h | .part .., _, h | .list _, _, h | .record .., _, h | .use .., _, h | .nil, _, h | .cons .., _, h => by simp [Expr.const] at h

theorem Expr.toList_has : ∀ {args : Expr} {as : List Expr} {vs : List Val}, args.toList = some as → Each (fun a v => Has defs E a v) as vs →
    Has defs E args (.list vs)
  | .nil, _, _, h, f => by cases h; cases f; exact Has.nil
  | .cons a r, as, vs, h, f => by
    simp only [Expr.toList, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    cases f with | cons ha hr => exact ha.cons (Expr.toList_has hl hr)
  | .num _, _, _, h, _ | .truth _, _, _, h, _ | .param _, _, _, h, _ | .old _, _, _, h, _ | .result, _, _, h, _ | .var _, _, _, h, _ | .here _, _, _, h, _
  | .not _, _, _, h, _ | .neg _, _, _, h, _ | .op .., _, _, h, _ | .ite .., _, _, h, _ | .through .., _, _, h, _ | .len _, _, _, h, _ | .index .., _, _, h, _
  | .part .., _, _, h, _ | .list _, _, _, h, _ | .record .., _, _, h, _ | .use .., _, _, h, _ => by simp [Expr.toList] at h

/-! Where the parts have their values, the whole has its value: from one setting to another. -/

section
variable {E' : Env} {a a' b b' c c' : Expr} {v : Val}

/-- What `a` is in `E`, `a'` is in `E'`. -/
abbrev To (defs : List Definition) (E E' : Env) (a a' : Expr) : Prop := ∀ v, Has defs E a v → Has defs E' a' v

theorem To.not (h : To defs E E' a a') : To defs E E' (.not a) (.not a') := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn <;> cases hn
  obtain ⟨m, hm⟩ := h _ ⟨n, by assumption⟩
  exact ⟨m + 1, by simp only [eval, hm]⟩

theorem To.neg (h : To defs E E' a a') : To defs E E' (.neg a) (.neg a') := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn <;> cases hn
  obtain ⟨m, hm⟩ := h _ ⟨n, by assumption⟩
  exact ⟨m + 1, by simp only [eval, hm]⟩

theorem To.len (h : To defs E E' a a') : To defs E E' (.len a) (.len a') := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn <;> cases hn
  exact (h _ ⟨n, by assumption⟩).len

theorem To.index (ha : To defs E E' a a') (hb : To defs E E' b b') : To defs E E' (.index a b) (.index a' b') := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i l k hl hk; exact (ha _ ⟨n, hl⟩).index (hb _ ⟨n, hk⟩) hn
  · cases hn

theorem To.ite (hc : To defs E E' c c') (ha : To defs E E' a a') (hb : To defs E E' b b') : To defs E E' (.ite c a b) (.ite c' a' b') := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i ht; exact (hc _ ⟨n, ht⟩).ite (by simpa using ha _ ⟨n, hn⟩)
  · rename_i ht; exact (hc _ ⟨n, ht⟩).ite (by simpa using hb _ ⟨n, hn⟩)
  · cases hn

theorem To.op {o : Op} (ha : To defs E E' a a') (hb : To defs E E' b b') : To defs E E' (.op o a b) (.op o a' b') := by
  rintro v ⟨n, hn⟩
  cases n with | zero => simp [eval] at hn | succ n =>
  cases o
  case and =>
    simp only [eval] at hn
    unfold both at hn
    split at hn
    · rename_i hx; cases hn; obtain ⟨m, hm⟩ := ha _ ⟨n, hx⟩; exact ⟨m + 1, by simp only [eval, hm, both]⟩
    · rename_i hx _; cases hn; obtain ⟨m, hm⟩ := hb _ ⟨n, hx⟩; exact ⟨m + 1, by simp only [eval, hm]; unfold both; split <;> simp_all⟩
    · rename_i hx hy; cases hn; obtain ⟨m, h1, h2⟩ := (ha _ ⟨n, hx⟩).together (hb _ ⟨n, hy⟩); exact ⟨m + 1, by simp only [eval, h1, h2, both]⟩
    · cases hn
  case or =>
    simp only [eval] at hn
    unfold either at hn
    split at hn
    · rename_i hx; cases hn; obtain ⟨m, hm⟩ := ha _ ⟨n, hx⟩; exact ⟨m + 1, by simp only [eval, hm, either]⟩
    · rename_i hx _; cases hn; obtain ⟨m, hm⟩ := hb _ ⟨n, hx⟩; exact ⟨m + 1, by simp only [eval, hm]; unfold either; split <;> simp_all⟩
    · rename_i hx hy; cases hn; obtain ⟨m, h1, h2⟩ := (ha _ ⟨n, hx⟩).together (hb _ ⟨n, hy⟩); exact ⟨m + 1, by simp only [eval, h1, h2, either]⟩
    · cases hn
  all_goals
    simp only [eval] at hn
    split at hn
    · rename_i hx hy; exact (ha _ ⟨n, hx⟩).op (hb _ ⟨n, hy⟩) hn
    · cases hn
end

/-- **Putting the arguments in the places of the parameters** changes nothing: an expression is with them there what it is where
the parameters have their values. -/
theorem Expr.put_iff {as : List Expr} {vs : List Val} (f : Each (fun a v => Has defs E a v) as vs) {names : List Expr} :
    ∀ {b b' : Expr}, b.put as = some b' → To defs E { params := vs, names := names } b' b ∧ To defs { params := vs, names := names } E b b' := by
  intro b
  induction b with
  | num n => intro b' h; cases h; exact ⟨fun v x => x.unique (Has.num n) ▸ Has.num n, fun v x => x.unique (Has.num n) ▸ Has.num n⟩
  | truth t => intro b' h; cases h; exact ⟨fun v x => x.unique (Has.truth t) ▸ Has.truth t, fun v x => x.unique (Has.truth t) ▸ Has.truth t⟩
  | param k =>
    intro b' h
    obtain ⟨w, hw, same⟩ : ∃ w, vs[k]? = some w ∧ Has defs E b' w := by
      induction f generalizing k with
      | nil => simp [Expr.put] at h
      | cons ha _ ih =>
        cases k with
        | zero => simp [Expr.put] at h; subst h; exact ⟨_, rfl, ha⟩
        | succ k => simpa [Expr.put] using ih k (by simpa [Expr.put] using h)
    exact ⟨fun v x => x.unique same ▸ Has.param hw, fun v x => x.unique (Has.param hw) ▸ same⟩
  | not a ih =>
    intro b' h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(ih ha).1.not, (ih ha).2.not⟩
  | neg a ih =>
    intro b' h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(ih ha).1.neg, (ih ha).2.neg⟩
  | len a ih =>
    intro b' h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(ih ha).1.len, (ih ha).2.len⟩
  | index a i iha ihi =>
    intro b' h
    simp only [Expr.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, i', hi, e⟩ := h; cases e
    exact ⟨(iha ha).1.index (ihi hi).1, (iha ha).2.index (ihi hi).2⟩
  | ite c a b ihc iha ihb =>
    intro b' h
    simp only [Expr.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c', hc, a', ha, b'', hb, e⟩ := h; cases e
    exact ⟨(ihc hc).1.ite (iha ha).1 (ihb hb).1, (ihc hc).2.ite (iha ha).2 (ihb hb).2⟩
  | op o a b iha ihb =>
    intro b' h
    simp only [Expr.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, b'', hb, e⟩ := h; cases e
    exact ⟨(iha ha).1.op (ihb hb).1, (iha ha).2.op (ihb hb).2⟩
  | _ => intro b' h; simp [Expr.put] at h

end

/-! ## Values of the restated contract, taken apart -/

section
variable {olds : List Def} {env : List (String × Ode.Val)}

abbrev Is (olds : List Def) (env : List (String × Ode.Val)) (s : SExpr) (v : Ode.Val) : Prop := Ode.Value olds env s v

theorem Is.name {x : String} {v : Ode.Val} (h : Is olds env (.name x) v) : env.lookup x = some v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [Ode.evalSpec] at hn | succ n => simpa [Ode.evalSpec] using hn


theorem Is.num {n : Int} {v : Ode.Val} (h : Is olds env (.num n) v) : v = .int n ∧ 0 ≤ n := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf <;> cases hf
  exact ⟨rfl, by assumption⟩

theorem Is.bin {o : String} {a b : SExpr} {v : Ode.Val} (h : Is olds env (.bin o a b) v) : ∃ x y, Is olds env a x ∧ Is olds env b y ∧ Ode.binop o x y = some v := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf
  · rename_i x y hx hy; exact ⟨x, y, ⟨f, hx⟩, ⟨f, hy⟩, hf⟩
  · cases hf

theorem Is.index {a i : SExpr} {v : Ode.Val} (h : Is olds env (.index a i) v) :
    ∃ l k, Is olds env a (.list l) ∧ Is olds env i (.int k) ∧ 0 ≤ k ∧ l[k.toNat]? = some v := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf
  · rename_i l k hx hy
    split at hf
    · exact ⟨l, k, ⟨f, hx⟩, ⟨f, hy⟩, by assumption, hf⟩
    · cases hf
  · cases hf

/-- A word that is read from bytes. -/
theorem Is.view {f : String} {a i : SExpr} {v : Ode.Val} (own : Ode.own.contains f = true) (w : Ode.viewWidth f ≠ 0) (h : Is olds env (.call f (.cons a (.cons i .nil))) v) :
    ∃ l k d, Is olds env a (.list l) ∧ Is olds env i (.int k) ∧ 0 ≤ k ∧ Ode.digits l (Ode.viewWidth f) k.toNat = some d ∧ v = .int d := by
  have nl : (f == "len") = false := by
    cases e : f == "len" with | false => rfl | true => rw [eq_of_beq e] at own; revert own; decide
  obtain ⟨vs, hvs, hb⟩ := (Ode.Value.own_iff own nl).mp h
  obtain ⟨x, _, rfl, hx, h⟩ := hvs.cons_inv
  obtain ⟨y, _, rfl, hy, h⟩ := h.cons_inv
  cases h.nil_inv
  cases x <;> cases y <;> simp only [Ode.builtin, reduceCtorEq] at hb
  · split at hb
    · rename_i c
      simp only [Bool.and_eq_true] at c
      have : f = "le_bytes" := by simpa using c.1
      subst this; exact absurd (by decide) w
    · cases hb
  · rename_i l k
    split at hb
    · cases hb
    · rename_i c
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ⟨l, k, d, hx, hy, by omega, hd, rfl⟩

theorem digits_fit : ∀ {w o : Nat} {l : List Ode.Val} {d : Int}, Ode.digits l w o = some d → 0 < w → o + w ≤ l.length
  | 0, _, _, _, _, h => absurd h (by omega)
  | w + 1, o, l, d, h, _ => by
    simp only [Ode.digits] at h
    split at h
    · rename_i x more hx hm
      have := (List.getElem?_eq_some_iff.mp hx).1
      cases w with
      | zero => omega
      | succ w => have := digits_fit hm (by omega); omega
    · cases h
end

theorem Kind.same_eq : ∀ {a b : Kind}, a.same b = true → a = b
  | .int, b, h => by cases b <;> simp_all [Kind.same]
  | .bool, b, h => by cases b <;> simp_all [Kind.same]
  | .unsigned _, b, h => by cases b <;> simp_all [Kind.same]
  | .signed _, b, h => by cases b <;> simp_all [Kind.same]
  | .record _, b, h => by cases b <;> simp_all [Kind.same]
  | .list n k, b, h => by
    cases b <;> simp only [Kind.same, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, Kind.same_eq h.2]

/-! ## What the names have to do with each other -/

/-- A number without a sign. -/
theorem Kind.number {w : Nat} {v : Val} (h : (Kind.unsigned w).has v = true) : ∃ n : Nat, v = .int n ∧ n < 256 ^ w := by
  cases v with
  | int n =>
    unfold Kind.has at h
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (of_decide_eq_true h0)
    exact ⟨n, rfl, Int.ofNat_lt.mp (by rw [Int.natCast_pow]; exact of_decide_eq_true h1)⟩
  | _ => unfold Kind.has at h; cases h

/-- And one with a sign. -/
theorem Kind.signed_number {w : Nat} {v : Val} (h : (Kind.signed w).has v = true) : ∃ n : Int, v = .int n := by
  cases v <;> first | exact ⟨_, rfl⟩ | (unfold Kind.has at h; cases h)

/-- An array of numbers without a sign is a list of numbers of so many bytes. -/
theorem Kind.numbers {l : Option Nat} {w : Nat} {v : Val} (h : (Kind.list l (.unsigned w)).has v = true) :
    ∃ vs : List Nat, v = .list (vs.map fun (n : Nat) => .int n) ∧ (∀ x ∈ vs, x < 256 ^ w) ∧ ∀ m, l = some m → vs.length = m := by
  have all : ∀ {vs : List Val}, (Kind.unsigned w).hasAll vs = true → ∃ ns : List Nat, vs = ns.map (fun (n : Nat) => .int n) ∧ ∀ x ∈ ns, x < 256 ^ w := by
    intro vs
    induction vs with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons v vs ih =>
      intro h
      unfold Kind.hasAll at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ns, rfl, small⟩ := ih h2
      obtain ⟨n, rfl, lt⟩ := Kind.number h1
      exact ⟨n :: ns, rfl, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact lt; exact small x hx⟩
  cases v with
  | list vs =>
    cases l with
    | none => unfold Kind.has at h; obtain ⟨ns, rfl, small⟩ := all h; exact ⟨ns, rfl, small, by simp⟩
    | some n =>
      unfold Kind.has at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ns, rfl, small⟩ := all h2
      exact ⟨ns, rfl, small, fun m e => by cases e; simpa using eq_of_beq h1⟩
  | _ => cases l <;> (unfold Kind.has at h; cases h)

/-- And an array of numbers that may have a sign is a list of numbers, each of that kind. -/
theorem Kind.ints {l : Option Nat} {el : Kind} {v : Val} (num : ∀ {v}, el.has v = true → ∃ n : Int, v = .int n) (h : (Kind.list l el).has v = true) :
    ∃ xs : List Int, v = .list (xs.map .int) ∧ (∀ x ∈ xs, el.has (.int x) = true) ∧ ∀ m, l = some m → xs.length = m := by
  have all : ∀ {vs : List Val}, el.hasAll vs = true → ∃ xs : List Int, vs = xs.map .int ∧ ∀ x ∈ xs, el.has (.int x) = true := by
    intro vs
    induction vs with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons v vs ih =>
      intro h
      unfold Kind.hasAll at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨xs, rfl, each⟩ := ih h2
      obtain ⟨n, rfl⟩ := num h1
      exact ⟨n :: xs, rfl, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact h1; exact each x hx⟩
  cases v with
  | list vs =>
    cases l with
    | none => unfold Kind.has at h; obtain ⟨xs, rfl, each⟩ := all h; exact ⟨xs, rfl, each, by simp⟩
    | some n =>
      unfold Kind.has at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨xs, rfl, each⟩ := all h2
      exact ⟨xs, rfl, each, fun m e => by cases e; simpa using eq_of_beq h1⟩
  | _ => cases l <;> (unfold Kind.has at h; cases h)

theorem Kind.truth {v : Val} (h : Kind.bool.has v = true) : ∃ b, v = .bool b := by
  cases v <;> first | exact ⟨_, rfl⟩ | (unfold Kind.has at h; cases h)

open Same in
/-- What a name stands for: `v` is its value in the restated contract. The bytes of an element are it, or where it is below 0, 256^w more. -/
def _root_.Accord.Same.Means.Stands (defs : List Definition) (E : Env) : Means → Ode.Val → Prop
  | .array e w, v => ∃ (bs : List Ode.Val) (xs : List Int), v = .list bs ∧ 0 < w ∧ Has defs E e (.list (xs.map .int)) ∧ bs.length = w * xs.length ∧
      ∀ i (h : i < xs.length), Ode.digits bs w (w * i) = some (xs[i] % ((256 ^ w : Nat) : Int))
  | .words e n w, v => ∃ ds : List Nat, v = .list (ds.map fun (d : Nat) => .int d) ∧ Has defs E e (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = n ∧ ∀ d ∈ ds, d < 256 ^ w
  | .value e c, v => ∃ n : Int, v = .int n ∧ Has defs E e (.int (n - c))
  | .low e w, v => ∃ n : Nat, v = .int n ∧ Has defs E e (.int (n % 256 ^ w : Nat))
  | .signed e w, v => ∃ n : Nat, v = .int n ∧ Has defs E e (.int (signedOf w (n % 256 ^ w)))
  | .flag e, v => ∃ n : Nat, v = .int n ∧ n % 256 ≤ 1 ∧ Has defs E e (.bool (decide (n % 256 = 1)))
  | .bit e, v => ∃ b : Bool, v = .int (if b then 1 else 0) ∧ Has defs E e (.bool b)
  | .other, _ => True

open Same in
/-- The names of the restated contract (`env`) and those of Accord 1 (`E`) stand for the same things, and all that `K` says is so. -/
structure Related (K : Known) (defs : List Definition) (E : Env) (env : List (String × Ode.Val)) : Prop where
  names : ∀ {x m}, K.names.lookup x = some m → ∃ v, env.lookup x = some v ∧ m.Stands defs E v
  here : E.names = K.here
  vars : E.vars.length = K.vars
  kinds : ∀ {k : Nat} {κ : Kind} {v : Val}, K.takes[k]? = some κ → E.params[k]? = some v ∨ E.old[k]? = some v → κ.has v = true
  there : ∀ {k : Nat} {κ : Kind}, K.takes[k]? = some κ → (∃ v, E.params[k]? = some v) ∧ (K.old = true → ∃ v, E.old[k]? = some v)
  result : ∀ {κ : Kind}, K.returns = some κ → ∃ v, E.result = some v ∧ κ.has v = true
  given : ∀ {e : Expr}, e ∈ K.given → e.fixed K.vars = true ∧ Has defs E e (.bool true)
  hereArr : ∀ {k n w}, (k, n, w) ∈ K.hereArr → ∃ ds : List Nat, Has defs E (.here k) (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = n ∧ ∀ d ∈ ds, d < 256 ^ w

open Same
section
variable {defs : List Definition} {K : Known} {E : Env} {olds : List Def} {env : List (String × Ode.Val)}

/-- An element of an array is a number of its kind. -/
theorem Related.small (R : Related K defs E env) {k : Nat} {l : Option Nat} {w : Nat} (h : K.takes[k]? = some (Kind.list l (.unsigned w))) (v : Val) (hv : E.params[k]? = some v ∨ E.old[k]? = some v) :
    ∃ vs : List Nat, v = .list (vs.map fun (n : Nat) => .int n) ∧ (∀ x ∈ vs, x < 256 ^ w) ∧ ∀ m, l = some m → vs.length = m := Kind.numbers (R.kinds h hv)

theorem Has.param_inv {k : Nat} {v : Val} (h : Has defs E (.param k) v) : E.params[k]? = some v := by
  obtain ⟨n, hn⟩ := h; cases n with | zero => simp [eval] at hn | succ n => simpa only [eval] using hn
theorem Has.old_inv {k : Nat} {v : Val} (h : Has defs E (.old k) v) : E.old[k]? = some v := by
  obtain ⟨n, hn⟩ := h; cases n with | zero => simp [eval] at hn | succ n => simpa only [eval] using hn
theorem Has.result_inv {v : Val} (h : Has defs E .result v) : E.result = some v := by
  obtain ⟨n, hn⟩ := h; cases n with | zero => simp [eval] at hn | succ n => simpa only [eval] using hn
theorem Has.var_inv {k : Nat} {v : Val} (h : Has defs E (.var k) v) : E.vars[k]? = some v := by
  obtain ⟨n, hn⟩ := h; cases n with | zero => simp [eval] at hn | succ n => simpa only [eval] using hn

/-- Another setting, which has all but the variables in common with this one, and of those the first `n`. -/
structure Alike (n : Nat) (E E' : Env) : Prop where
  params : E'.params = E.params
  old : E'.old = E.old
  result : E'.result = E.result
  names : E'.names = E.names
  vars : ∀ k, k < n → E'.vars[k]? = E.vars[k]?

theorem Alike.more (E : Env) (v : Val) : Alike E.vars.length E { E with vars := E.vars ++ [v] } :=
  ⟨rfl, rfl, rfl, rfl, fun k h => by simp [List.getElem?_append_left h]⟩
theorem Alike.none (E : Env) (vs : List Val) : Alike 0 E { E with vars := vs } := ⟨rfl, rfl, rfl, rfl, fun k h => by omega⟩
theorem Alike.back {n : Nat} {E E' : Env} (A : Alike n E E') : Alike n E' E := ⟨A.params.symm, A.old.symm, A.result.symm, A.names.symm, fun k h => (A.vars k h).symm⟩

/-- An expression that speaks of no other variable has the same value there. -/
theorem Alike.eval {m : Nat} {E E' : Env} (A : Alike m E E') : ∀ (n : Nat) {e : Expr}, e.fixed m = true → Accord.eval defs n E' e = Accord.eval defs n E e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    have ih := fun {e : Expr} => A.eval n (e := e)
    have closed : ({ E' with vars := [] } : Env) = { E with vars := [] } := by
      obtain ⟨_, _, _, _, _⟩ := E; obtain ⟨_, _, _, _, _⟩ := E'; obtain ⟨rfl, rfl, rfl, rfl, _⟩ := A; rfl
    cases e <;> simp only [Expr.fixed, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    case num | truth | nil => simp only [Accord.eval]
    case param => simp only [Accord.eval, A.params]
    case old => simp only [Accord.eval, A.old]
    case result => simp only [Accord.eval, A.result]
    case var k => simp only [Accord.eval, A.vars k h]
    case here k => simp only [Accord.eval]; rw [closed, A.names]
    case op o a b => cases o <;> simp only [Accord.eval, ih h.1, ih h.2]
    case index | cons => simp only [Accord.eval, ih h.1, ih h.2]
    case ite => simp only [Accord.eval, ih h.1.1, ih h.1.2, ih h.2]
    all_goals simp only [Accord.eval, ih h]

theorem Alike.to {m : Nat} {E E' : Env} (A : Alike m E E') {e : Expr} (h : e.fixed m = true) : To defs E E' e e := fun _ ⟨n, hn⟩ => ⟨n, by rw [A.eval n h]; exact hn⟩

theorem Alike.stands {n : Nat} {E E' : Env} (A : Alike n E E') {m : Means} (h : m.fixed n = true) {v : Ode.Val} (s : m.Stands defs E v) : m.Stands defs E' v := by
  cases m with
  | array e w => obtain ⟨bs, vs, rfl, w0, has, rest⟩ := s; exact ⟨bs, vs, rfl, w0, A.to h _ has, rest⟩
  | words e m w => obtain ⟨ds, rfl, has, rest⟩ := s; exact ⟨ds, rfl, A.to h _ has, rest⟩
  | value e c => obtain ⟨n, rfl, has⟩ := s; exact ⟨n, rfl, A.to h _ has⟩
  | low e w => obtain ⟨n, rfl, has⟩ := s; exact ⟨n, rfl, A.to h _ has⟩
  | signed e w => obtain ⟨n, rfl, has⟩ := s; exact ⟨n, rfl, A.to h _ has⟩
  | flag e => obtain ⟨n, rfl, le, has⟩ := s; exact ⟨n, rfl, le, A.to h _ has⟩
  | bit e => obtain ⟨b, rfl, has⟩ := s; exact ⟨b, rfl, A.to h _ has⟩
  | other => trivial

theorem lookup_map {α β : Type} {f : α → β} {x : String} : ∀ {l : List (String × α)}, (l.map fun (y, m) => (y, f m)).lookup x = (l.lookup x).map f
  | [] => rfl
  | (y, m) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all [lookup_map (l := l)]

/-- What is known of an expression that `where` gives. -/
theorem Related.closed (R : Related K defs E env) : Related K.closed defs { E with vars := [] } env where
  names := fun {x m} h => by
    have h : (K.names.map fun (x, m) => (x, if m.fixed 0 then m else .other)).lookup x = some m := h
    rw [lookup_map (f := fun m : Means => if m.fixed 0 then m else .other)] at h
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, there, s⟩ := R.names hm
    refine ⟨v, there, ?_⟩
    split
    · exact (Alike.none E []).stands (by assumption) s
    · trivial
  here := R.here
  vars := rfl
  kinds := R.kinds
  there := R.there
  result := R.result
  given := fun {e} h => by
    obtain ⟨h, f⟩ := List.mem_filter.mp h
    exact ⟨f, (Alike.none E []).to f _ (R.given h).2⟩
  hereArr := fun h => by
    obtain ⟨ds, hd, rest⟩ := R.hereArr h
    exact ⟨ds, (Alike.none E []).to rfl _ hd, rest⟩

/-- And where these are true too. -/
theorem Related.and (R : Related K defs E env) {more : List Expr} (h : ∀ e ∈ more, e.fixed K.vars = true → Has defs E e (.bool true)) : Related (K.and more) defs E env where
  names := R.names
  here := R.here
  vars := R.vars
  kinds := R.kinds
  there := R.there
  result := R.result
  given := fun {e} m => by
    rcases List.mem_append.mp m with m | m
    · obtain ⟨m, f⟩ := List.mem_filter.mp m; exact ⟨f, h e m f⟩
    · exact R.given m
  hereArr := R.hereArr

/-- With other names, and the same of all the rest. -/
theorem Related.rename (R : Related K defs E env) {ns : List (String × Means)} {env' : List (String × Ode.Val)} (h : ∀ {x m}, ns.lookup x = some m → ∃ v, env'.lookup x = some v ∧ m.Stands defs E v) :
    Related { K with names := ns } defs E env' := ⟨h, R.here, R.vars, R.kinds, R.there, R.result, R.given, R.hereArr⟩

/-- And with one variable more. -/
theorem Related.var (R : Related K defs E env) (x : Val) {ns : List (String × Means)} {env' : List (String × Ode.Val)}
    (h : ∀ {y m}, ns.lookup y = some m → ∃ v, env'.lookup y = some v ∧ m.Stands defs { E with vars := E.vars ++ [x] } v) :
    Related { K with names := ns, vars := K.vars + 1 } defs { E with vars := E.vars ++ [x] } env' where
  names := h
  here := R.here
  vars := by simp [R.vars]
  kinds := R.kinds
  there := R.there
  result := R.result
  given := fun {e} h => by
    obtain ⟨f, has⟩ := R.given h
    refine ⟨fixed_more (Nat.le_succ _) f, ?_⟩
    have A := Alike.more E x
    rw [R.vars] at A
    exact A.to f _ has
  hereArr := fun h => by
    obtain ⟨ds, hd, rest⟩ := R.hereArr h
    exact ⟨ds, (Alike.none E _).to rfl _ hd, rest⟩
where
  fixed_more {a b : Nat} (le : a ≤ b) : ∀ {e : Expr}, e.fixed a = true → e.fixed b = true := by
    intro e
    induction e <;> intro h <;> simp_all [Expr.fixed]
    omega

/-- With one name more, or with another meaning for a name. -/
theorem Related.name (R : Related K defs E env) {x : String} {m : Means} {v : Ode.Val} {env' : List (String × Ode.Val)} (there : env'.lookup x = some v) (s : m.Stands defs E v)
    (rest : ∀ y u, (y == x) = false → env.lookup y = some u → env'.lookup y = some u) : Related { K with names := (x, m) :: K.names } defs E env' :=
  R.rename fun {y m'} h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases eq_of_beq e; exact ⟨v, there, s⟩
    · rename_i e; obtain ⟨u, hu, su⟩ := R.names h; exact ⟨u, rest y u e hu, su⟩

/-- With one name more AND one `hereArr` entry more. -/
theorem Related.hereName (R : Related K defs E env) {x : String} {m : Means} {v : Ode.Val} {env' : List (String × Ode.Val)} {k n w : Nat}
    (there : env'.lookup x = some v) (s : m.Stands defs E v)
    (ha : ∃ ds : List Nat, Has defs E (.here k) (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = n ∧ ∀ d ∈ ds, d < 256 ^ w)
    (rest : ∀ y u, (y == x) = false → env.lookup y = some u → env'.lookup y = some u) :
    Related { K with names := (x, m) :: K.names, hereArr := (k, n, w) :: K.hereArr } defs E env' where
  names := (R.name there s rest).names
  here := R.here
  vars := R.vars
  kinds := R.kinds
  there := R.there
  result := R.result
  given := R.given
  hereArr := fun {k' n' w'} hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ha
    · exact R.hereArr hm

/-! ## Numbers -/

/-- What a rule has to do: the value on the one side is a number, and the other side has it too. -/
def Right (defs : List Definition) (E : Env) (olds : List Def) (env : List (String × Ode.Val)) (same : Expr → SExpr → Bool) : Prop :=
  ∀ {e s v}, same e s = true → Is olds env s v → ∃ n : Int, v = .int n ∧ Has defs E e (.int n)

/-- And one that says how much more the one number is. -/
def Shift (defs : List Definition) (E : Env) (olds : List Def) (env : List (String × Ode.Val)) (off : Expr → SExpr → Option Int) : Prop :=
  ∀ {e s c v}, off e s = some c → Is olds env s v → ∃ n : Int, v = .int n ∧ Has defs E e (.int (n - c))

theorem Shift.same {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) : Right defs E olds env fun e s => off e s == some 0 := by
  intro e s v h i
  obtain ⟨n, rfl, hn⟩ := O (eq_of_beq h) i
  exact ⟨n, rfl, by rwa [Int.sub_zero] at hn⟩

theorem Has.neg {a : Expr} {n : Int} (h : Has defs E a (.int n)) : Has defs E (.neg a) (.int (-n)) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g + 1, by simp only [eval, hg]⟩

theorem Expr.whole_has : ∀ {e : Expr} {n : Int}, e.whole = some n → Has defs E e (.int n) := by
  intro e
  fun_induction Expr.whole e with
  | case1 a ih =>
    intro n h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (ih hm).neg
  | case2 e =>
    intro n h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Expr.const_has hm

/-! ## Sums -/

theorem Each.split {α β : Type} {R : α → β → Prop} : ∀ {as as' : List α} {bs : List β}, Each R (as ++ as') bs → ∃ cs ds, bs = cs ++ ds ∧ Each R as cs ∧ Each R as' ds
  | [], _, bs, h => ⟨[], bs, rfl, .nil, h⟩
  | a :: as, as', _, .cons h t => by
    obtain ⟨cs, ds, rfl, h1, h2⟩ := t.split (as := as)
    exact ⟨_ :: cs, ds, rfl, .cons h h1, h2⟩

theorem Each.append {α β : Type} {R : α → β → Prop} : ∀ {as as' : List α} {bs bs' : List β}, Each R as bs → Each R as' bs' → Each R (as ++ as') (bs ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h' => .cons h (t.append h')

theorem Each.len {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Each R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [t.len]

/-- What the parts of a sum come to. -/
def total {α : Type} : List (Int × α) → List Int → Int
  | (k, _) :: l, n :: ns => k * n + total l ns
  | _, _ => 0

theorem total_append {α : Type} {l' : List (Int × α)} {ns' : List Int} : ∀ {l : List (Int × α)} {ns : List Int}, l.length = ns.length → total (l ++ l') (ns ++ ns') = total l ns + total l' ns'
  | [], [], _ => by simp [total]
  | (k, x) :: l, n :: ns, h => by
    simp only [List.cons_append, total, total_append (l := l) (ns := ns) (by simpa using h)]; omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem total_times {α : Type} {k : Int} : ∀ {l : List (Int × α)} {ns : List Int}, total (l.map fun (j, x) => (k * j, x)) ns = k * total l ns
  | [], _ => by simp [total]
  | _ :: _, [] => by simp [total]
  | (j, x) :: l, n :: ns => by simp only [List.map_cons, total, total_times (l := l), Int.mul_add, Int.mul_assoc]

theorem binop_mod {a b : Int} {v : Ode.Val} (h : Ode.binop "%" (.int a) (.int b) = some v) : 0 < b ∧ v = .int (a % b) := by
  simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at h
  split at h <;> cases h
  exact ⟨by assumption, rfl⟩

/-- A number with a sign, moved up by half of how many there are, is that many more. -/
theorem signed_up {w n : Nat} {h : Int} (e : ((256 ^ w : Nat) : Int) = 2 * h) : ((n : Int) + h) % ((256 ^ w : Nat) : Int) - h = signedOf w (n % 256 ^ w) := by
  have pos : 0 < 256 ^ w := Nat.pos_of_ne_zero (by simp)
  have lt := Nat.mod_lt n pos
  have parts := Nat.div_add_mod n (256 ^ w)
  have pow : (256 : Int) ^ w = ((256 ^ w : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  unfold signedOf
  rw [pow]
  generalize hM : 256 ^ w = M at *
  generalize n % M = r at *
  generalize hq : n / M = q at *
  have up : (n : Int) + h = (r + h) + (M : Int) * q := by rw [← parts]; push_cast; omega
  rw [up, Int.add_mul_emod_self_left]
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · rw [show (r : Int) + h = (r + h - M) + M * 1 by omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- The sum of two numbers in a register is what is left of it by 2**64. -/
theorem binop_wrap {n : Nat} {h : Int} {v : Ode.Val} (e : Ode.binop "+64" (.int n) (.int h) = some v) : v = .int (((n : Int) + h) % ((256 ^ 8 : Nat) : Int)) := by
  simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
  split at e <;> cases e
  rename_i c
  obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le c.2
  rfl

theorem low_right (R : Related K defs E env) : Shift defs E olds env (low K) := by
  intro e s c v h i
  unfold low at h
  split at h
  · obtain ⟨y, z, hy, hz, hv⟩ := i.bin
    cases hz.num.1
    split at h
    · rename_i hx
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := c
      obtain ⟨_, there, n, rfl, hn⟩ := R.names hx
      cases hy.name.symm.trans there
      obtain ⟨_, rfl⟩ := binop_mod hv
      exact ⟨_, rfl, by rw [Int.sub_zero]; exact hn⟩
    · rename_i hx
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨⟨rfl, rfl⟩, two⟩, rfl⟩ := c
      obtain ⟨_, there, n, rfl, hn⟩ := R.names hx
      cases hy.name.symm.trans there
      cases binop_wrap hv
      exact ⟨_, rfl, by rw [signed_up two]; exact hn⟩
    · cases h
  · obtain ⟨y, z, hy, hz, hv⟩ := i.bin
    cases hz.num.1
    split at h
    · rename_i hx
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, w8⟩, rfl⟩, two⟩, rfl⟩ := c
      obtain ⟨y, z, hy, hz, hu⟩ := hy.bin
      cases hz.num.1
      obtain ⟨_, there, n, rfl, hn⟩ := R.names hx
      cases hy.name.symm.trans there
      cases binop_wrap hu
      obtain ⟨_, rfl⟩ := binop_mod hv
      exact ⟨_, rfl, by rw [Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 256 (of_decide_eq_true w8))), signed_up two]; exact hn⟩
    · cases h
  · cases h

/-- What is below 0 or not, divided by a number above 0 and moved by a multiple of that. -/
theorem div_up {n c m : Int} (pos : 0 < m) (h : c % m = 0) : n / m - c / m = (n - c).fdiv m ∧ (n % m) = (n - c).fmod m := by
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos), Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos), Int.mul_ediv_cancel_left _ (by omega),
    show n - m * k = n + m * (-k) by rw [Int.mul_neg]; omega, Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left]
  exact ⟨by omega, rfl⟩

theorem apply_div {a b : Nat} (h : 0 < b) : Op.div.apply (.int a) (.int b) = some (.int ((a / b : Nat) : Int)) := by
  have p : (0 : Int) < (b : Int) := by exact_mod_cast h
  simp only [Op.apply, p, ite_true]; rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt p)]; rfl

theorem literal_num {s : SExpr} {n : Int} (h : literal s = some n) : s = .num n := by
  unfold literal at h; split at h <;> cases h; rfl

/-- Flattening nested `+32` preserves the value modulo `2^32`. -/
theorem sum32_right : ∀ {s : SExpr} {n : Int}, Is olds env s (.int n) → 0 ≤ n →
    ∃ m : Int, 0 ≤ m ∧ Is olds env (sum32 s) (.int m) ∧ n % (word32 : Int) = m % (word32 : Int)
  | s, n, i, hn => by
    cases s with
    | bin o a b =>
      unfold sum32
      split
      · rename_i ho; cases eq_of_beq ho
        obtain ⟨x, y, hx, hy, e⟩ := i.bin
        cases x <;> cases y <;> simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at e
        split at e <;> cases e
        rename_i a' b' ab
        obtain ⟨ma, ma0, hma, ea⟩ := sum32_right hx ab.1
        obtain ⟨mb, mb0, hmb, eb⟩ := sum32_right hy ab.2
        refine ⟨ma + mb, by omega, Ode.Value.bin hma hmb rfl, ?_⟩
        have wd : (word32 : Int) = (Ode.W32 : Int) := rfl
        rw [wd] at ea eb ⊢
        have ha : (a'.toNat : Int) = a' := Int.toNat_of_nonneg ab.1
        have hb : (b'.toNat : Int) = b' := Int.toNat_of_nonneg ab.2
        rw [Int.natCast_emod, Int.natCast_add, ha, hb, Int.emod_emod, Int.add_emod, ea, eb, ← Int.add_emod]
      · exact ⟨n, hn, i, rfl⟩
    | _ => exact ⟨n, hn, i, rfl⟩

/-- Where that is an operation, its value is what the operation makes of the values of its sides. -/
theorem parted_right {s a b : SExpr} {p : Op} {v : Ode.Val} (h : parted s = some (p, a, b)) (i : Is olds env s v) :
    ∃ x y, Is olds env a x ∧ Is olds env b y ∧ ∀ n m : Int, x = .int n → y = .int m → ∃ r : Int, v = .int r ∧ p.apply (.int n) (.int m) = some (.int r) := by
  unfold parted at h
  split at h
  · obtain ⟨x, y, hx, hy, e⟩ := i.bin
    have above {m f : Int} (e : (if 0 < m then some (Ode.Val.int f) else none) = some v) : 0 < m ∧ v = .int f := by split at e <;> cases e; exact ⟨by assumption, rfl⟩
    repeat' split at h
    · rename_i ho; cases eq_of_beq ho; cases h
      refine ⟨x, y, hx, hy, fun n m e1 e2 => ?_⟩; subst e1; subst e2
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at e
      exact ⟨_, e.symm, rfl⟩
    · rename_i ho; cases eq_of_beq ho; cases h
      refine ⟨x, y, hx, hy, fun n m e1 e2 => ?_⟩; subst e1; subst e2
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
      obtain ⟨m0, rfl⟩ := above e
      exact ⟨_, rfl, by simp only [Op.apply, m0, ite_true]; rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt m0)]⟩
    · rename_i ho; cases eq_of_beq ho; cases h
      refine ⟨x, y, hx, hy, fun n m e1 e2 => ?_⟩; subst e1; subst e2
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
      obtain ⟨m0, rfl⟩ := above e
      exact ⟨_, rfl, by simp only [Op.apply, m0, ite_true]; rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt m0)]⟩
    iterate 3
      · rename_i ho; cases eq_of_beq ho; cases h
        refine ⟨x, y, hx, hy, fun n m e1 e2 => ?_⟩; subst e1; subst e2
        simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
        split at e <;> cases e
        rename_i both
        exact ⟨_, rfl, by simp only [Op.apply, both, and_self, ite_true]⟩
    · rename_i ho; cases eq_of_beq ho; cases h
      cases x <;> cases y <;> simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] at e
      split at e <;> cases e
      rename_i a' b' ab
      obtain ⟨ma, ma0, hma, ea⟩ := sum32_right hx ab.1
      obtain ⟨mb, mb0, hmb, eb⟩ := sum32_right hy ab.2
      refine ⟨.int (ma + mb), .int (word32 : Int), Ode.Value.bin hma hmb rfl, Ode.Value.num (by decide), fun n m e1 e2 => ?_⟩
      cases e1; cases e2
      have wd : (word32 : Int) = (Ode.W32 : Int) := rfl
      have ha : (a'.toNat : Int) = a' := Int.toNat_of_nonneg ab.1
      have hb : (b'.toNat : Int) = b' := Int.toNat_of_nonneg ab.2
      have hmod : (((a'.toNat + b'.toNat) % Ode.W32 : Nat) : Int) = (ma + mb) % (word32 : Int) := by
        rw [wd] at ea eb ⊢
        rw [Int.natCast_emod, Int.natCast_add, ha, hb, Int.add_emod, ea, eb, ← Int.add_emod]
      refine ⟨(ma + mb) % (word32 : Int), by rw [hmod], ?_⟩
      have pos : (0 : Int) < (word32 : Int) := by decide
      simp only [Op.apply, pos, ite_true, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)]
    · rename_i ho; cases eq_of_beq ho
      obtain ⟨k, hk, h1⟩ := Option.bind_eq_some_iff.mp h
      cases literal_num hk
      cases hy.num.1
      clear h
      split at h1 <;> cases h1
      refine ⟨x, _, hx, Ode.Value.num (Int.natCast_nonneg _), fun n m e1 e2 => ?_⟩; subst e1; cases e2
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
      split at e <;> cases e
      rename_i c
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le c.1
      exact ⟨_, rfl, by rw [Int.toNat_natCast, Nat.shiftRight_eq_div_pow]; exact apply_div (Nat.pow_pos (by decide))⟩
    · cases h
  · cases h

theorem operation_right {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) : Shift defs E olds env (operation off) := by
  intro e s c v h i
  unfold operation at h
  split at h
  · rename_i p x y q a b hs
    split at h
    · rename_i both
      obtain ⟨hq, hy⟩ := Bool.and_eq_true_iff.mp both
      cases eq_of_beq hq
      obtain ⟨d, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, w, hu, hw, out⟩ := parted_right hs i
      obtain ⟨n, rfl, hn⟩ := O hx hu
      obtain ⟨m, rfl, hm⟩ := O.same hy hw
      obtain ⟨r, rfl, app⟩ := out n m rfl rfl
      split at h
      · -- both are the same, and so is what they come to
        rename_i e1
        cases h; cases eq_of_beq e1
        rw [Int.sub_zero] at hn
        exact ⟨r, rfl, by rw [Int.sub_zero]; exact hn.op hm app⟩
      · obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
        cases hm.unique (Expr.const_has hk)
        split at h
        · rename_i cond
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
          have pos : (0 : Int) < k := by exact_mod_cast cond.1
          have up := div_up (n := n) pos cond.2
          split at h
          · cases h
            simp only [Op.apply, pos, ite_true, Option.some.injEq, Val.int.injEq] at app
            exact ⟨r, rfl, hn.op hm (by simp only [Op.apply, pos, ite_true]; rw [← up.1, ← app, Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos)])⟩
          · cases h
            simp only [Op.apply, pos, ite_true, Option.some.injEq, Val.int.injEq] at app
            exact ⟨r, rfl, hn.op hm (by simp only [Op.apply, pos, ite_true]; rw [← up.2, ← app, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos), Int.sub_zero])⟩
          · cases h
        · cases h
    · cases h
  · cases h

/-! ## The cases of a test -/

/-- A test of the restated contract is true: as an assertion, or as the condition of an `if`. -/
def Holds (olds : List Def) (env : List (String × Ode.Val)) (s : SExpr) : Prop := Ode.Asserts olds env s ∨ Is olds env s (.bool true)

/-- A fact is so. -/
def Told (olds : List Def) (env : List (String × Ode.Val)) : Fact → Prop
  | (s, true) => Holds olds env s
  | (s, false) => Is olds env s (.bool false)

theorem Told.of_value {s : SExpr} : ∀ {t : Bool}, Is olds env s (.bool t) → Told olds env (s, t)
  | true, h => .inr h
  | false, h => h

theorem Is.ifx {c a b : SExpr} {v : Ode.Val} (h : Is olds env (.ifx c a b) v) : (Is olds env c (.bool true) ∧ Is olds env a v) ∨ (Is olds env c (.bool false) ∧ Is olds env b v) := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf
  · rename_i hc; exact .inl ⟨⟨f, hc⟩, ⟨f, hf⟩⟩
  · rename_i hc; exact .inr ⟨⟨f, hc⟩, ⟨f, hf⟩⟩
  · cases hf

theorem binop_ints {o : String} {x y v : Ode.Val} (h : Ode.binop o x y = some v) : ∃ a b : Int, x = .int a ∧ y = .int b := by
  cases x <;> cases y <;> first | exact ⟨_, _, rfl, rfl⟩ | simp [Ode.binop] at h

/-- An assertion that is neither `&&` nor `||` compares two values. -/
theorem asserts_sides {o : String} {a b : SExpr} (h : Ode.Asserts olds env (.bin o a b)) (ha : (o == "&&") = false) (ho : (o == "||") = false) :
    (o = "==" ∧ ∃ v, Is olds env a v ∧ Is olds env b v) ∨ ((o == "==") = false ∧ ∃ x y : Int, Is olds env a (.int x) ∧ Is olds env b (.int y) ∧ Ode.binop o (.int x) (.int y) = some (.bool true)) := by
  unfold Ode.Asserts at h
  simp only [ha, ho, Bool.false_eq_true, ite_false] at h
  by_cases e : o = "=="
  · simp only [e, beq_self_eq_true, ite_true] at h; exact .inl ⟨e, h⟩
  · have e : (o == "==") = false := by simpa using e
    simp only [e, Bool.false_eq_true, ite_false] at h; exact .inr ⟨e, h⟩

theorem asserts_make {o : String} {a b : SExpr} (ha : (o == "&&") = false) (ho : (o == "||") = false)
    (h : (o = "==" ∧ ∃ v, Is olds env a v ∧ Is olds env b v) ∨ ((o == "==") = false ∧ ∃ x y : Int, Is olds env a (.int x) ∧ Is olds env b (.int y) ∧ Ode.binop o (.int x) (.int y) = some (.bool true))) :
    Ode.Asserts olds env (.bin o a b) := by
  unfold Ode.Asserts
  simp only [ha, ho, Bool.false_eq_true, ite_false]
  rcases h with ⟨rfl, h⟩ | ⟨e, h⟩
  · simpa using h
  · simpa only [e, Bool.false_eq_true, ite_false] using h

/-- A test that is neither of the two says something of two values, and the same of whatever has these values. -/
theorem Told.sides {o : String} {a b : SExpr} {t : Bool} (h : Told olds env (.bin o a b, t)) (no : t = true → (o == "&&") = false ∧ (o == "||") = false) :
    ∃ u v, Is olds env a u ∧ Is olds env b v ∧ ∀ {l m : SExpr}, Is olds env l u → Is olds env m v → Told olds env (.bin o l m, t) := by
  have value {t : Bool} (h : Is olds env (.bin o a b) (.bool t)) : ∃ u v, Is olds env a u ∧ Is olds env b v ∧ ∀ {l m : SExpr}, Is olds env l u → Is olds env m v → Told olds env (.bin o l m, t) := by
    obtain ⟨u, v, hu, hv, e⟩ := h.bin
    exact ⟨u, v, hu, hv, fun hl hm => .of_value (Ode.Value.bin hl hm e)⟩
  cases t with
  | false => exact value h
  | true =>
    rcases h with h | h
    · obtain ⟨na, no⟩ := no rfl
      rcases asserts_sides h na no with ⟨rfl, v, h1, h2⟩ | ⟨e, x, y, h1, h2, h3⟩
      · exact ⟨v, v, h1, h2, fun hl hm => .inl (asserts_make na no (.inl ⟨rfl, v, hl, hm⟩))⟩
      · exact ⟨_, _, h1, h2, fun hl hm => .inl (asserts_make na no (.inr ⟨e, x, y, hl, hm, h3⟩))⟩
    · exact value h

/-- Of two numbers that are written out, a test has the value that it has. -/
theorem Told.literal {o : String} {a b : Int} {t r : Bool} (h : Told olds env (.bin o (.num a) (.num b), t)) (e : Ode.binop o (.int a) (.int b) = some (.bool r)) : r = t := by
  have value {t : Bool} (h : Is olds env (.bin o (.num a) (.num b)) (.bool t)) : r = t := by
    obtain ⟨u, v, hu, hv, e'⟩ := h.bin
    cases hu.num.1; cases hv.num.1
    rw [e] at e'; cases e'; rfl
  cases t with
  | false => exact value h
  | true =>
    rcases h with h | h
    · by_cases na : (o == "&&") = true
      · rw [eq_of_beq na] at h; simp [Ode.Asserts] at h
      by_cases no : (o == "||") = true
      · rw [eq_of_beq no] at h; simp [Ode.Asserts] at h
      rcases asserts_sides h (by simpa using na) (by simpa using no) with ⟨rfl, v, h1, h2⟩ | ⟨_, x, y, h1, h2, h3⟩
      · cases h1.num.1; cases h2.num.1; simp [Ode.binop] at e; exact e
      · cases h1.num.1; cases h2.num.1; rw [e] at h3; cases h3; rfl
    · exact value h

theorem leaf_right {s : SExpr} {t : Bool} (h : Told olds env (s, t)) : ∃ A ∈ leaf t s, ∀ f ∈ A, Told olds env f := by
  have one : ∃ A ∈ [[(s, t)]], ∀ f ∈ A, Told olds env f := ⟨_, List.mem_singleton.mpr rfl, fun f m => by rw [List.mem_singleton.mp m]; exact h⟩
  unfold leaf
  split
  · split
    · rename_i r e
      rw [h.literal e, beq_self_eq_true, ite_eq_left rfl]; exact one
    · exact one
  · exact one

theorem mem_joined {α : Type} {l m : List (List α)} {A B : List α} (ha : A ∈ l) (hb : B ∈ m) : A ++ B ∈ joined l m :=
  List.mem_flatMap.mpr ⟨A, ha, List.mem_map.mpr ⟨B, hb, rfl⟩⟩

theorem told_append {A B : List Fact} (ha : ∀ f ∈ A, Told olds env f) (hb : ∀ f ∈ B, Told olds env f) : ∀ f ∈ A ++ B, Told olds env f :=
  fun f m => (List.mem_append.mp m).elim (ha f) (hb f)

mutual
/-- **Where a test has a value, it is one of its cases, and all that is so there.** -/
theorem cases_right : ∀ (t : Bool) (s : SExpr), Told olds env (s, t) → ∃ A ∈ cases t s, ∀ f ∈ A, Told olds env f
  | t, .ifx c a b, h => by
    have h : Is olds env (.ifx c a b) (.bool t) := by
      cases t with
      | false => exact h
      | true => exact h.resolve_left (by simp [Ode.Asserts])
    unfold cases
    rcases h.ifx with ⟨hc, h⟩ | ⟨hc, h⟩
    · obtain ⟨A, ma, ha⟩ := cases_right true c (.of_value hc)
      obtain ⟨B, mb, hb⟩ := cases_right t a (.of_value h)
      exact ⟨A ++ B, List.mem_append.mpr (.inl (mem_joined ma mb)), told_append ha hb⟩
    · obtain ⟨A, ma, ha⟩ := cases_right false c (.of_value hc)
      obtain ⟨B, mb, hb⟩ := cases_right t b (.of_value h)
      exact ⟨A ++ B, List.mem_append.mpr (.inr (mem_joined ma mb)), told_append ha hb⟩
  | t, .bin o a b, h => by
    have no {x : Bool} (e : o = "||" ∨ o = "&&") (h : Is olds env (.bin o a b) (.bool x)) : False := by
      obtain ⟨u, v, _, _, e'⟩ := h.bin
      obtain ⟨_, _, rfl, rfl⟩ := binop_ints e'
      rcases e with rfl | rfl <;> simp [Ode.binop] at e'
    unfold cases
    split
    · rename_i c
      obtain ⟨rfl, c⟩ := Bool.and_eq_true_iff.mp c
      cases eq_of_beq c
      rcases h with h | h
      · have h : Ode.Asserts olds env a ∨ Ode.Asserts olds env b := by simpa [Ode.Asserts] using h
        rcases h with h | h
        · obtain ⟨A, ma, ha⟩ := cases_right true a (.inl h); exact ⟨A, List.mem_append.mpr (.inl ma), ha⟩
        · obtain ⟨A, ma, ha⟩ := cases_right true b (.inl h); exact ⟨A, List.mem_append.mpr (.inr ma), ha⟩
      · exact (no (.inl rfl) h).elim
    · rename_i nor
      split
      · rename_i c
        obtain ⟨rfl, c⟩ := Bool.and_eq_true_iff.mp c
        cases eq_of_beq c
        rcases h with h | h
        · have h : Ode.Asserts olds env a ∧ Ode.Asserts olds env b := by simpa [Ode.Asserts] using h
          obtain ⟨A, ma, ha⟩ := cases_right true a (.inl h.1)
          obtain ⟨B, mb, hb⟩ := cases_right true b (.inl h.2)
          exact ⟨A ++ B, mem_joined ma mb, told_append ha hb⟩
        · exact (no (.inr rfl) h).elim
      · rename_i nand
        dsimp only
        split
        · obtain ⟨u, v, hu, hv, same⟩ := h.sides fun e => by subst e; simpa using And.intro nand nor
          obtain ⟨⟨A, l⟩, m, ha, hl⟩ := branches_right a u hu
          obtain ⟨B, mb, hb⟩ := leaf_right (same hl hv)
          refine ⟨A ++ (.bin o a b, t) :: B, List.mem_flatMap.mpr ⟨(A, l), m, List.mem_map.mpr ⟨B, mb, rfl⟩⟩, told_append ha fun f m => ?_⟩
          rcases List.mem_cons.mp m with rfl | m
          · exact h
          · exact hb f m
        · exact ⟨_, List.mem_singleton.mpr rfl, fun f m => by rw [List.mem_singleton.mp m]; exact h⟩
  | t, .num _, h | t, .name _, h | t, .index .., h | t, .call .., h | t, .nil, h | t, .cons .., h | t, .list _, h | t, .letx .., h | t, .each .., h | t, .slice .., h | t, .withx .., h => by
    unfold cases; exact ⟨_, List.mem_singleton.mpr rfl, fun f m => by rw [List.mem_singleton.mp m]; exact h⟩
/-- And what has a value comes to one of its ends. -/
theorem branches_right : ∀ (s : SExpr) (v : Ode.Val), Is olds env s v → ∃ p ∈ branches s, (∀ f ∈ p.1, Told olds env f) ∧ Is olds env p.2 v
  | .ifx c a b, v, h => by
    unfold branches
    rcases h.ifx with ⟨hc, h⟩ | ⟨hc, h⟩
    · obtain ⟨A, ma, ha⟩ := cases_right true c (.of_value hc)
      obtain ⟨⟨B, l⟩, mb, hb, hl⟩ := branches_right a v h
      exact ⟨(A ++ B, l), List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨A, ma, List.mem_map.mpr ⟨(B, l), mb, rfl⟩⟩)), told_append ha hb, hl⟩
    · obtain ⟨A, ma, ha⟩ := cases_right false c (.of_value hc)
      obtain ⟨⟨B, l⟩, mb, hb, hl⟩ := branches_right b v h
      exact ⟨(A ++ B, l), List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨A, ma, List.mem_map.mpr ⟨(B, l), mb, rfl⟩⟩)), told_append ha hb, hl⟩
  | .num _, v, h | .name _, v, h | .bin .., v, h | .index .., v, h | .call .., v, h | .nil, v, h | .cons .., v, h | .list _, v, h | .letx .., v, h | .each .., v, h | .slice .., v, h | .withx .., v, h => by
    unfold branches; exact ⟨_, List.mem_singleton.mpr rfl, by simp, h⟩
end

/-! ## What one fact shows -/

theorem Has.not {e : Expr} {b : Bool} (h : Has defs E e (.bool b)) : Has defs E (.not e) (.bool !b) := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, by simp only [eval, hn]⟩

theorem Has.not_inv {e : Expr} {v : Val} (h : Has defs E (.not e) v) : ∃ b, v = .bool !b ∧ Has defs E e (.bool b) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn <;> cases hn
  exact ⟨_, rfl, n, by assumption⟩

theorem isFlag_right (R : Related K defs E env) {e : Expr} {s : SExpr} (h : isFlag K e s = true) :
    (∃ b : Bool, Has defs E e (.bool b) ∧ ∀ v, Is olds env s v → v = .int (if b then 1 else 0)) ∧ ¬ Ode.Asserts olds env s := by
  unfold isFlag at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hx⟩ := h
    obtain ⟨_, there, n, rfl, le, has⟩ := R.names hx
    refine ⟨⟨_, has, fun v i => ?_⟩, fun i => ?_⟩
    · obtain ⟨y, z, hy, hz, e⟩ := i.bin
      cases hz.num.1; cases hy.name.symm.trans there
      obtain ⟨_, rfl⟩ := binop_mod e
      congr 1
      by_cases one : n % 256 = 1 <;> simp [one] <;> omega
    · rcases asserts_sides i rfl rfl with ⟨e, _⟩ | ⟨_, x, y, _, _, e⟩
      · exact absurd e (by decide)
      · cases (binop_mod e).2
  · obtain ⟨_, there, b, rfl, has⟩ := R.names (eq_of_beq h)
    exact ⟨⟨b, has, fun v i => Option.some.inj (i.name.symm.trans there)⟩, by simp [Ode.Asserts]⟩
  · cases h

/-- The forms of a comparison. -/
theorem comparison_cases {s a b : SExpr} {o : Op} (h : comparison s = some (o, a, b)) :
    ∃ o' x y, s = .bin o' x y ∧ (o' = "<" ∧ o = .lt ∧ a = x ∧ b = y ∨ o' = "<=" ∧ o = .le ∧ a = x ∧ b = y ∨ o' = ">" ∧ o = .lt ∧ a = y ∧ b = x ∨ o' = ">=" ∧ o = .le ∧ a = y ∧ b = x ∨
      o' = "==" ∧ o = .eq ∧ a = x ∧ b = y ∨ o' = "!=" ∧ o = .ne ∧ a = x ∧ b = y) := by
  unfold comparison at h
  split at h
  · rename_i o' x y
    simp only [beq_iff_eq] at h
    by_cases e : o' = "<"
    · rw [ite_eq_left e] at h; cases h; exact ⟨_, _, _, rfl, .inl ⟨e, rfl, rfl, rfl⟩⟩
    rw [ite_eq_right e] at h; clear e
    by_cases e : o' = "<="
    · rw [ite_eq_left e] at h; cases h; exact ⟨_, _, _, rfl, .inr (.inl ⟨e, rfl, rfl, rfl⟩)⟩
    rw [ite_eq_right e] at h; clear e
    by_cases e : o' = ">"
    · rw [ite_eq_left e] at h; cases h; exact ⟨_, _, _, rfl, .inr (.inr (.inl ⟨e, rfl, rfl, rfl⟩))⟩
    rw [ite_eq_right e] at h; clear e
    by_cases e : o' = ">="
    · rw [ite_eq_left e] at h; cases h; exact ⟨_, _, _, rfl, .inr (.inr (.inr (.inl ⟨e, rfl, rfl, rfl⟩)))⟩
    rw [ite_eq_right e] at h; clear e
    by_cases e : o' = "=="
    · rw [ite_eq_left e] at h; cases h; exact ⟨_, _, _, rfl, .inr (.inr (.inr (.inr (.inl ⟨e, rfl, rfl, rfl⟩))))⟩
    rw [ite_eq_right e] at h; clear e
    by_cases e : o' = "!="
    · rw [ite_eq_left e] at h; cases h; exact ⟨_, _, _, rfl, .inr (.inr (.inr (.inr (.inr ⟨e, rfl, rfl, rfl⟩))))⟩
    · rw [ite_eq_right e] at h; cases h
  · cases h

/-- What a fact says of two numbers, where it is a comparison. -/
theorem Told.says {o : String} {a b : SExpr} {t : Bool} {n m : Int} (h : Told olds env (.bin o a b, t)) (no : t = true → (o == "&&") = false ∧ (o == "||") = false)
    (ha : Is olds env a (.int n)) (hb : Is olds env b (.int m)) : Ode.binop o (.int n) (.int m) = some (.bool t) := by
  have value {t : Bool} (h : Is olds env (.bin o a b) (.bool t)) : Ode.binop o (.int n) (.int m) = some (.bool t) := by
    obtain ⟨u, v, hu, hv, e⟩ := h.bin
    cases ha.unique hu; cases hb.unique hv; exact e
  cases t with
  | false => exact value h
  | true =>
    rcases h with h | h
    · obtain ⟨na, no⟩ := no rfl
      rcases asserts_sides h na no with ⟨rfl, v, h1, h2⟩ | ⟨_, x, y, h1, h2, h3⟩
      · cases h1.unique ha; cases h2.unique hb; simp [Ode.binop]
      · cases h1.unique ha; cases h2.unique hb; exact h3
    · exact value h

theorem comparison_told {s a b : SExpr} {o : Op} {t : Bool} (h : comparison s = some (o, a, b)) (i : Told olds env (s, t)) :
    ∃ u v, Is olds env a u ∧ Is olds env b v ∧ ∀ n m : Int, u = .int n → v = .int m → o.apply (.int n) (.int m) = some (.bool t) := by
  obtain ⟨o', x, y, rfl, c⟩ := comparison_cases h
  have no : t = true → (o' == "&&") = false ∧ (o' == "||") = false := by rcases c with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact fun _ => ⟨rfl, rfl⟩
  obtain ⟨u, v, hu, hv, _⟩ := i.sides no
  have says (n m : Int) (h1 : u = .int n) (h2 : v = .int m) := i.says no (h1 ▸ hu) (h2 ▸ hv)
  rcases c with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Ode.Val.bool.injEq] at says
    first
      | exact ⟨_, _, hu, hv, fun n m h1 h2 => by simp only [Op.apply, Option.some.injEq, Val.bool.injEq, Val.int.injEq]; rw [← says n m h1 h2]; try (rw [Bool.eq_iff_iff]; simp)⟩
      | exact ⟨_, _, hv, hu, fun n m h1 h2 => by simp only [Op.apply, Option.some.injEq, Val.bool.injEq]; rw [← says m n h2 h1]; try (rw [Bool.eq_iff_iff]; simp)⟩

/-- Where a test is false, its opposite is true; and the other way round. -/
theorem comparison_so {s a b : SExpr} {o : Op} {t yes : Bool} (h : (comparison s).map (fun c => if t == yes then c else opposite c) = some (o, a, b)) (i : Told olds env (s, t)) :
    ∃ u v, Is olds env a u ∧ Is olds env b v ∧ ∀ n m : Int, u = .int n → v = .int m → o.apply (.int n) (.int m) = some (.bool yes) := by
  obtain ⟨⟨o', a', b'⟩, hc, e⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨u, v, hu, hv, says⟩ := comparison_told hc i
  split at e
  · rename_i c; cases e; rw [eq_of_beq c] at says; exact ⟨u, v, hu, hv, says⟩
  · rename_i c
    have c : yes = !t := by cases t <;> cases yes <;> simp at c ⊢
    subst c
    obtain ⟨_, _, _, _, c⟩ := comparison_cases hc
    rcases c with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp only [opposite, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
    all_goals
      first
        | (refine ⟨u, v, hu, hv, fun n m h1 h2 => ?_⟩
           have := says n m h1 h2
           simp only [Op.apply, Option.some.injEq, Val.bool.injEq, ne_eq] at this ⊢
           rw [← this, Bool.eq_iff_iff]; simp; done)
        | (refine ⟨v, u, hv, hu, fun n m h1 h2 => ?_⟩
           have := says m n h2 h1
           simp only [Op.apply, Option.some.injEq, Val.bool.injEq] at this ⊢
           rw [← this, Bool.eq_iff_iff]; simp; try omega)

/-- A test of two that no test can be is neither `&&` nor `||`. -/
theorem Told.plain {o : String} {a b : SExpr} {t : Bool} (i : Told olds env (.bin o a b, t)) (ha : ¬ Ode.Asserts olds env a) (hb : ¬ Ode.Asserts olds env b) :
    t = true → (o == "&&") = false ∧ (o == "||") = false := by
  rintro rfl
  refine ⟨Bool.eq_false_iff.mpr fun e => ?_, Bool.eq_false_iff.mpr fun e => ?_⟩ <;> cases eq_of_beq e <;> rcases i with i | i
  · exact ha (by simpa [Ode.Asserts] using i : _ ∧ _).1
  · obtain ⟨_, _, _, _, e⟩ := i.bin; obtain ⟨_, _, rfl, rfl⟩ := binop_ints e; simp [Ode.binop] at e
  · exact (by simpa [Ode.Asserts] using i : Ode.Asserts olds env a ∨ Ode.Asserts olds env b).elim ha hb
  · obtain ⟨_, _, _, _, e⟩ := i.bin; obtain ⟨_, _, rfl, rfl⟩ := binop_ints e; simp [Ode.binop] at e

theorem may_of {o : String} {n m : Int} {t : Bool} (e : Ode.binop o (.int n) (.int m) = some (.bool t)) : told.may o t n m = true := by unfold told.may; rw [e]; simp

/-- What compares two numbers compares them where each is so many less. -/
theorem apply_less {o : Op} {n m c : Int} {t : Bool} (h : o.apply (.int n) (.int m) = some (.bool t)) : o.apply (.int (n - c)) (.int (m - c)) = some (.bool t) := by
  cases o <;> simp only [Op.apply, reduceCtorEq, Option.some.injEq, Val.bool.injEq, Val.int.injEq, ne_eq] at h ⊢ <;>
    first
      | (rw [← h, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega)
      | (split at h <;> simp at h)

/-- What is asked of a comparison: that each of the two there is so many more. -/
def Levels (defs : List Definition) (E : Env) (olds : List Def) (env : List (String × Ode.Val)) (level : Expr → Expr → SExpr → SExpr → Bool) : Prop :=
  ∀ {x y a b u v}, level x y a b = true → Is olds env a u → Is olds env b v → ∃ n m c : Int, u = .int n ∧ v = .int m ∧ Has defs E x (.int (n - c)) ∧ Has defs E y (.int (m - c))

/-- **What a fact tells is so.** -/
theorem told_right (R : Related K defs E env) {level : Expr → Expr → SExpr → SExpr → Bool} (S : Levels defs E olds env level) {yes : Bool} {e : Expr} :
    ∀ {f : Fact}, told level K yes e f = true → Told olds env f → Has defs E e (.bool yes)
  | (s, t), h, i => by
    unfold told at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · split at h
      · rename_i o x y o' a b hs
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨u, v, hu, hv, says⟩ := comparison_so hs i
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with h | ⟨ho, h⟩
        · obtain ⟨n, m, c, rfl, rfl, hn, hm⟩ := S h hu hv
          exact hn.op hm (apply_less (says _ _ rfl rfl))
        · obtain ⟨m, n, c, rfl, rfl, hm, hn⟩ := S h hv hu
          have e := apply_less (c := c) (says _ _ rfl rfl)
          refine hm.op hn ?_
          rcases ho with rfl | rfl <;> simp only [Op.apply, Option.some.injEq, Val.bool.injEq, Val.int.injEq] at e ⊢ <;> rw [← e, Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq]
          · exact ⟨Eq.symm, Eq.symm⟩
          · exact ⟨Ne.symm, Ne.symm⟩
      · cases h
    · split at h
      · rename_i x y a b hs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨u, v, hu, hv, says⟩ := comparison_so (yes := true) (by simpa using hs) i
        rcases Bool.or_eq_true_iff.mp h with h | h
        · obtain ⟨n, m, c, rfl, rfl, hn, hm⟩ := S h hu hv
          have e := says _ _ rfl rfl
          simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at e
          exact hn.op hm (by simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_false_iff_not, Val.int.injEq]; omega)
        · obtain ⟨m, n, c, rfl, rfl, hm, hn⟩ := S h hv hu
          have e := says _ _ rfl rfl
          simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at e
          exact hm.op hn (by simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_false_iff_not, Val.int.injEq]; omega)
      · cases h
    · split at h
      · rename_i o n a
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨hf, h0⟩, h1⟩ := h
        obtain ⟨⟨b, has, only⟩, not⟩ := isFlag_right (olds := olds) R hf
        have no := i.plain (by simp [Ode.Asserts]) not
        obtain ⟨u, v, hu, hv, _⟩ := i.sides no
        cases only _ hv; cases hu.num.1
        have m := may_of (i.says no hu hv)
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at m
        · rcases h0 with h0 | rfl
          · rw [h0] at m; cases m
          · exact has
        · rcases h1 with h1 | rfl
          · rw [h1] at m; cases m
          · exact has
      · rename_i o a n _
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨hf, h0⟩, h1⟩ := h
        obtain ⟨⟨b, has, only⟩, not⟩ := isFlag_right (olds := olds) R hf
        have no := i.plain not (by simp [Ode.Asserts])
        obtain ⟨u, v, hu, hv, _⟩ := i.sides no
        cases only _ hu; cases hv.num.1
        have m := may_of (i.says no hu hv)
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at m
        · rcases h0 with h0 | rfl
          · rw [h0] at m; cases m
          · exact has
        · rcases h1 with h1 | rfl
          · rw [h1] at m; cases m
          · exact has
      · cases h

/-! ## Numbers, by their forms -/

theorem apply_mod {a b : Nat} (h : 0 < b) : Op.mod.apply (.int a) (.int b) = some (.int ((a % b : Nat) : Int)) := by
  have p : (0 : Int) < (b : Int) := by exact_mod_cast h
  simp only [Op.apply, p, ite_true]; rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt p)]; rfl

theorem apply_mul {a b : Nat} : Op.mul.apply (.int a) (.int b) = some (.int ((a * b : Nat) : Int)) := rfl
theorem apply_add {a b : Nat} : Op.add.apply (.int a) (.int b) = some (.int ((a + b : Nat) : Int)) := rfl

theorem binop_turn {a b : Int} {v : Ode.Val} (h : Ode.binop ">>>32" (.int a) (.int b) = some v) : v = .int (Ode.rotr a.toNat b.toNat : Nat) := by
  simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at h
  split at h <;> cases h
  rfl

/-- x * 2**(32 - k) mod 2**32 + x div 2**k is x turned right by k. -/
theorem turn {x k : Nat} (hk : k ≤ 32) : x * 2 ^ (32 - k) % 4294967296 + x / 2 ^ k = Ode.rotr x k := by
  have e : (4294967296 : Nat) = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]
  unfold Ode.rotr
  rw [e, Nat.mul_mod_mul_right, Nat.add_comm]

theorem Has.op_inv {o : Op} {a b : Expr} {v : Val} (ha : o ≠ .and) (hb : o ≠ .or) (h : Has defs E (.op o a b) v) :
    ∃ x y, Has defs E a x ∧ Has defs E b y ∧ o.apply x y = some v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  cases o
  case and => exact absurd rfl ha
  case or => exact absurd rfl hb
  all_goals
    simp only [eval] at hn
    split at hn
    · rename_i x y hx hy; exact ⟨x, y, ⟨n, hx⟩, ⟨n, hy⟩, hn⟩
    · cases hn

/-- A word that is turned has this form. -/
theorem turned_form {e x : Expr} {c : Nat} (h : e.turned = some (x, c)) :
    ∃ p q r a, e = .op .add (.op .mod (.op .mul x p) q) (.op .div x r) ∧ p.const = some a ∧ q.const = some word32 ∧ r.const = some c ∧ a * c = word32 := by
  unfold Expr.turned at h
  split at h
  · split at h
    · rename_i hp hq hr
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨rfl, one⟩, rfl⟩ := c
      exact ⟨_, _, _, _, rfl, hp, hq, hr, one⟩
    · cases h
  · cases h

/-- A word turned by an expression is a word. -/
theorem turned_small {x p q r : Expr} {n : Int} {a b c : Nat} (hp : p.const = some a) (hq : q.const = some b) (hr : r.const = some c) (one : a * c = 4294967296) (whole : b = 4294967296)
    (word : ∀ m : Int, Has defs E x (.int m) → 0 ≤ m ∧ m < 4294967296) (h : Has defs E (.op .add (.op .mod (.op .mul x p) q) (.op .div x r)) (.int n)) : 0 ≤ n ∧ n < 4294967296 := by
  obtain ⟨u, v, hu, hv, e⟩ := h.op_inv (by decide) (by decide)
  obtain ⟨u1, u2, h1, h2, e1⟩ := hu.op_inv (by decide) (by decide)
  obtain ⟨y, z, hy, hz, e2⟩ := h1.op_inv (by decide) (by decide)
  obtain ⟨y', z', hy', hz', e3⟩ := hv.op_inv (by decide) (by decide)
  cases h2.unique (Expr.const_has hq); cases hz.unique (Expr.const_has hp); cases hz'.unique (Expr.const_has hr); cases hy'.unique hy
  cases y with
  | int m =>
    obtain ⟨m0, m1⟩ := word m hy
    have cpos : 0 < c := by rcases Nat.eq_zero_or_pos c with h | h; (subst h; omega); exact h
    have apos : 0 < a := by rcases Nat.eq_zero_or_pos a with h | h; (subst h; omega); exact h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le m0
    have bpos : 0 < b := by omega
    rw [apply_mul] at e2; cases e2
    rw [apply_mod bpos] at e1; cases e1
    rw [apply_div cpos] at e3; cases e3
    rw [apply_add] at e; cases e
    have m1 : m < 4294967296 := by omega
    subst whole
    suffices h : m * a % 4294967296 + m / c < 4294967296 by generalize m * a % 4294967296 + m / c = z at h ⊢; omega
    have low : m * a % 4294967296 = m % c * a := by rw [← one, Nat.mul_comm a c, Nat.mul_mod_mul_right]
    have high : m / c < a := by rw [Nat.div_lt_iff_lt_mul cpos, one]; exact m1
    have r : m % c < c := Nat.mod_lt _ cpos
    rw [low]
    calc m % c * a + m / c < m % c * a + a := by omega
      _ = (m % c + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ c * a := Nat.mul_le_mul_right _ r
      _ = 4294967296 := by rw [Nat.mul_comm]; exact one
  | _ => simp [Op.apply] at e2

theorem Has.use_inv {k : Nat} {args : Expr} {v : Val} (h : Has defs E (.use k args) v) :
    ∃ d vs, defs[k]? = some d ∧ Has defs E args (.list vs) ∧ Has defs { params := vs, names := d.names } d.body v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i d vs hd hv
    split at hn
    · exact ⟨d, vs, hd, ⟨n, hv⟩, ⟨n, hn⟩⟩
    · cases hn
  · cases hn

theorem Expr.toList_inv : ∀ {args : Expr} {as : List Expr} {vs : List Val}, args.toList = some as → Has defs E args (.list vs) → Each (fun a v => Has defs E a v) as vs := by
  intro args
  induction args with
  | nil => intro as vs h x; cases h; cases x.unique Has.nil; exact .nil
  | cons a r _ ih =>
    intro as vs h x
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn⟩ := x
    cases n with | zero => simp [eval] at hn | succ n =>
    simp only [eval] at hn
    split at hn <;> cases hn
    rename_i v vs hv hvs
    exact .cons ⟨n, hv⟩ (ih hl ⟨n, hvs⟩)
  | _ => intro as vs h; simp [Expr.toList] at h

theorem Has.here_inv {k : Nat} {v : Val} (h : Has defs E (.here k) v) : ∃ e, E.names[k]? = some e ∧ Has defs { E with vars := [] } e v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i x hx; exact ⟨x, hx, ⟨n, hn⟩⟩
  · cases hn

theorem Has.ite_inv {c a b : Expr} {v : Val} (h : Has defs E (.ite c a b) v) : ∃ t, Has defs E c (.bool t) ∧ Has defs E (if t then a else b) v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i hc; exact ⟨true, ⟨n, hc⟩, ⟨n, hn⟩⟩
  · rename_i hc; exact ⟨false, ⟨n, hc⟩, ⟨n, hn⟩⟩
  · cases hn

theorem Has.index_inv {a i : Expr} {v : Val} (h : Has defs E (.index a i) v) : ∃ l k, Has defs E a (.list l) ∧ Has defs E i k ∧ element l k = some v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i l k hl hk; exact ⟨l, k, ⟨n, hl⟩, ⟨n, hk⟩, hn⟩
  · cases hn

/-- What is an array is a list of numbers, as long as its kind says. -/
theorem Related.array (R : Related K defs E env) {a : Expr} {n : Option Nat} (h : K.array a = some n) :
    ∃ xs : List Int, Has defs E a (.list (xs.map .int)) ∧ ∀ m, n = some m → xs.length = m := by
  have elements {κ : Option Kind} (h : Known.array.elements κ = some n) : ∃ el, κ = some (.list n el) ∧ ∀ {v}, el.has v = true → ∃ n : Int, v = .int n := by
    unfold Known.array.elements at h
    split at h <;> cases h
    · exact ⟨_, rfl, fun h => by obtain ⟨n, e, _⟩ := Kind.number h; exact ⟨n, e⟩⟩
    · exact ⟨_, rfl, Kind.signed_number⟩
  unfold Known.array at h
  split at h
  · obtain ⟨el, hk, num⟩ := elements h
    obtain ⟨⟨v, hv⟩, _⟩ := R.there hk
    obtain ⟨xs, rfl, _, len⟩ := Kind.ints num (R.kinds hk (.inl hv))
    exact ⟨xs, Has.param hv, len⟩
  · split at h
    · rename_i o
      obtain ⟨el, hk, num⟩ := elements h
      obtain ⟨v, hv⟩ := (R.there hk).2 o
      obtain ⟨xs, rfl, _, len⟩ := Kind.ints num (R.kinds hk (.inr hv))
      exact ⟨xs, Has.old hv, len⟩
    · cases h
  · rename_i k
    obtain ⟨⟨k', m, w⟩, hf, e⟩ := Option.map_eq_some_iff.mp h
    have hfk : k' = k := eq_of_beq (by simpa using List.find?_some hf)
    subst hfk
    obtain ⟨ds, hd, len, _⟩ := R.hereArr (List.mem_of_find?_eq_some hf)
    exact ⟨ds.map fun (d : Nat) => (d : Int), by simpa [Function.comp_def] using hd, fun m' hm => by cases e; cases hm; simpa using len⟩
  · cases h

theorem hasAll_unsigned {w : Nat} : ∀ {ds : List Nat}, (∀ d ∈ ds, d < 256 ^ w) → (Kind.unsigned w).hasAll (ds.map fun (d : Nat) => .int d) = true
  | [], _ => by simp [Kind.hasAll]
  | d :: ds, h => by
    simp only [List.map_cons, Kind.hasAll, Bool.and_eq_true]
    refine ⟨?_, hasAll_unsigned fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    have hd : d < 256 ^ w := h d List.mem_cons_self
    simp only [Kind.has, Bool.and_eq_true, decide_eq_true_eq]
    have hd' : (d : Int) < ((256 ^ w : Nat) : Int) := Int.ofNat_lt.mpr hd
    rw [Int.natCast_pow] at hd'
    exact ⟨Int.natCast_nonneg _, hd'⟩

/-- The value of an array has the kind that `element` says. -/
theorem Related.element (R : Related K defs E env) {a : Expr} {el : Kind} {v : Val} (h : K.element a = some el) (x : Has defs E a v) : ∃ n, (Kind.list n el).has v = true := by
  have of {k : Nat} (h : (match K.takes[k]? with | some (.list _ el) => some el | _ => none) = some el) : ∃ n, K.takes[k]? = some (.list n el) := by
    split at h <;> cases h
    rename_i e; exact ⟨_, e⟩
  unfold Known.element at h
  split at h
  · obtain ⟨n, hk⟩ := of h; exact ⟨n, R.kinds hk (.inl x.param_inv)⟩
  · obtain ⟨n, hk⟩ := of h; exact ⟨n, R.kinds hk (.inr x.old_inv)⟩
  · rename_i k
    obtain ⟨⟨k', m, w⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfk : k' = k := eq_of_beq (by simpa using List.find?_some hf)
    subst hfk
    obtain ⟨ds, hd, len, small⟩ := R.hereArr (List.mem_of_find?_eq_some hf)
    cases x.unique hd
    refine ⟨some m, ?_⟩
    simp only [Kind.has, List.length_map, len, beq_self_eq_true, Bool.true_and]
    exact hasAll_unsigned small
  · cases h

/-- So is each of its elements, which is a number. -/
theorem Related.elements (R : Related K defs E env) {a : Expr} {el : Kind} {xs : List Int} (num : ∀ {v}, el.has v = true → ∃ n : Int, v = .int n) (h : K.element a = some el)
    (x : Has defs E a (.list (xs.map .int))) : ∀ n ∈ xs, el.has (.int n) = true := by
  obtain ⟨n, hk⟩ := R.element h x
  obtain ⟨ys, e, each, _⟩ := Kind.ints num hk
  rw [(List.map_inj_right fun a b h => Val.int.inj h).mp (Val.list.inj e)]; exact each

theorem pow_le {a b : Nat} (h : a ≤ b) : 256 ^ a ≤ 256 ^ b := Nat.pow_le_pow_right (by decide) h

theorem turned_right {same : Expr → SExpr → Bool} (S : Right defs E olds env same) {word : Expr → Bool} (W : ∀ {e : Expr} {n : Int}, word e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < 4294967296) :
    Right defs E olds env (turned word same) := by
  intro e s v h i
  unfold turned at h
  split at h
  · rename_i x c o o' a m k ht
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨ho, ho'⟩, hm⟩, hw⟩, hs⟩, k0⟩, k1⟩, hc⟩ := h
    cases eq_of_beq ho; cases eq_of_beq ho'; cases eq_of_beq hm
    have k0 := of_decide_eq_true k0; have k1 := of_decide_eq_true k1
    obtain ⟨p, q, r, b, rfl, hp, hq, hr, one⟩ := turned_form ht
    have hp : p.const = some (2 ^ (32 - k.toNat)) := by
      rw [hp, Option.some.injEq]
      have : b * 2 ^ k.toNat = 2 ^ (32 - k.toNat) * 2 ^ k.toNat := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega), ← eq_of_beq hc]; exact one
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) this
    have hr : r.const = some (2 ^ k.toNat) := by rw [hr, eq_of_beq hc]
    obtain ⟨u, t, hu, ht, hv⟩ := i.bin
    cases ht.num.1
    obtain ⟨u1, u2, h1, h2, e1⟩ := hu.bin
    cases h2.num.1
    obtain ⟨n, rfl, hn⟩ := S hs h1
    obtain ⟨n0, n1⟩ := W hw hn
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le n0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt k0)
    have n1 : n < 4294967296 := by omega
    have k1 : k < 32 := by exact_mod_cast k1
    obtain ⟨_, rfl⟩ := binop_mod e1
    have wd : word32 = 4294967296 := rfl
    rw [show ((n : Int) % (word32 : Int)) = (n : Int) from Int.emod_eq_of_lt (by omega) (by rw [wd]; omega)] at hv
    have hv := binop_turn hv
    rw [Int.toNat_natCast] at hp hr
    rw [Int.toNat_natCast, Int.toNat_natCast] at hv
    refine ⟨_, hv, ?_⟩
    have two (j : Nat) : 0 < 2 ^ j := Nat.pos_of_ne_zero (by simp)
    have step1 := ((hn.op (Expr.const_has hp) apply_mul).op (Expr.const_has hq) (apply_mod (by rw [wd]; omega)))
    have step2 := hn.op (Expr.const_has hr) (apply_div (two k))
    rw [← turn (x := n) (k := k) (by omega)]
    exact step1.op step2 apply_add
  · cases h

theorem Is.len {a : SExpr} {v : Ode.Val} (h : Is olds env (.call "len" (.cons a .nil)) v) : ∃ l, Is olds env a (.list l) ∧ v = .int l.length := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec, Ode.evalList] at hf
  cases hx : Ode.evalSpec olds f env a with
  | none => simp [hx] at hf
  | some x =>
    simp only [hx, beq_self_eq_true, ite_true] at hf
    cases x with
    | list l => exact ⟨l, ⟨f, hx⟩, by simpa using hf.symm⟩
    | _ => simp at hf

/-! ## What sums come to -/

/-- A sum of Accord 1 comes to `n`, by the values of its parts. -/
def Comes (defs : List Definition) (E : Env) (s : Sum Expr) (n : Int) : Prop :=
  ∃ ns : List Int, Each (fun p n => Has defs E p.2 (.int n)) s.parts ns ∧ n = total s.parts ns + s.more

theorem Comes.one {e : Expr} {n : Int} : Comes defs E (.one e) n ↔ Has defs E e (.int n) := by
  constructor
  · rintro ⟨ns, h, rfl⟩
    cases h with | cons h t => cases t; simpa [total, Sum.one] using h
  · exact fun h => ⟨[n], .cons h .nil, by simp [total, Sum.one]⟩

theorem Comes.known {m n : Int} : Comes defs E ⟨[], m⟩ n ↔ n = m := by
  constructor
  · rintro ⟨ns, h, rfl⟩; cases h; simp [total]
  · rintro rfl; exact ⟨[], .nil, by simp [total]⟩

theorem Comes.plus {a b : Sum Expr} {n : Int} : Comes defs E (a.plus b) n ↔ ∃ x y, Comes defs E a x ∧ Comes defs E b y ∧ n = x + y := by
  constructor
  · rintro ⟨ns, h, rfl⟩
    obtain ⟨n1, n2, rfl, h1, h2⟩ := h.split
    refine ⟨_, _, ⟨n1, h1, rfl⟩, ⟨n2, h2, rfl⟩, ?_⟩
    simp only [Sum.plus, total_append h1.len]; omega
  · rintro ⟨_, _, ⟨n1, h1, rfl⟩, ⟨n2, h2, rfl⟩, rfl⟩
    exact ⟨n1 ++ n2, h1.append h2, by simp only [Sum.plus, total_append h1.len]; omega⟩

theorem Each.scaled {α β : Type} {R : α → β → Prop} {k : Int} : ∀ {l : List (Int × α)} {ns : List β}, Each (fun p n => R p.2 n) (l.map fun (j, x) => (k * j, x)) ns ↔ Each (fun p n => R p.2 n) l ns := by
  intro l
  induction l with
  | nil => intro ns; constructor <;> intro h <;> cases h <;> exact .nil
  | cons p l ih => intro ns; constructor <;> intro h <;> cases h with | cons h t => first | exact .cons h (ih.mp t) | exact .cons h (ih.mpr t)

theorem Comes.times {k : Int} {a : Sum Expr} {n : Int} : Comes defs E (a.times k) n ↔ ∃ x, Comes defs E a x ∧ n = k * x := by
  constructor
  · rintro ⟨ns, h, rfl⟩; exact ⟨_, ⟨ns, (Each.scaled (R := fun (e : Expr) (n : Int) => Has defs E e (.int n))).mp h, rfl⟩, by simp only [Sum.times, total_times, Int.mul_add]⟩
  · rintro ⟨_, ⟨ns, h, rfl⟩, rfl⟩; exact ⟨ns, (Each.scaled (R := fun (e : Expr) (n : Int) => Has defs E e (.int n))).mpr h, by simp only [Sum.times, total_times, Int.mul_add]⟩

theorem Comes.less {a b : Sum Expr} {n : Int} : Comes defs E (a.less b) n ↔ ∃ x y, Comes defs E a x ∧ Comes defs E b y ∧ n = x - y := by
  constructor
  · intro h
    obtain ⟨x, z, hx, hz, rfl⟩ := Comes.plus.mp h
    obtain ⟨y, hy, rfl⟩ := Comes.times.mp hz
    exact ⟨x, y, hx, hy, by omega⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact Comes.plus.mpr ⟨x, _, hx, Comes.times.mpr ⟨y, hy, rfl⟩, by omega⟩

/-- Parts that speak of no variable have the same values where there is none. -/
theorem Comes.closed {s : Sum Expr} (fx : s.parts.all (·.2.fixed 0) = true) {n : Int} : Comes defs { E with vars := [] } s n ↔ Comes defs E s n := by
  have A := Alike.none E []
  have both {E E' : Env} (A : ∀ {e : Expr}, e.fixed 0 = true → To defs E E' e e) : ∀ {l : List (Int × Expr)} {ns : List Int}, l.all (·.2.fixed 0) = true → Each (fun p n => Has defs E p.2 (.int n)) l ns → Each (fun p n => Has defs E' p.2 (.int n)) l ns := by
    intro l ns fx h
    induction h with
    | nil => exact .nil
    | cons h _ ih => simp only [List.all_cons, Bool.and_eq_true] at fx; exact .cons (A fx.1 _ h) (ih fx.2)
  constructor
  · rintro ⟨ns, h, rfl⟩; exact ⟨ns, both (fun f => A.back.to f) fx h, rfl⟩
  · rintro ⟨ns, h, rfl⟩; exact ⟨ns, both (fun f => A.to f) fx h, rfl⟩

theorem Has.neg_inv {a : Expr} {v : Val} (h : Has defs E (.neg a) v) : ∃ n : Int, v = .int (-n) ∧ Has defs E a (.int n) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i m hm; cases hn; exact ⟨m, rfl, n, hm⟩
  · cases hn

theorem Has.number {e : Expr} {m n : Int} (h : Has defs E e (.int m)) : n = m ↔ Has defs E e (.int n) :=
  ⟨fun e => by rwa [e], fun h' => Val.int.inj (h'.unique h)⟩

/-- **A number is what its sum comes to.** `array` says how long an array is. -/
theorem sum_iff {array : Expr → Option (Option Nat)} : ∀ {fuel : Nat} {E : Env} {e : Expr} {n : Int}, (∀ {a m} (vars : List Val), array a = some (some m) → Has defs { E with vars := vars } (.len a) (.int m)) →
    (Comes defs E (sum array E.names fuel e) n ↔ Has defs E e (.int n)) := by
  intro fuel
  induction fuel with
  | zero => intro E e n _; exact Comes.one
  | succ fuel ih =>
    intro E e n L
    have two {a b : Expr} {o : Op} {f : Int → Int → Int} (ho : o ≠ .and ∧ o ≠ .or) (app : ∀ u v w, o.apply u v = some (.int w) ↔ ∃ x y, u = .int x ∧ v = .int y ∧ w = f x y) :
        (∃ x y, Comes defs E (sum array E.names fuel a) x ∧ Comes defs E (sum array E.names fuel b) y ∧ n = f x y) ↔ Has defs E (.op o a b) (.int n) := by
      constructor
      · rintro ⟨x, y, hx, hy, rfl⟩; exact ((ih L).mp hx).op ((ih L).mp hy) ((app _ _ _).mpr ⟨x, y, rfl, rfl, rfl⟩)
      · intro h
        obtain ⟨u, v, hu, hv, e⟩ := h.op_inv ho.1 ho.2
        obtain ⟨x, y, rfl, rfl, rfl⟩ := (app _ _ _).mp e
        exact ⟨x, y, (ih L).mpr hu, (ih L).mpr hv, rfl⟩
    have app (o : Op) (ho : o = .add ∨ o = .sub ∨ o = .mul) (u v : Val) (w : Int) : o.apply u v = some (.int w) ↔ ∃ x y, u = .int x ∧ v = .int y ∧ w = (match o with | .add => x + y | .sub => x - y | _ => x * y) := by
      rcases ho with rfl | rfl | rfl <;> constructor <;> intro h
      all_goals first
        | (obtain ⟨x, y, rfl, rfl, rfl⟩ := h; rfl)
        | (cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq, Option.some.injEq, Val.int.injEq] at h; exact ⟨_, _, rfl, rfl, h.symm⟩)
    unfold sum
    split
    · split
      · exact Comes.one
      · exact Comes.plus.trans (two (by decide) (app .add (.inl rfl)))
    · exact Comes.less.trans (two (by decide) (app .sub (.inr (.inl rfl))))
    · rw [Comes.times]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [show -1 * x = -x by omega]; exact ((ih L).mp hx).neg
      · intro h; obtain ⟨m, e, hm⟩ := h.neg_inv; exact ⟨m, (ih L).mpr hm, by have := Val.int.inj e; omega⟩
    · rename_i a b
      have times {x y : Expr} {m : Int} (hx : x.whole = some m) : (∃ k, Comes defs E (sum array E.names fuel y) k ∧ n = m * k) ↔ ∃ u v : Int, Has defs E x (.int u) ∧ Has defs E y (.int v) ∧ n = u * v := by
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨m, k, Expr.whole_has hx, (ih L).mp hk, rfl⟩
        · rintro ⟨u, v, hu, hv, rfl⟩; rw [Val.int.inj (hu.unique (Expr.whole_has hx))]; exact ⟨v, (ih L).mpr hv, rfl⟩
      have mul : Has defs E (.op .mul a b) (.int n) ↔ ∃ u v : Int, Has defs E a (.int u) ∧ Has defs E b (.int v) ∧ n = u * v := by
        constructor
        · intro h
          obtain ⟨u, v, hu, hv, e⟩ := h.op_inv (by decide) (by decide)
          obtain ⟨x, y, rfl, rfl, e'⟩ := (app .mul (.inr (.inr rfl)) _ _ _).mp e
          exact ⟨x, y, hu, hv, e'⟩
        · rintro ⟨u, v, hu, hv, rfl⟩; exact hu.op hv rfl
      split
      · rename_i hb
        rw [Comes.times, times hb, mul]
        exact ⟨fun ⟨u, v, hu, hv, e⟩ => ⟨v, u, hv, hu, by rw [e, Int.mul_comm]⟩, fun ⟨u, v, hu, hv, e⟩ => ⟨v, u, hv, hu, by rw [e, Int.mul_comm]⟩⟩
      · rename_i ha _; rw [Comes.times, times ha, mul]
      · exact Comes.one
    · split
      · rename_i h; rw [Comes.known]; exact (L E.vars h).number
      · exact Comes.one
    · rename_i k
      split
      · rename_i s hs
        split
        · rename_i fx
          obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp hs
          rw [← Comes.closed fx]
          refine (ih (E := { E with vars := [] }) fun vars h => L vars h).trans ⟨fun h => Has.here he h, fun h => ?_⟩
          obtain ⟨x, hx, h⟩ := h.here_inv
          cases he.symm.trans hx; exact h
        · exact Comes.one
      · exact Comes.one
    · split
      · rename_i hc; rw [Comes.known]; exact (Expr.const_has hc).number
      · exact Comes.one

/-- The same where that is known which `K` says. -/
theorem Related.sum (R : Related K defs E env) {fuel : Nat} {e : Expr} {n : Int} : Comes defs E (Same.sum K.array K.here fuel e) n ↔ Has defs E e (.int n) := by
  rw [← R.here]
  refine sum_iff fun {a m} vars h => ?_
  have A := Alike.none E vars
  obtain ⟨vs, hl, len⟩ := R.array h
  have fx : a.fixed 0 = true := by unfold Known.array at h; split at h <;> first | rfl | cases h
  rw [← len m rfl]; simpa using (A.to fx _ hl).len

theorem total_perm {l l' : List (Int × Expr)} {ns : List Int} (P : l.Perm l') (he : Each (fun p n => Has defs E p.2 (.int n)) l ns) :
    ∃ ns', Each (fun p n => Has defs E p.2 (.int n)) l' ns' ∧ total l ns = total l' ns' := by
  induction P generalizing ns with
  | nil => cases he; exact ⟨[], .nil, rfl⟩
  | cons p _ ih =>
    cases he with | cons h t =>
    obtain ⟨ns', h', eq⟩ := ih t
    exact ⟨_ :: ns', .cons h h', by simp [total, eq]⟩
  | swap p q l =>
    cases he with | cons h1 t1 => cases t1 with | cons h2 t2 =>
    exact ⟨_ :: _ :: _, .cons h2 (.cons h1 t2), by simp [total]; omega⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨ns1, h1, e1⟩ := ih1 he
    obtain ⟨ns2, h2, e2⟩ := ih2 h1
    exact ⟨ns2, h2, e1.trans e2⟩

theorem pow256_bound {m : Nat} : ∀ {l : List (Int × Expr)} {ns : List Int},
    l.length = m → Each (fun p n => Has defs E p.2 (.int n)) l ns →
    (∀ k < m, ∃ e, (((256 ^ k : Nat) : Int), e) ∈ l ∧ ∀ v, Has defs E e (.int v) → 0 ≤ v ∧ v < 256) →
    0 ≤ total l ns ∧ total l ns < ((256 ^ m : Nat) : Int) := by
  induction m with
  | zero =>
    intro l ns hl he _
    cases l with | nil => cases he; simp [total] | cons => simp at hl
  | succ m ih =>
    intro l ns hl he hall
    obtain ⟨e, hmem, hb⟩ := hall m (Nat.lt_succ_self m)
    have hp : l.Perm ((((256 ^ m : Nat) : Int), e) :: l.erase ((((256 ^ m : Nat) : Int), e))) := List.perm_cons_erase hmem
    obtain ⟨ns', he', heq⟩ := total_perm hp he
    cases he' with | cons hv ht =>
    have hlen : (l.erase ((((256 ^ m : Nat) : Int), e))).length = m := by rw [List.length_erase_of_mem hmem, hl]; omega
    have hall' : ∀ k < m, ∃ e', (((256 ^ k : Nat) : Int), e') ∈ l.erase ((((256 ^ m : Nat) : Int), e)) ∧ ∀ v, Has defs E e' (.int v) → 0 ≤ v ∧ v < 256 := by
      intro k hk
      obtain ⟨e', hmem', hb'⟩ := hall k (Nat.lt_succ_of_lt hk)
      refine ⟨e', (List.mem_erase_of_ne fun heq' => ?_).mpr hmem', hb'⟩
      have hpow : (256 ^ k : Nat) = 256 ^ m := Int.ofNat.inj (Prod.mk.inj heq').1
      have hlt : 256 ^ k < 256 ^ m := Nat.pow_lt_pow_right (by decide) hk
      omega
    obtain ⟨lo, hi⟩ := ih hlen ht hall'
    obtain ⟨v0, v1⟩ := hb _ hv
    obtain ⟨v', rfl⟩ := Int.eq_ofNat_of_zero_le v0
    obtain ⟨t', ht'⟩ := Int.eq_ofNat_of_zero_le lo
    have hv' : v' < 256 := Int.ofNat_lt.mp v1
    have hti : t' < 256 ^ m := Int.ofNat_lt.mp (ht' ▸ hi)
    rw [heq]; simp only [total, ht']
    have hnat : 256 ^ m * v' + t' < 256 ^ (m + 1) := by
      rw [Nat.pow_succ]
      have h1 : 256 ^ m * v' + 256 ^ m = 256 ^ m * (v' + 1) := by rw [Nat.mul_succ]
      have h2 : 256 ^ m * (v' + 1) ≤ 256 ^ m * 256 := Nat.mul_le_mul_left _ hv'
      omega
    exact ⟨by exact_mod_cast Nat.zero_le _, by exact_mod_cast hnat⟩

theorem opt_any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by cases o <;> simp_all

theorem digits_add_last {bs : List Ode.Val} {idx : Nat} : ∀ {m : Nat} {d : Int},
    Ode.digits bs (m + 1) idx = some d →
    ∃ d' b : Int, Ode.digits bs m idx = some d' ∧ bs[idx + m]? = some (.int b) ∧ d = d' + ((256 ^ m : Nat) : Int) * b := by
  intro m
  induction m generalizing idx with
  | zero =>
    intro d h
    unfold Ode.digits at h
    cases h0 : bs[idx]? with
    | none => simp [h0] at h
    | some v =>
      cases v with
      | int b =>
        simp only [h0, Ode.digits, Option.some.injEq] at h
        exact ⟨0, b, rfl, by simpa using h0, by omega⟩
      | _ => simp [h0] at h
  | succ m ih =>
    intro d h
    conv at h => lhs; unfold Ode.digits
    cases h0 : bs[idx]? with
    | none => simp [h0] at h
    | some v =>
      cases v with
      | int b0 =>
        cases hr : Ode.digits bs (m + 1) (idx + 1) with
        | none => simp [h0, hr] at h
        | some r =>
          simp only [h0, hr, Option.some.injEq] at h
          obtain ⟨d', b, hd', hbm, rfl⟩ := ih hr
          refine ⟨b0 + 256 * d', b, ?_, by rwa [show idx + 1 + m = idx + (m + 1) by omega] at hbm, ?_⟩
          · unfold Ode.digits; rw [h0, hd']
          · rw [← h, Nat.pow_succ, Int.natCast_mul, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (256 : Int) ((256 ^ m : Nat) : Int)]
            have h256 : ((256 : Nat) : Int) = 256 := rfl
            rw [h256]; omega
      | _ => simp [h0] at h

theorem pow256_eq_digits {bs : List Ode.Val} {idx : Nat} : ∀ {m : Nat} {d : Int} {l : List (Int × Expr)},
    Ode.digits bs m idx = some d → l.length = m →
    (∀ k < m, ∃ e, (((256 ^ k : Nat) : Int), e) ∈ l ∧ ∀ b : Int, bs[idx + k]? = some (.int b) → Has defs E e (.int b)) →
    ∃ ns : List Int, Each (fun p n => Has defs E p.2 (.int n)) l ns ∧ total l ns = d := by
  intro m
  induction m with
  | zero =>
    intro d l hd hl _
    cases l with
    | nil => simp [Ode.digits] at hd; subst hd; exact ⟨[], .nil, rfl⟩
    | cons => simp at hl
  | succ m ih =>
    intro d l hd hl hall
    obtain ⟨d', b, hd', hbm, rfl⟩ := digits_add_last hd
    obtain ⟨e, hmem, hev⟩ := hall m (Nat.lt_succ_self m)
    have hval := hev b hbm
    have hlen : (l.erase ((((256 ^ m : Nat) : Int), e))).length = m := by rw [List.length_erase_of_mem hmem, hl]; omega
    have hall' : ∀ k < m, ∃ e', (((256 ^ k : Nat) : Int), e') ∈ l.erase ((((256 ^ m : Nat) : Int), e)) ∧ ∀ b' : Int, bs[idx + k]? = some (.int b') → Has defs E e' (.int b') := by
      intro k hk
      obtain ⟨e', hmem', hev'⟩ := hall k (Nat.lt_succ_of_lt hk)
      refine ⟨e', (List.mem_erase_of_ne fun heq' => ?_).mpr hmem', hev'⟩
      have hpow : (256 ^ k : Nat) = 256 ^ m := Int.ofNat.inj (Prod.mk.inj heq').1
      have hlt : 256 ^ k < 256 ^ m := Nat.pow_lt_pow_right (by decide) hk
      omega
    obtain ⟨ns', he', htot⟩ := ih hd' hlen hall'
    have hp : ((((256 ^ m : Nat) : Int), e) :: l.erase ((((256 ^ m : Nat) : Int), e))).Perm l := (List.perm_cons_erase hmem).symm
    obtain ⟨ns, hns, heq⟩ := total_perm hp (.cons hval he')
    exact ⟨ns, hns, by rw [← heq]; simp only [total, htot]; omega⟩

theorem leWord_right (R : Related K defs E env) {fuel : Nat} {same : Expr → SExpr → Bool} (S : Right defs E olds env same)
    {e : Expr} {s : SExpr} {c : Int} {v : Ode.Val}
    (h : leWord K same (Same.sum K.array K.here fuel e) s = some c) (i : Is olds env s v) :
    ∃ n : Int, v = .int n ∧ Has defs E e (.int (n - c)) := by
  unfold leWord at h
  split at h
  · rename_i f x idx
    dsimp only at h
    generalize hw_def : (if f == ".u16" then 2 else if f == ".u32" then 4 else if f == ".u64" then 8 else 0) = w at h
    split at h
    · cases h
    · rename_i hne
      have hw0 : w ≠ 0 := fun hz => hne (by simp [hz])
      have hmore : (Same.sum K.array K.here fuel e).more = 0 := by
        by_cases hm : (Same.sum K.array K.here fuel e).more = 0
        · exact hm
        · exact absurd (by simp [hm]) hne
      have hlen : (Same.sum K.array K.here fuel e).parts.length = w := by
        by_cases hl : (Same.sum K.array K.here fuel e).parts.length = w
        · exact hl
        · exact absurd (by simp [hl]) hne
      have view : Ode.own.contains f = true ∧ Ode.viewWidth f = w ∧ 0 < w := by
        by_cases h1 : f == ".u16"
        · cases eq_of_beq h1; subst hw_def; decide
        · by_cases h2 : f == ".u32"
          · cases eq_of_beq h2; subst hw_def; decide
          · by_cases h3 : f == ".u64"
            · cases eq_of_beq h3; subst hw_def; decide
            · exfalso; apply hw0; rw [← hw_def]; simp [h1, h2, h3]
      cases hlook : K.names.lookup x with
      | none => simp [hlook] at h
      | some mv =>
        cases mv with
        | array a aw =>
          cases aw with
          | zero => simp [hlook] at h
          | succ aw' =>
            cases aw' with
            | succ _ => simp [hlook] at h
            | zero =>
              simp only [hlook] at h
              split at h <;> cases h
              rename_i cond
              simp only [Bool.and_eq_true] at cond
              obtain ⟨hel, hall⟩ := cond
              obtain ⟨_, there, bs, xs, rfl, _, ha, len, dig⟩ := R.names hlook
              obtain ⟨l, k, d, hl, hk, k0, hdig, rfl⟩ := i.view view.1 (by omega)
              cases hl.name.symm.trans there
              rw [view.2.1] at hdig
              obtain ⟨_, hel', hsame⟩ := opt_any_some hel
              cases Kind.same_eq hsame
              have byte_val : ∀ (p : Nat) (b : Int), bs[p]? = some (.int b) → p < xs.length ∧ xs[p]? = some b := by
                intro p b hp
                have plt : p < bs.length := (List.getElem?_eq_some_iff.mp hp).1
                have plt' : p < xs.length := by omega
                have dp := dig p plt'
                simp only [Ode.digits] at dp
                rw [show (0 + 1) * p = p by omega, hp] at dp
                have : b = xs[p] % ((256 ^ 1 : Nat) : Int) := by have := Option.some.inj dp; omega
                have hxs := R.elements (fun h => by obtain ⟨u, eu, _⟩ := Kind.number h; exact ⟨u, eu⟩) hel' ha xs[p] (List.getElem_mem plt')
                obtain ⟨u, eu, ult⟩ := Kind.number hxs
                have hxs_eq : xs[p] = (u : Int) := Val.int.inj eu
                rw [hxs_eq] at this
                have hmod : (u : Int) % ((256 ^ 1 : Nat) : Int) = (u : Int) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ult)
                rw [hmod] at this
                exact ⟨plt', by simp [plt', hxs_eq, this]⟩
              have hperm : ∀ r < w, ∃ e', (((256 ^ r : Nat) : Int), e') ∈ (Same.sum K.array K.here fuel e).parts ∧ ∀ b : Int, bs[k.toNat + r]? = some (.int b) → Has defs E e' (.int b) := by
                intro r hr
                have h1 := List.all_eq_true.mp hall r (List.mem_range.mpr hr)
                obtain ⟨⟨coeff, p⟩, hmem, hp⟩ := List.any_eq_true.mp h1
                simp only [Bool.and_eq_true, beq_iff_eq] at hp
                obtain ⟨rfl, hp⟩ := hp
                cases p with
                | index a' j =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hp
                  obtain ⟨eqa, hsamej⟩ := hp
                  subst eqa
                  refine ⟨.index a' j, hmem, fun b hb => ?_⟩
                  obtain ⟨plt, hxs⟩ := byte_val (k.toNat + r) b hb
                  have hidx : Has defs E j (.int (k + r)) := by
                    by_cases hr0 : r = 0
                    · subst hr0
                      simp only [ite_true] at hsamej
                      obtain ⟨m, hm, hj⟩ := S hsamej hk; cases hm; simpa using hj
                    · simp only [hr0, ite_false] at hsamej
                      have hkadd : Is olds env (.bin "+" idx (.num (r : Int))) (.int (k + r)) := Ode.Value.bin hk (Ode.Value.num (Int.natCast_nonneg _)) rfl
                      obtain ⟨m, hm, hj⟩ := S hsamej hkadd; cases hm; exact hj
                  have hkr : (k + (r : Int)) = ((k.toNat + r : Nat) : Int) := by omega
                  rw [hkr] at hidx
                  have hget : xs[k.toNat + r] = b := by
                    have := List.getElem?_eq_some_iff.mp hxs
                    obtain ⟨_, heq⟩ := this; exact heq
                  exact ha.index hidx (by simp only [element, Int.natCast_nonneg, ite_true, Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem plt, Option.map_some, hget])
                | _ => simp at hp
              obtain ⟨ns, hns, htot⟩ := pow256_eq_digits hdig hlen hperm
              refine ⟨d, rfl, ?_⟩
              rw [Int.sub_zero]
              exact R.sum.mp ⟨ns, hns, by omega⟩
        | _ => simp [hlook] at h
  · cases h

/-- What is `natural` is not below 0. -/
theorem natural_right (R : Related K defs E env) : ∀ {e : Expr} {n : Int}, natural K e = true → Has defs E e (.int n) → 0 ≤ n := by
  have number {κ : Option Kind} (h : natural.number κ = true) {n : Int} (there : ∀ k, κ = some k → k.has (.int n) = true) : 0 ≤ n := by
    unfold natural.number at h
    split at h
    · obtain ⟨m, e, _⟩ := Kind.number (there _ rfl); cases e; exact Int.natCast_nonneg _
    · cases h
  have element_ {k : Nat} {a i : Expr} {n : Int} (ha : ∀ l, Has defs E a (.list l) → E.params[k]? = some (.list l) ∨ E.old[k]? = some (.list l)) (x : Has defs E (.index a i) (.int n))
      (h : (match K.takes[k]? with | some (.list _ k) => natural.number (some k) | _ => false) = true) : 0 ≤ n := by
    split at h
    · rename_i l κ hk
      unfold natural.number at h
      split at h
      · rename_i u e; cases e
        obtain ⟨l', j, ha', _, e⟩ := x.index_inv
        obtain ⟨vs, same, _, _⟩ := R.small hk _ (ha _ ha')
        cases same
        cases j with
        | int j =>
          simp only [element] at e
          split at e
          · obtain ⟨y, _, ey⟩ := List.mem_map.mp (List.mem_of_getElem? e); cases ey; exact Int.natCast_nonneg _
          · cases e
        | list js => simp only [element, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at e
        | _ => simp [element] at e
      · cases h
    · cases h
  intro e
  induction e with
  | num m => intro n _ x; cases x.unique (Has.num m); exact Int.natCast_nonneg _
  | len a =>
    intro n _ x
    obtain ⟨fuel, hf⟩ := x
    cases fuel with
    | zero => cases hf
    | succ fuel =>
      simp only [eval] at hf
      cases hev : eval defs fuel E a with
      | none => simp [hev] at hf
      | some v =>
        cases v <;> simp [hev] at hf
        cases hf; exact Int.natCast_nonneg _
  | param k => intro n h x; exact number (by simpa only [natural] using h) fun k hk => R.kinds hk (.inl x.param_inv)
  | old k => intro n h x; exact number (by simpa only [natural] using h) fun k hk => R.kinds hk (.inr x.old_inv)
  | result => intro n h x; exact number (by simpa only [natural] using h) fun k hk => by obtain ⟨v, hv, kv⟩ := R.result hk; cases hv.symm.trans x.result_inv; exact kv
  | index a i =>
    intro n h x
    cases a <;> simp only [natural, Bool.false_eq_true] at h
    · exact element_ (fun l hl => .inl hl.param_inv) x h
    · exact element_ (fun l hl => .inr hl.old_inv) x h
  | var k =>
    intro n h x
    simp only [natural, List.any_eq_true] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · rename_i m j
      cases eq_of_beq h
      obtain ⟨u, v, hu, hv, e⟩ := (R.given hg).2.op_inv (by decide) (by decide)
      cases hu.unique (Has.num m); cases hv.unique x
      simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at e
      omega
    · cases h
  | ite c a b _ iha ihb =>
    intro n h x
    simp only [natural, Bool.and_eq_true] at h
    obtain ⟨t, _, x⟩ := x.ite_inv
    cases t
    · exact ihb h.2 (by simpa using x)
    · exact iha h.1 (by simpa using x)
  | op o a b iha ihb =>
    intro n h x
    cases o <;> simp only [natural, Bool.and_eq_true, Bool.false_eq_true] at h
    case mod =>
      obtain ⟨u, v, _, _, e⟩ := x.op_inv (by decide) (by decide)
      cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq] at e
      split at e <;> cases e
      rename_i pos
      rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)]; exact Int.emod_nonneg _ (Int.ne_of_gt pos)
    all_goals
      obtain ⟨u, v, hu, hv, e⟩ := x.op_inv (by decide) (by decide)
      cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq] at e
      have a0 := iha h.1 hu; have b0 := ihb h.2 hv
    · cases e; omega
    · cases e; exact Int.mul_nonneg a0 b0
    · split at e <;> cases e
      rw [Int.fdiv_eq_ediv_of_nonneg _ b0]; exact Int.ediv_nonneg a0 b0
  | _ => intro n h; simp [natural] at h

/-- **What `fits` is a number of so many bytes.** -/
theorem fits_right : ∀ {fuel w : Nat} {K : Known} {E : Env} {e : Expr} {n : Int}, Related K defs E env → fits defs w fuel K e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < (256 ^ w : Nat) := by
  intro fuel
  induction fuel with
  | zero => intro w K E e n _ h; simp [fits] at h
  | succ fuel ih =>
    intro w K E e n R h x
    have of_kind {κ : Option Kind} (h : fits.kind w κ = true) {v : Val} (there : ∀ k, κ = some k → k.has v = true) (e : v = .int n) : 0 ≤ n ∧ n < (256 ^ w : Nat) := by
      unfold fits.kind at h
      split at h
      · rename_i u
        obtain ⟨m, rfl, lt⟩ := Kind.number (there _ rfl)
        cases e
        have := pow_le (of_decide_eq_true h)
        omega
      · cases h
    have element_ {k : Nat} {a i : Expr} (ha : ∀ l, Has defs E a (.list l) → E.params[k]? = some (.list l) ∨ E.old[k]? = some (.list l)) (x : Has defs E (.index a i) (.int n))
        (h : (match K.takes[k]? with | some (.list _ k) => fits.kind w (some k) | _ => false) = true) : 0 ≤ n ∧ n < (256 ^ w : Nat) := by
      split at h
      · rename_i l κ hk
        unfold fits.kind at h
        split at h
        · rename_i u e; cases e
          obtain ⟨l', j, ha', _, e⟩ := x.index_inv
          obtain ⟨vs, same, lt, _⟩ := R.small hk _ (ha _ ha')
          cases same
          cases j with
          | int j =>
            simp only [element] at e
            split at e
            · obtain ⟨y, hy, ey⟩ := List.mem_map.mp (List.mem_of_getElem? e)
              cases ey
              have := pow_le (of_decide_eq_true h); have := lt y hy
              omega
            · cases e
          | list js => simp only [element, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at e
          | _ => simp [element] at e
        · cases h
      · cases h
    have bits {a b : Expr} {o : Op} (ho : o = .xor ∨ o = .bitand ∨ o = .bitor) (h : (fits defs w fuel K a && fits defs w fuel K b) = true) (x : Has defs E (.op o a b) (.int n)) : 0 ≤ n ∧ n < (256 ^ w : Nat) := by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨u, v, hu, hv, e⟩ := x.op_inv (by rcases ho with rfl | rfl | rfl <;> decide) (by rcases ho with rfl | rfl | rfl <;> decide)
      have two : 256 ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]
      rcases ho with rfl | rfl | rfl <;> cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq] at e <;> split at e <;> cases e <;> rename_i u v c <;>
        (have a1 := (ih R h1 hu).2; have b1 := (ih R h2 hv).2; refine ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ?_⟩; rw [two] at a1 b1 ⊢)
      · exact Nat.xor_lt_two_pow (by omega) (by omega)
      · exact Nat.and_lt_two_pow _ (by omega)
      · exact Nat.or_lt_two_pow (by omega) (by omega)
    unfold fits at h
    replace h := Bool.or_eq_true_iff.mp h
    rcases h with h | h
    · replace h := Bool.or_eq_true_iff.mp h
      rcases h with h | h
      · replace h := Bool.or_eq_true_iff.mp h
        rcases h with h | h
        · cases hc : e.const with
          | none => simp [hc] at h
          | some c =>
            simp only [hc, Option.any_some, decide_eq_true_eq] at h
            cases x.unique (Expr.const_has hc)
            exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h⟩
        · obtain ⟨h4, h⟩ := Bool.and_eq_true_iff.mp h
          cases eq_of_beq h4
          cases ht : e.turned with
          | none => simp [ht] at h
          | some t =>
            obtain ⟨y, c⟩ := t
            have hy : fits defs 4 fuel K y = true := by rw [ht] at h; exact h
            obtain ⟨p, q, r, a, rfl, hp, hq, hr, one⟩ := turned_form ht
            exact turned_small hp hq hr one rfl (fun m hm => ih R hy hm) x
      · unfold isLeBytes at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨_, hle⟩, hmore⟩, hall⟩ := h
        obtain ⟨ns, hns, htot⟩ := R.sum.mpr x
        have hperm : ∀ k < (Same.sum K.array K.here fuel e).parts.length, ∃ p', (((256 ^ k : Nat) : Int), p') ∈ (Same.sum K.array K.here fuel e).parts ∧ ∀ v, Has defs E p' (.int v) → 0 ≤ v ∧ v < 256 := by
          intro k hk
          have h1 := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
          obtain ⟨⟨coeff, p⟩, hmem, hp⟩ := List.any_eq_true.mp h1
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨rfl, hp⟩ := hp
          cases p with
          | index a j =>
            obtain ⟨_, hel, hsame⟩ := opt_any_some hp
            cases Kind.same_eq hsame
            refine ⟨.index a j, hmem, fun v hv => ?_⟩
            obtain ⟨l, idx, hl, _, he⟩ := hv.index_inv
            obtain ⟨m', hk'⟩ := R.element hel hl
            obtain ⟨vs, e', small, _⟩ := Kind.numbers hk'
            cases e'
            cases idx with
            | int j' =>
              simp only [element] at he
              split at he
              · obtain ⟨u, hu, he'⟩ := List.mem_map.mp (List.mem_of_getElem? he)
                cases he'
                exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (small _ hu)⟩
              · cases he
            | list js => simp only [element, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at he
            | _ => simp [element] at he
          | _ => simp at hp
        obtain ⟨lo, hi⟩ := pow256_bound rfl hns hperm
        have hpow : (256 ^ (Same.sum K.array K.here fuel e).parts.length : Nat) ≤ 256 ^ w := pow_le hle
        rw [htot, hmore, Int.add_zero]
        exact ⟨lo, Int.lt_of_lt_of_le hi (Int.ofNat_le.mpr hpow)⟩
    · split at h
      · exact of_kind h (fun k hk => R.kinds hk (.inl x.param_inv)) rfl
      · exact of_kind h (fun k hk => R.kinds hk (.inr x.old_inv)) rfl
      · exact of_kind h (fun k hk => by obtain ⟨v, hv, kv⟩ := R.result hk; cases hv.symm.trans x.result_inv; exact kv) rfl
      · exact element_ (fun l hl => .inl hl.param_inv) x h
      · exact element_ (fun l hl => .inr hl.old_inv) x h
      · rename_i k j
        obtain ⟨l, idx, hl, _, he⟩ := x.index_inv
        unfold fits.kind at h
        cases hk : K.element (.here k) with
        | none => simp [hk] at h
        | some el =>
          cases el with
          | unsigned u =>
            simp only [hk, decide_eq_true_eq] at h
            obtain ⟨m', hk'⟩ := R.element hk hl
            obtain ⟨vs, e', small, _⟩ := Kind.numbers hk'
            cases e'
            cases idx with
            | int j' =>
              simp only [element] at he
              split at he
              · obtain ⟨q, hq, he'⟩ := List.mem_map.mp (List.mem_of_getElem? he)
                cases he'
                exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le (small _ hq) (pow_le h))⟩
              · cases he
            | list js => simp only [element, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at he
            | _ => simp [element] at he
          | _ => simp [hk] at h
      · rename_i a m
        cases hm : m.const with
        | none => simp [hm] at h
        | some c =>
          simp only [hm, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨u, v, hu, hv, e⟩ := x.op_inv (by decide) (by decide)
          cases hv.unique (Expr.const_has hm)
          cases u <;> simp only [Op.apply, reduceCtorEq] at e
          split at e <;> cases e
          rename_i u pos
          rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)]
          have := Int.emod_nonneg u (Int.ne_of_gt pos); have := Int.emod_lt_of_pos u pos
          omega
      · rename_i a b
        cases hb : b.const with
        | none => simp [hb] at h
        | some m =>
          simp only [hb, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨mpos, hall⟩ := h
          obtain ⟨u, _, hcond⟩ := List.any_eq_true.mp hall
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hle, hfit⟩ := hcond
          obtain ⟨va, vb, hva, hvb, he⟩ := x.op_inv (by decide) (by decide)
          cases hvb.unique (Expr.const_has hb)
          cases va <;> simp only [Op.apply, reduceCtorEq] at he
          split at he <;> cases he
          rename_i a' pos
          obtain ⟨a0, a1⟩ := ih R hfit hva
          obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le a0
          have ha' : a' < 256 ^ u := Int.ofNat_lt.mp a1
          have hdiv : a' / m < 256 ^ w := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le ha' hle)
          rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos)]
          exact ⟨Int.ediv_nonneg (Int.natCast_nonneg _) (Int.le_of_lt pos), by exact_mod_cast hdiv⟩
      · rename_i a x b
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hna, hnx⟩, hb⟩ := h
        cases hbc : b.const with
        | none => simp [hbc] at hb
        | some m =>
          simp only [hbc, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨mpos, hg⟩ := hb
          obtain ⟨g, mg, hgm⟩ := List.any_eq_true.mp hg
          cases g with
          | op o1 lhs top =>
            cases o1 <;> try cases hgm
            cases lhs with
            | op o2 a' rhs =>
              cases o2 <;> try cases hgm
              cases rhs with
              | op o3 hi b' =>
                cases o3 <;> try cases hgm
                simp only [Bool.and_eq_true, beq_iff_eq] at hgm
                obtain ⟨⟨⟨rfl, rfl⟩, htop⟩, hlt⟩ := hgm
                cases htc : top.const with
                | none => simp [htc] at htop
                | some tval =>
                  simp only [htc, Option.any_some, decide_eq_true_eq] at htop
                  have mpos' : (0 : Int) < m := Int.natCast_pos.mpr mpos
                  obtain ⟨va, vdiv, hva, hvdiv, hadd⟩ := x.op_inv (by decide) (by decide)
                  obtain ⟨vx, vb, hvx, hvb, hdiv⟩ := hvdiv.op_inv (by decide) (by decide)
                  cases hvb.unique (Expr.const_has hbc)
                  cases vx <;> simp only [Op.apply, mpos', ite_true, reduceCtorEq] at hdiv
                  cases hdiv
                  rename_i vx'
                  cases va <;> simp only [Op.apply, reduceCtorEq] at hadd
                  cases hadd
                  rename_i va'
                  have ha0 : 0 ≤ va' := natural_right R hna hva
                  have hx0 : 0 ≤ vx' := natural_right R hnx hvx
                  have hg_has := (R.given mg).2
                  obtain ⟨vlhs, vtop, hvlhs, hvtop, hltg⟩ := hg_has.op_inv (by decide) (by decide)
                  cases hvtop.unique (Expr.const_has htc)
                  obtain ⟨va2, vd2, hva2, hvd2, hadd2⟩ := hvlhs.op_inv (by decide) (by decide)
                  cases hva.unique hva2
                  obtain ⟨vhi, vb2, hvhi, hvb2, hdiv2⟩ := hvd2.op_inv (by decide) (by decide)
                  cases hvb.unique hvb2
                  cases vhi <;> simp only [Op.apply, mpos', ite_true, reduceCtorEq] at hdiv2
                  cases hdiv2
                  rename_i vhi'
                  cases hadd2
                  simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hltg
                  have hlt_has := (R.given (List.contains_iff_mem.mp hlt)).2
                  obtain ⟨vx2, vhi2, hvx2, hvhi2, hlt_ok⟩ := hlt_has.op_inv (by decide) (by decide)
                  cases hvx.unique hvx2; cases hvhi.unique hvhi2
                  simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hlt_ok
                  obtain ⟨vxN, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
                  obtain ⟨vhiN, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ vhi' by omega)
                  have hdiv_le : vxN / m ≤ vhiN / m := Nat.div_le_div_right (by omega)
                  have hf1 : Int.fdiv (vxN : Int) (m : Int) = ((vxN / m : Nat) : Int) := by
                    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt mpos')]; rfl
                  have hf2 : Int.fdiv (vhiN : Int) (m : Int) = ((vhiN / m : Nat) : Int) := by
                    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt mpos')]; rfl
                  have hge0 : (0 : Int) ≤ ((vxN / m : Nat) : Int) := Int.natCast_nonneg _
                  rw [hf1] at *
                  rw [hf2] at hltg
                  omega
              | _ => simp at hgm
            | _ => simp at hgm
          | _ => simp at hgm
      · exact bits (.inl rfl) h x
      · exact bits (.inr (.inl rfl)) h x
      · exact bits (.inr (.inr rfl)) h x
      · rename_i c a b
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨t, _, x⟩ := x.ite_inv
        cases t
        · exact ih R h2 (by simpa using x)
        · exact ih R h1 (by simpa using x)
      · rename_i k
        obtain ⟨e, he, hv⟩ := x.here_inv
        rw [R.here] at he
        simp only [he, Option.any_some] at h
        exact ih R.closed h hv
      · rename_i k args
        split at h
        · rename_i d as hd has
          obtain ⟨b, hb, h⟩ : ∃ b, d.body.put as = some b ∧ fits defs w fuel K b = true := by
            cases hb : d.body.put as with
            | none => simp [hb] at h
            | some b => exact ⟨b, rfl, by simpa [hb] using h⟩
          obtain ⟨d', vs, hd', hargs, hbody⟩ := x.use_inv
          cases hd.symm.trans hd'
          exact ih R h ((Expr.put_iff (Expr.toList_inv has hargs) hb).2 _ hbody)
        · cases h
      · cases h

/-- The value of a part of a number there, which may stand for what it is here. -/
def _root_.Accord.Same.Part.Is (olds : List Def) (env : List (String × Ode.Val)) (defs : List Definition) (E : Env) : Part → Ode.Val → Prop
  | .inl s, v => Accord.Is olds env s v
  | .inr e, v => ∃ n : Int, v = .int n ∧ Has defs E e (.int n)

abbrev Parts (olds : List Def) (env : List (String × Ode.Val)) (defs : List Definition) (E : Env) (l : List (Int × Part)) (vs : List Ode.Val) : Prop := Each (fun p v => p.2.Is olds env defs E v) l vs

/-- A value there is what its sum comes to, where the parts are numbers. -/
def There (olds : List Def) (env : List (String × Ode.Val)) (defs : List Definition) (E : Env) (s : Sum Part) (v : Ode.Val) : Prop :=
  ∃ vs, Parts olds env defs E s.parts vs ∧ ∀ ms : List Int, vs = ms.map .int → v = .int (total s.parts ms + s.more)

theorem There.one {s : SExpr} {v : Ode.Val} (i : Is olds env s v) : There olds env defs E (.one (.inl s)) v :=
  ⟨[v], .cons i .nil, fun ms h => by
    obtain ⟨m, rfl⟩ : ∃ m, ms = [m] := List.length_eq_one_iff.mp (by simpa using (congrArg List.length h).symm)
    simpa [total, Sum.one] using h⟩

/-- What a name stands for. -/
theorem There.named (R : Related K defs E env) {fuel : Nat} {e : Expr} {n c : Int} (h : Has defs E e (.int (n - c))) : There olds env defs E (sumThere.named K fuel e c) (.int n) := by
  obtain ⟨ns, all, tot⟩ := (R.sum (fuel := fuel)).mpr h
  have each : ∀ {l : List (Int × Expr)} {ns : List Int}, Each (fun p n => Has defs E p.2 (.int n)) l ns → Parts olds env defs E (l.map fun (k, e) => (k, .inr e)) (ns.map .int) ∧ ∀ ms, total (l.map fun (k, e) => (k, (.inr e : Part))) ms = total l ms := by
    intro l ns h
    induction h with
    | nil => exact ⟨.nil, fun ms => by simp [total]⟩
    | cons h _ ih => exact ⟨.cons ⟨_, rfl, h⟩ ih.1, fun ms => by cases ms <;> simp [total, ih.2]⟩
  obtain ⟨e1, e2⟩ := each all
  refine ⟨_, e1, fun ms h => ?_⟩
  have same : ns = ms := (List.map_inj_right (fun a b h => Ode.Val.int.inj h)).mp h
  subst same
  simp only [sumThere.named, e2, Ode.Val.int.injEq]; omega

theorem There.plus {a b : Sum Part} {u v : Ode.Val} (ha : There olds env defs E a u) (hb : There olds env defs E b v) :
    ∃ vs, Parts olds env defs E (a.plus b).parts vs ∧ ∀ ms : List Int, vs = ms.map .int → ∃ n m, u = .int n ∧ v = .int m ∧ n + m = total (a.plus b).parts ms + (a.plus b).more := by
  obtain ⟨v1, h1, o1⟩ := ha; obtain ⟨v2, h2, o2⟩ := hb
  refine ⟨v1 ++ v2, h1.append h2, fun ms h => ?_⟩
  obtain ⟨m1, m2, rfl, e1, e2⟩ := List.append_eq_map_iff.mp h
  refine ⟨_, _, o1 m1 e1.symm, o2 m2 e2.symm, ?_⟩
  simp only [Sum.plus]
  rw [total_append (by rw [h1.len, ← e1]; simp)]; omega

theorem There.times {k : Int} {a : Sum Part} {u : Ode.Val} (ha : There olds env defs E a u) :
    ∃ vs, Parts olds env defs E (a.times k).parts vs ∧ ∀ ms : List Int, vs = ms.map .int → ∃ n, u = .int n ∧ k * n = total (a.times k).parts ms + (a.times k).more := by
  obtain ⟨vs, h, o⟩ := ha
  exact ⟨vs, (Each.scaled (R := fun (p : Part) v => p.Is olds env defs E v)).mpr h, fun ms e => ⟨_, o ms e, by simp only [Sum.times, total_times, Int.mul_add]⟩⟩

theorem There.less {a b : Sum Part} {u v : Ode.Val} (ha : There olds env defs E a u) (hb : There olds env defs E b v) :
    ∃ vs, Parts olds env defs E (a.less b).parts vs ∧ ∀ ms : List Int, vs = ms.map .int → ∃ n m, u = .int n ∧ v = .int m ∧ n - m = total (a.less b).parts ms + (a.less b).more := by
  obtain ⟨v1, h1, o1⟩ := ha; obtain ⟨v2, h2, o2⟩ := hb.times (k := -1)
  refine ⟨v1 ++ v2, h1.append h2, fun ms h => ?_⟩
  obtain ⟨m1, m2, rfl, e1, e2⟩ := List.append_eq_map_iff.mp h
  obtain ⟨m, e3, e4⟩ := o2 m2 e2.symm
  refine ⟨_, m, o1 m1 e1.symm, e3, ?_⟩
  simp only [Sum.less, Sum.plus]
  rw [total_append (by rw [h1.len, ← e1]; simp)]; omega

/-- **And so is a value of the restated contract.** -/
theorem Related.sumThere (R : Related K defs E env) {fuel : Nat} : ∀ {s : SExpr} {v : Ode.Val}, Is olds env s v → There olds env defs E (Same.sumThere K fuel s) v := by
  intro s
  fun_induction Same.sumThere K fuel s with
  | case1 n => intro v i; exact ⟨[], .nil, fun ms h => by rw [i.num.1]; cases ms <;> simp [total] at h ⊢⟩
  | case2 x e c hx => intro v i; obtain ⟨_, there, n, rfl, hn⟩ := R.names hx; cases i.name.symm.trans there; exact .named R hn
  | case3 x _ => intro v i; exact .one i
  | case4 f x a w hx c =>
    intro v i
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨rfl, rfl⟩ := c
    obtain ⟨_, there, bs, vs, rfl, _, has, len, _⟩ := R.names hx
    obtain ⟨l, hl, rfl⟩ := i.len
    cases hl.name.symm.trans there
    rw [len, Nat.one_mul]
    exact .named R (by rw [Int.sub_zero]; simpa using has.len)
  | case5 => intro v i; exact .one i
  | case6 => intro v i; exact .one i
  | case7 o a b ho iha ihb =>
    intro v i
    cases eq_of_beq ho
    obtain ⟨x, y, hx, hy, e⟩ := i.bin
    obtain ⟨vs, hvs, out⟩ := (iha hx).plus (ihb hy)
    refine ⟨vs, hvs, fun ms h => ?_⟩
    obtain ⟨n, m, rfl, rfl, tot⟩ := out ms h
    rw [← tot]; simpa [Ode.binop] using e.symm
  | case8 o a b _ ho iha ihb =>
    intro v i
    cases eq_of_beq ho
    obtain ⟨x, y, hx, hy, e⟩ := i.bin
    obtain ⟨vs, hvs, out⟩ := (iha hx).less (ihb hy)
    refine ⟨vs, hvs, fun ms h => ?_⟩
    obtain ⟨n, m, rfl, rfl, tot⟩ := out ms h
    simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
    split at e <;> cases e
    rw [← tot]
  | case9 o a b _ _ ho n hn iha =>
    intro v i
    cases eq_of_beq ho; cases literal_num hn
    obtain ⟨x, y, hx, hy, e⟩ := i.bin
    cases hy.num.1
    obtain ⟨vs, hvs, out⟩ := (iha hx).times (k := n)
    refine ⟨vs, hvs, fun ms h => ?_⟩
    obtain ⟨m, rfl, tot⟩ := out ms h
    rw [← tot, Int.mul_comm]; simpa [Ode.binop] using e.symm
  | case10 o a b _ _ ho n _ hn ihb =>
    intro v i
    cases eq_of_beq ho; cases literal_num hn
    obtain ⟨x, y, hx, hy, e⟩ := i.bin
    cases hx.num.1
    obtain ⟨vs, hvs, out⟩ := (ihb hy).times (k := n)
    refine ⟨vs, hvs, fun ms h => ?_⟩
    obtain ⟨m, rfl, tot⟩ := out ms h
    rw [← tot]; simpa [Ode.binop] using e.symm
  | case11 => intro v i; exact .one i
  | case12 o _ _ _ ho f x m a w hx c =>
    intro v i
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    obtain ⟨⟨rfl, rfl⟩, pos⟩ := c
    cases eq_of_beq ho
    obtain ⟨y, z, hy, hz, e⟩ := i.bin
    cases hz.num.1
    obtain ⟨_, there, bs, vs, rfl, _, has, len, _⟩ := R.names hx
    obtain ⟨l, hl, rfl⟩ := hy.len
    cases hl.name.symm.trans there
    obtain rfl : v = .int vs.length := by
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
      rw [if_pos (by omega)] at e
      injection e with e; rw [← e, len, Int.natCast_mul, Int.mul_ediv_cancel_left _ (by omega)]
    exact .named R (by rw [Int.sub_zero]; simpa using has.len)
  | case13 => intro v i; exact .one i
  | case14 => intro v i; exact .one i
  | case15 => intro v i; exact .one i
  | case16 => intro v i; exact .one i
  | case17 => intro v i; exact .one i

theorem take_right {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) {k : Int} {e : Expr} : ∀ {m m' : List (Int × Part)} {vs : List Ode.Val} {c : Int}, take off k e m = some (c, m') → Parts olds env defs E m vs →
    ∃ (n : Int) (vs' : List Ode.Val), Has defs E e (.int (n - c)) ∧ Parts olds env defs E m' vs' ∧ ∀ ms' : List Int, vs' = ms'.map .int → ∃ ms : List Int, vs = ms.map .int ∧ total m ms = k * n + total m' ms'
  | [], _, _, _, h, _ => by simp [take] at h
  | (j, s) :: m, m', _, c, h, .cons (b := v) (bs := vs) i t => by
    unfold take at h
    split at h
    · rename_i c' hc
      cases h
      split at hc
      · rename_i hj
        cases eq_of_beq hj
        obtain ⟨n, rfl, hn⟩ : ∃ n : Int, v = .int n ∧ Has defs E e (.int (n - c)) := by
          unfold Same.one at hc
          split at hc
          · exact O hc i
          · split at hc <;> cases hc
            rename_i x e'
            obtain ⟨n, rfl, hn⟩ := i
            exact ⟨n, rfl, by rw [Int.sub_zero, eq_of_beq e']; exact hn⟩
        exact ⟨n, vs, hn, t, fun ms' e => ⟨n :: ms', by rw [e]; rfl, rfl⟩⟩
      · cases hc
    · obtain ⟨⟨c', m1⟩, h1, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨n, vs', hn, t', out⟩ := take_right O h1 t
      refine ⟨n, v :: vs', hn, .cons i t', fun ms' e => ?_⟩
      obtain ⟨x, ms1, rfl, e1, e2⟩ := List.map_eq_cons_iff.mp e.symm
      obtain ⟨ms, e3, tot⟩ := out ms1 e2.symm
      exact ⟨x :: ms, by rw [e3, ← e1]; rfl, by simp only [total]; omega⟩

/-- **Where the parts are paired, the one sum is so much more than the other.** -/
theorem paired_right {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) :
    ∀ {l : List (Int × Expr)} {m : List (Int × Part)} {C : Int} {vs : List Ode.Val}, paired off l m = some C → Parts olds env defs E m vs →
      ∃ ms ns : List Int, vs = ms.map .int ∧ Each (fun p n => Has defs E p.2 (.int n)) l ns ∧ total l ns = total m ms - C
  | [], [], C, _, h, .nil => by cases h; exact ⟨[], [], rfl, .nil, rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | (k, e) :: l, m, C, vs, h, i => by
    unfold paired at h
    obtain ⟨⟨c, m'⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨C', hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, vs', hn, i', out⟩ := take_right O ht i
    obtain ⟨ms', ns, e1, hl, tot⟩ := paired_right O hp i'
    obtain ⟨ms, e2, tot'⟩ := out ms' e1
    exact ⟨ms, (n - c) :: ns, e2, .cons hn hl, by simp only [total, Int.mul_sub]; omega⟩

theorem over_right {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) {s : Sum Part} {e : Sum Expr} {c : Int}
    (h : s.over off e = some c) {vs : List Ode.Val} (i : Parts olds env defs E s.parts vs) : ∃ ms : List Int, vs = ms.map .int ∧ Comes defs E e (total s.parts ms + s.more - c) := by
  obtain ⟨C, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ms, ns, e1, hl, tot⟩ := paired_right O hp i
  exact ⟨ms, e1, ns, hl, by omega⟩

/-- What `placed` finds is an element of an array, and the number that its bytes are. -/
theorem placed_right (R : Related K defs E env) {same : Expr → SExpr → Bool} (S : Right defs E olds env same) {e : Expr} {s : SExpr} {w : Nat} {v : Ode.Val} (h : placed K same e s = some w) (i : Is olds env s v) :
    ∃ (a j : Expr) (xs : List Int) (x : Int), e = .index a j ∧ Has defs E a (.list (xs.map .int)) ∧ x ∈ xs ∧ Has defs E e (.int x) ∧ v = .int (x % ((256 ^ w : Nat) : Int)) := by
  unfold placed at h
  split at h
  · rename_i a j x i'
    split at h <;> cases h
    rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨_, there, bs, xs, rfl, _, ha, len, dig⟩ := R.names c.1
    obtain ⟨l, k, hl, hk, k0, e⟩ := i.index
    cases hl.name.symm.trans there
    obtain ⟨n, same, hn⟩ := S c.2 hk
    cases same
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have lt : k.toNat < xs.length := by omega
    have d := dig k.toNat lt
    simp only [Ode.digits, Nat.one_mul, e] at d
    split at d
    · rename_i y more hy hm
      cases hy; cases hm
      have : y = xs[k.toNat] % ((256 ^ 1 : Nat) : Int) := by have := Option.some.inj d; omega
      exact ⟨a, j, xs, xs[k.toNat], rfl, ha, List.getElem_mem lt, ha.index hn (by simp [element, k0, lt]), by rw [this]⟩
    · cases d
  · rename_i a j f x i'
    split at h
    · rename_i a' w' hw
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true] at c
      obtain ⟨⟨ea, hf⟩, at_⟩ := c
      cases eq_of_beq ea
      have view : Ode.own.contains f = true ∧ Ode.viewWidth f = w ∧ 0 < w := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> decide
      obtain ⟨own, width, pos⟩ := view
      obtain ⟨_, there, bs, xs, rfl, _, ha, len, dig⟩ := R.names hw
      obtain ⟨l, k, d, hl, hk, k0, e, rfl⟩ := i.view own (by omega)
      cases hl.name.symm.trans there
      rw [width] at e
      -- the element that is read, and that its number has the value on the other side
      obtain ⟨m, km, hm⟩ : ∃ m : Nat, k = ((w * m : Nat) : Int) ∧ Has defs E j (.int m) := by
        unfold placed.at_ at at_
        rcases Bool.or_eq_true_iff.mp at_ with h | h
        · split at h
          · cases hc : j.const with
            | none => simp [hc] at h
            | some c =>
              simp only [hc, Option.any_some, beq_iff_eq] at h
              cases hk.num.1
              exact ⟨c, h, Expr.const_has hc⟩
          · cases h
        · split at h
          · rename_i o n i''
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
            obtain ⟨u, t, hu, ht, hv⟩ := hk.bin
            cases hu.num.1
            obtain ⟨n, rfl, hn⟩ := S hs ht
            have hv : (w : Int) * n = k := by
              simpa only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Ode.Val.int.injEq] using hv
            have n0 : 0 ≤ n := by
              rcases Int.lt_or_le n 0 with neg | ok
              · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < w by omega) neg; omega
              · exact ok
            obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le n0
            exact ⟨n, by rw [← hv]; rfl, hn⟩
          · cases h
      subst km
      rw [Int.toNat_natCast] at e
      have fit := digits_fit e pos
      have lt : m < xs.length := by
        rcases Nat.lt_or_ge m xs.length with h | h
        · exact h
        · have := Nat.mul_le_mul_left w h; omega
      cases (dig m lt).symm.trans e
      exact ⟨a, j, xs, xs[m], rfl, ha, List.getElem_mem lt, ha.index hm (by simp [element, lt]), rfl⟩
    · cases h
  · cases h

/-- A number with a sign is what its bytes are, read with a sign. -/
theorem signed_bytes {w n : Nat} {x : Int} (k : (Kind.signed w).has (.int x) = true) (hn : x % ((256 ^ w : Nat) : Int) = n) : signedOf w (n % 256 ^ w) = x := by
  have pos : 0 < 256 ^ w := Nat.pow_pos (by decide)
  unfold Kind.has at k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  have cast : (256 : Int) ^ w = ((256 ^ w : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  rw [cast] at k
  unfold signedOf
  rw [cast]
  generalize 256 ^ w = m at *
  have small : n < m := by have := Int.emod_lt_of_pos x (show (0 : Int) < m by omega); omega
  rw [Nat.mod_eq_of_lt small]
  rcases Int.lt_or_le x 0 with neg | no
  · have e : x % (m : Int) = x + m := by rw [Int.emod_eq_add_self_emod]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e] at hn
    rw [ite_eq_right (by omega)]; omega
  · rw [Int.emod_eq_of_lt no (by omega)] at hn
    rw [ite_eq_left (by omega)]; omega

theorem place_right (R : Related K defs E env) {same : Expr → SExpr → Bool} (S : Right defs E olds env same) : Shift defs E olds env (place K same) := by
  intro e s c v h i
  unfold place at h
  split at h
  · rename_i a j
    split at h
    · rename_i w hel
      split at h <;> cases h
      rename_i p
      obtain ⟨_, _, xs, x, e, ha, mem, has, rfl⟩ := placed_right R S (eq_of_beq p) i
      cases e
      obtain ⟨n, e, lt⟩ := Kind.number (R.elements (fun h => by obtain ⟨n, e, _⟩ := Kind.number h; exact ⟨n, e⟩) hel ha x mem)
      cases e
      exact ⟨_, rfl, by rw [Int.sub_zero, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr lt)]; exact has⟩
    · rename_i w hel
      -- what so many more is than the number in the bytes
      have up {t : SExpr} {y : Ode.Val} (p : placed K same (.index a j) t = some w) (hy : Is olds env t y) : ∃ n : Nat, y = .int n ∧ Has defs E (.index a j) (.int (signedOf w (n % 256 ^ w))) := by
        obtain ⟨_, _, xs, x, e, ha, mem, has, rfl⟩ := placed_right R S p hy
        cases e
        have pos : 0 < 256 ^ w := Nat.pow_pos (by decide)
        have := Int.emod_nonneg x (show ((256 ^ w : Nat) : Int) ≠ 0 by omega)
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le this
        exact ⟨n, by rw [hn], by rw [signed_bytes (R.elements Kind.signed_number hel ha x mem) hn]; exact has⟩
      split at h
      · split at h <;> cases h
        rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, w8⟩, rfl⟩, two⟩, p⟩ := c
        obtain ⟨y, z, hy, hz, hv⟩ := i.bin
        cases hz.num.1
        obtain ⟨y, z, hy, hz, hu⟩ := hy.bin
        cases hz.num.1
        obtain ⟨n, rfl, hn⟩ := up p hy
        cases binop_wrap hu
        obtain ⟨_, rfl⟩ := binop_mod hv
        exact ⟨_, rfl, by rw [Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 256 (of_decide_eq_true w8))), signed_up two]; exact hn⟩
      · split at h <;> cases h
        rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨⟨⟨rfl, rfl⟩, two⟩, p⟩ := c
        obtain ⟨y, z, hy, hz, hv⟩ := i.bin
        cases hz.num.1
        obtain ⟨n, rfl, hn⟩ := up p hy
        cases binop_wrap hv
        exact ⟨_, rfl, by rw [signed_up two]; exact hn⟩
      · cases h
    · cases h
  · cases h

theorem met_true {as : List Expr} {vs : List Val} {names : List Expr} (f : Each (fun a v => Has defs E a v) as vs) {r : Expr} (h : unfolded.met (r.put as) = true) :
    True' defs { params := vs, names := names } r := by
  cases hp : r.put as with
  | none => simp [hp, unfolded.met] at h
  | some b =>
    rw [hp] at h
    refine (Expr.put_iff f hp).1 _ ?_
    unfold unfolded.met at h
    split at h
    · rename_i a c eq; cases eq
      split at h
      · rename_i x y hx hy
        exact (Expr.const_has hx).op (Expr.const_has hy) (by simp only [Op.apply]; have := of_decide_eq_true h; simp [this])
      · cases h
    · rename_i a c eq; cases eq
      split at h
      · rename_i x y hx hy
        exact (Expr.const_has hx).op (Expr.const_has hy) (by simp only [Op.apply]; have := of_decide_eq_true h; simp [this])
      · cases h
    · cases h

/-- A number that is not below zero and below 256 ** w is an unsigned number of w bytes. -/
theorem unsigned_has {w : Nat} {n : Int} (h0 : 0 ≤ n) (h1 : n < 256 ^ w) : (Kind.unsigned w).has (.int n) = true := by
  simp [Kind.has, h0, h1]

/-- What is calculated with has a number. -/
theorem calculates_has {as : List Expr} {i : Nat} : ∀ {b b' : Expr} {v : Val}, calculates i b = true → b.put as = some b' → Has defs E b' v →
    ∃ a n, as[i]? = some a ∧ Has defs E a (.int n) := by
  intro b
  induction b with
  | op o x y ihx ihy =>
    intro b' v h hp hv
    simp only [Expr.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨x', hx, y', hy, e⟩ := hp; cases e
    simp only [calculates, Bool.and_eq_true] at h
    obtain ⟨ho, h⟩ := h
    have plain : o ≠ .and ∧ o ≠ .or := by cases o <;> simp at ho ⊢
    obtain ⟨u, w, hu, hw, e⟩ := hv.op_inv plain.1 plain.2
    have ints : (∃ n, u = .int n) ∧ ∃ n, w = .int n := by
      cases o <;> simp only [Bool.false_eq_true] at ho <;> cases u <;> cases w <;> simp [Op.apply] at e ⊢
    obtain ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩ := ints
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | h) | h
    · exact ⟨x', n, hx, hu⟩
    · exact ⟨y', m, hy, hw⟩
    · exact ihx h hx hu
    · exact ihy h hy hw
  | _ => intro b' v h; simp [calculates] at h

theorem unfolded_right (R : Related K defs E env) {same : Expr → SExpr → Bool} (S : Right defs E olds env same) {word : Expr → Bool} (W : ∀ {e : Expr} {n : Int}, word e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < 4294967296) :
    Right defs E olds env (unfolded defs K word same) := by
  intro e s v h i
  unfold unfolded at h
  split at h
  · rename_i k args
    split at h
    · rename_i d as hd has
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hl, hn⟩, hr⟩, hk⟩, hb⟩ := h
      split at hb
      · rename_i b hput
        obtain ⟨n, rfl, hn'⟩ := S hb i
        -- each argument has a value, of the kind that the definition names
        have one : ∀ x ∈ d.params.zip as, ∃ v, Has defs E x.2 v ∧ x.1.has v = true := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have h := List.all_eq_true.mp hk ((d.params.zip as)[j], j) (by
            rw [List.mem_iff_getElem]; exact ⟨j, by simpa using hj, by simp⟩)
          have there : as[j]? = some (d.params.zip as)[j].2 := by
            have : j < as.length := by simp at hj; omega
            simp [this]
          generalize (d.params.zip as)[j] = x at h there
          obtain ⟨k, a⟩ := x
          dsimp only at h there ⊢
          split at h
          · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
            exact ⟨_, Expr.const_has hc, by simp [Kind.has]⟩
          · simp only [Bool.and_eq_true] at h
            obtain ⟨a', m, ha, hm⟩ := calculates_has h.2 hput hn'
            cases there.symm.trans ha
            obtain ⟨n0, n1⟩ := W h.1 hm
            exact ⟨_, hm, unsigned_has n0 n1⟩
          · rename_i n' el'
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨ha, hel⟩ := h
            obtain ⟨xs, hxs, _⟩ := R.array ha
            obtain ⟨el'', hel'', hsame⟩ := opt_any_some hel
            cases Kind.same_eq hsame
            have hwidth : (Kind.list n' el').has (.list (xs.map .int)) = true := by
              unfold Known.array at ha
              split at ha
              · rename_i kp
                simp only [Known.element] at hel''
                unfold Known.array.elements at ha
                split at ha <;> cases ha <;> (rename_i e; rw [e] at hel''; cases hel''; exact R.kinds e (.inl hxs.param_inv))
              · rename_i ko
                split at ha
                · simp only [Known.element] at hel''
                  unfold Known.array.elements at ha
                  split at ha <;> cases ha <;> (rename_i e; rw [e] at hel''; cases hel''; exact R.kinds e (.inr hxs.old_inv))
                · cases ha
              · rename_i kk
                obtain ⟨⟨k', m', w'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp ha
                simp only [Known.element, hf, Option.map_some, Option.some.injEq] at hel''
                cases hel''
                have hfk : k' = kk := eq_of_beq (by simpa using List.find?_some hf)
                subst hfk
                obtain ⟨ds, hd, len, small⟩ := R.hereArr (List.mem_of_find?_eq_some hf)
                rw [hxs.unique hd]
                simp only [Kind.has, List.length_map, len, beq_self_eq_true, Bool.true_and]
                exact hasAll_unsigned small
              · cases ha
            exact ⟨_, hxs, hwidth⟩
          · cases h
        have given : ∀ (ks : List Kind) (as : List Expr), ks.length = as.length → (∀ x ∈ ks.zip as, ∃ v, Has defs E x.2 v ∧ x.1.has v = true) →
            ∃ vs, Each (fun a v => Has defs E a v) as vs ∧ ks.length = vs.length ∧ ∀ x ∈ ks.zip vs, x.1.has x.2 = true := by
          intro ks
          induction ks with
          | nil => intro as hl _; cases as with | nil => exact ⟨[], .nil, rfl, by simp⟩ | cons _ _ => simp at hl
          | cons k ks ih =>
            intro as hl h
            cases as with
            | nil => simp at hl
            | cons a as =>
              obtain ⟨vs, f, len, fit⟩ := ih as (by simpa using hl) fun x hx => h x (by simp [hx])
              obtain ⟨v, hv, kv⟩ := h (k, a) (by simp)
              refine ⟨v :: vs, .cons hv f, by simp [len], fun x hx => ?_⟩
              simp only [List.zip_cons_cons, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact kv
              · exact fit x hx
        obtain ⟨vs, f, len, fit⟩ := given d.params as hl one
        refine ⟨n, rfl, Has.use hd (Expr.toList_has has f) len fit (fun r hr' => ?_) ((Expr.put_iff f hput).1 _ hn')⟩
        exact met_true f (List.all_eq_true.mp hr r hr')
      · cases hb
    · cases h
  · cases h

/-! ## What has a value -/

theorem Has.and_ {a b : Expr} {x y : Bool} (ha : Has defs E a (.bool x)) (hb : x = true → Has defs E b (.bool y)) : Has defs E (.op .and a b) (.bool (x && y)) := by
  cases x with
  | false => obtain ⟨n, hn⟩ := ha; exact ⟨n + 1, by simp only [eval, hn, both, Bool.false_and]⟩
  | true =>
    obtain ⟨n, h1, h2⟩ := ha.together (hb rfl)
    exact ⟨n + 1, by simp only [eval, h1, h2, Bool.true_and]; cases y <;> rfl⟩

theorem Has.or_ {a b : Expr} {x y : Bool} (ha : Has defs E a (.bool x)) (hb : x = false → Has defs E b (.bool y)) : Has defs E (.op .or a b) (.bool (x || y)) := by
  cases x with
  | true => obtain ⟨n, hn⟩ := ha; exact ⟨n + 1, by simp only [eval, hn, either, Bool.true_or]⟩
  | false =>
    obtain ⟨n, h1, h2⟩ := ha.together (hb rfl)
    exact ⟨n + 1, by simp only [eval, h1, h2, Bool.false_or]; cases y <;> rfl⟩

/-- One side settles it, whatever the other side is. -/
theorem Has.and_false {a b : Expr} (h : Has defs E a (.bool false) ∨ Has defs E b (.bool false)) : Has defs E (.op .and a b) (.bool false) := by
  rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨n + 1, by simp only [eval, hn, both]⟩
  · exact ⟨n + 1, by simp only [eval, hn]; unfold both; split <;> simp_all⟩

theorem Has.or_true {a b : Expr} (h : Has defs E a (.bool true) ∨ Has defs E b (.bool true)) : Has defs E (.op .or a b) (.bool true) := by
  rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨n + 1, by simp only [eval, hn, either]⟩
  · exact ⟨n + 1, by simp only [eval, hn]; unfold either; split <;> simp_all⟩

theorem Has.and_inv {a b : Expr} (h : Has defs E (.op .and a b) (.bool true)) : Has defs E a (.bool true) ∧ Has defs E b (.bool true) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  unfold both at hn
  split at hn <;> first | cases hn; done | exact ⟨⟨n, by assumption⟩, ⟨n, by assumption⟩⟩ | cases hn

theorem Has.or_inv {a b : Expr} (h : Has defs E (.op .or a b) (.bool false)) : Has defs E a (.bool false) ∧ Has defs E b (.bool false) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  unfold either at hn
  split at hn <;> first | cases hn; done | exact ⟨⟨n, by assumption⟩, ⟨n, by assumption⟩⟩ | cases hn

/-- What `known` lists is true. -/
theorem known_right : ∀ {e : Expr} {yes : Bool}, Has defs E e (.bool yes) → ∀ g ∈ e.known yes, Has defs E g (.bool true) := by
  have self {e : Expr} (h : Has defs E e (.bool true)) : ∀ g ∈ [e], Has defs E g (.bool true) := fun g m => by rw [List.mem_singleton.mp m]; exact h
  intro e
  induction e with
  | not a ih =>
    intro yes h
    obtain ⟨b, e, h'⟩ := h.not_inv
    cases e
    simpa [Expr.known] using ih h'
  | op o a b iha ihb =>
    intro yes h
    cases yes with
    | true =>
      cases o
      case and =>
        obtain ⟨h1, h2⟩ := h.and_inv
        intro g m
        simp only [Expr.known, List.mem_append] at m
        exact m.elim (iha h1 g) (ihb h2 g)
      all_goals simp only [Expr.known]; exact self h
    | false =>
      have lt {a b : Expr} {o o' : Op} (h : Has defs E (.op o a b) (.bool false)) (ho : o = .lt ∧ o' = .le ∨ o = .le ∧ o' = .lt) : Has defs E (.op o' b a) (.bool true) := by
        obtain ⟨u, v, hu, hv, e⟩ := h.op_inv (by rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) (by rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
        refine hv.op hu ?_
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq, Option.some.injEq, Val.bool.injEq, decide_eq_false_iff_not, decide_eq_true_eq] at e ⊢ <;> omega
      have eq {a b : Expr} {o o' : Op} (h : Has defs E (.op o a b) (.bool false)) (ho : o = .eq ∧ o' = .ne ∨ o = .ne ∧ o' = .eq) : Has defs E (.op o' a b) (.bool true) := by
        obtain ⟨u, v, hu, hv, e⟩ := h.op_inv (by rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) (by rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
        refine hu.op hv ?_
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [Op.apply] using e
      cases o
      case or =>
        obtain ⟨h1, h2⟩ := h.or_inv
        intro g m
        simp only [Expr.known, List.mem_append] at m
        exact m.elim (iha h1 g) (ihb h2 g)
      case lt => simp only [Expr.known]; exact self (lt h (.inl ⟨rfl, rfl⟩))
      case le => simp only [Expr.known]; exact self (lt h (.inr ⟨rfl, rfl⟩))
      case eq => simp only [Expr.known]; exact self (eq h (.inl ⟨rfl, rfl⟩))
      case ne => simp only [Expr.known]; exact self (eq h (.inr ⟨rfl, rfl⟩))
      all_goals simp only [Expr.known]; exact self h.not
  | _ =>
    intro yes h
    cases yes with
    | true => simp only [Expr.known]; exact self h
    | false => simp only [Expr.known]; exact self h.not

theorem Has.len_inv {a : Expr} {v : Val} (h : Has defs E (.len a) v) : ∃ l : List Val, Has defs E a (.list l) ∧ v = .int l.length := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn <;> cases hn
  exact ⟨_, ⟨n, by assumption⟩, rfl⟩

/-- What is `isPlace` is a place of an element. -/
theorem isPlace_right (R : Related K defs E env) {a i : Expr} {n : Int} (h : isPlace K a i = true) (hi : Has defs E i (.int n)) :
    ∃ vs : List Int, Has defs E a (.list (vs.map .int)) ∧ 0 ≤ n ∧ n.toNat < vs.length := by
  unfold isPlace at h
  obtain ⟨hn, h⟩ := Bool.and_eq_true_iff.mp h
  have n0 := natural_right R hn hi
  split at h
  · rename_i m ha
    obtain ⟨vs, hl, len⟩ := R.array ha
    refine ⟨vs, hl, n0, ?_⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨u, v, hu, hv, e⟩ := (R.given (List.contains_iff_mem.mp h)).2.op_inv (by decide) (by decide)
      cases hu.unique hi; cases hv.unique hl.len
      simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq, List.length_map] at e
      omega
    · cases m with
      | none => simp at h
      | some m =>
        have len := len m rfl
        simp only [Option.any_some] at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · cases hc : i.const with
          | none => simp [hc] at h
          | some c =>
            simp only [hc, Option.any_some, decide_eq_true_eq] at h
            cases hi.unique (Expr.const_has hc); omega
        · obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
          have g := (R.given hg).2
          split at h
          · rename_i x c
            have e := (Bool.and_eq_true_iff.mp h).1
            replace h := (Bool.and_eq_true_iff.mp h).2
            cases eq_of_beq e
            cases hc : c.const with
            | none => simp [hc] at h
            | some d =>
              simp only [hc, Option.any_some, decide_eq_true_eq] at h
              obtain ⟨u, v, hu, hv, e⟩ := g.op_inv (by decide) (by decide)
              cases hu.unique hi; cases hv.unique (Expr.const_has hc)
              simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at e
              omega
          · rename_i x c
            have e := (Bool.and_eq_true_iff.mp h).1
            replace h := (Bool.and_eq_true_iff.mp h).2
            cases eq_of_beq e
            cases hc : c.const with
            | none => simp [hc] at h
            | some d =>
              simp only [hc, Option.any_some, decide_eq_true_eq] at h
              obtain ⟨u, v, hu, hv, e⟩ := g.op_inv (by decide) (by decide)
              cases hu.unique hi; cases hv.unique (Expr.const_has hc)
              simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at e
              omega
          · cases h
  · cases h

/-- What it is to have a value of that sort. -/
def Surely (defs : List Definition) (E : Env) (e : Expr) : Sure → Prop
  | .number => ∃ n : Int, Has defs E e (.int n)
  | .truth => ∃ b, Has defs E e (.bool b)

/-- **What is sure to have a value has one.** -/
theorem sure_right : ∀ {fuel : Nat} {K : Known} {E : Env} {e : Expr} {what : Sure}, Related K defs E env → sure fuel K e = some what → Surely defs E e what := by
  intro fuel
  induction fuel with
  | zero => intro K E e what _ h; simp [sure] at h
  | succ fuel ih =>
    intro K E e what R h
    have of_kind {κ : Option Kind} (h : sure.kind κ = some what) (there : ∀ k, κ = some k → ∃ v, Has defs E e v ∧ k.has v = true) : Surely defs E e what := by
      unfold sure.kind at h
      split at h <;> cases h
      · obtain ⟨v, hv, kv⟩ := there _ rfl; obtain ⟨n, rfl, _⟩ := Kind.number kv; exact ⟨n, hv⟩
      · obtain ⟨v, hv, kv⟩ := there _ rfl; obtain ⟨n, rfl⟩ := Kind.signed_number kv; exact ⟨n, hv⟩
      · obtain ⟨v, hv, kv⟩ := there _ rfl; obtain ⟨b, rfl⟩ := Kind.truth kv; exact ⟨b, hv⟩
    have when {c : Expr} {t : Bool} (hc : Has defs E c (.bool t)) : Related (K.and (c.known t)) defs E env := R.and fun g m _ => known_right hc g m
    unfold sure at h
    split at h
    · cases h; exact ⟨_, Has.num _⟩
    · cases h; exact ⟨_, Has.truth _⟩
    · exact of_kind h fun k hk => by obtain ⟨⟨v, hv⟩, _⟩ := R.there hk; exact ⟨v, Has.param hv, R.kinds hk (.inl hv)⟩
    · split at h
      · rename_i o; exact of_kind h fun k hk => by obtain ⟨v, hv⟩ := (R.there hk).2 o; exact ⟨v, Has.old hv, R.kinds hk (.inr hv)⟩
      · cases h
    · exact of_kind h fun k hk => by obtain ⟨v, hv, kv⟩ := R.result hk; exact ⟨v, Has.result hv, kv⟩
    · rename_i k
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      have := ih R.closed h
      cases what
      · obtain ⟨n, hn⟩ := this; exact ⟨n, Has.here (by rw [R.here]; exact hx) hn⟩
      · obtain ⟨n, hn⟩ := this; exact ⟨n, Has.here (by rw [R.here]; exact hx) hn⟩
    · rename_i a
      split at h <;> cases h
      obtain ⟨n, ha⟩ := Option.isSome_iff_exists.mp (by assumption)
      obtain ⟨vs, hl, _⟩ := R.array ha
      exact ⟨_, hl.len⟩
    · rename_i a i
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨n, hn⟩ := ih R c.1
      obtain ⟨vs, hl, n0, lt⟩ := isPlace_right R c.2 hn
      exact ⟨_, hl.index hn (by simp only [element, n0, ite_true, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some]; rfl)⟩
    · rename_i a
      split at h <;> cases h
      rename_i c
      obtain ⟨b, hb⟩ := ih R (eq_of_beq c)
      exact ⟨_, hb.not⟩
    · split at h <;> cases h
      rename_i c
      obtain ⟨n, hn⟩ := ih R (eq_of_beq c)
      exact ⟨_, hn.neg⟩
    · rename_i c a b
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨t, ht⟩ := ih R hc.1
        have side : Surely defs E (if t then a else b) what := by
          cases t
          · exact ih (when ht) (by simpa only [Bool.false_eq_true, ite_false, ← hc.2] using h)
          · exact ih (when ht) (by simpa only [ite_true] using h)
        cases what
        · obtain ⟨n, hn⟩ := side; exact ⟨n, ht.ite hn⟩
        · obtain ⟨n, hn⟩ := side; exact ⟨n, ht.ite hn⟩
      · cases h
    · rename_i a b
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨x, hx⟩ := ih R c.1
      cases x
      · exact ⟨_, .and_false (.inl hx)⟩
      · obtain ⟨y, hy⟩ := ih (when hx) c.2; exact ⟨_, hx.and_ fun _ => hy⟩
    · rename_i a b
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨x, hx⟩ := ih R c.1
      cases x
      · obtain ⟨y, hy⟩ := ih (when hx) c.2; exact ⟨_, hx.or_ fun _ => hy⟩
      · exact ⟨_, .or_true (.inl hx)⟩
    · rename_i o a b _ _
      split at h
      · rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨n, hn⟩ := ih R c.1
        obtain ⟨m, hm⟩ := ih R c.2
        have above {m : Int} (hm : Has defs E b (.int m)) (c : (b.const.any (0 < ·) || K.given.contains (.op .lt (.num 0) b)) = true) : 0 < m := by
          rcases Bool.or_eq_true_iff.mp c with c | c
          · cases hc : b.const with
            | none => simp [hc] at c
            | some d => simp only [hc, Option.any_some, decide_eq_true_eq] at c; cases hm.unique (Expr.const_has hc); omega
          · obtain ⟨u, v, hu, hv, e⟩ := (R.given (List.contains_iff_mem.mp c)).2.op_inv (by decide) (by decide)
            cases hu.unique (Has.num 0); cases hv.unique hm
            simpa [Op.apply] using e
        cases o <;> dsimp only at h
        case add | sub | mul | lt | le | eq | ne => cases h; exact ⟨_, hn.op hm rfl⟩
        case div | mod => split at h <;> cases h; rename_i c; exact ⟨_, hn.op hm (ite_eq_left (above hm c))⟩
        case pow => split at h <;> cases h; rename_i c; exact ⟨_, hn.op hm (ite_eq_left (natural_right R c hm))⟩
        case xor | bitand | bitor =>
          split at h <;> cases h
          rename_i c
          obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
          exact ⟨_, hn.op hm (ite_eq_left ⟨natural_right R c1 hn, natural_right R c2 hm⟩)⟩
        all_goals cases h
      · split at h <;> cases h
        rename_i c
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c
        obtain ⟨n, hn⟩ := ih R c.1.2
        obtain ⟨m, hm⟩ := ih R c.2
        rcases c.1.1 with rfl | rfl <;> exact ⟨_, hn.op hm rfl⟩
    · cases h

/-- **Where it is as far from the one to the other there as here, each is so many more.** -/
theorem level_right (R : Related K defs E env) {fuel : Nat} {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) : Levels defs E olds env (level K fuel off) := by
  intro x y a b u v h ha hb
  unfold level at h
  obtain ⟨vs, hvs, out⟩ := (R.sumThere hb).less (R.sumThere ha)
  obtain ⟨ms, e, comes⟩ := over_right O (eq_of_beq h) hvs
  obtain ⟨m, n, rfl, rfl, tot⟩ := out ms e
  obtain ⟨y', x', hy, hx, far⟩ := Comes.less.mp comes
  exact ⟨n, m, n - x', rfl, rfl, by rw [show n - (n - x') = x' by omega]; exact R.sum.mp hx, by rw [show m - (n - x') = y' by omega]; exact R.sum.mp hy⟩

/-! ## Definitions and words that go through a list -/

/-- What `shows` has to do: where the facts are so, `e` has the value `yes`. -/
def Showing (defs : List Definition) (E : Env) (olds : List Def) (env : List (String × Ode.Val)) (shows : List Fact → Bool → Expr → Bool) : Prop :=
  ∀ {A yes e}, shows A yes e = true → (∀ f ∈ A, Told olds env f) → Has defs E e (.bool yes)

theorem args_inv {f : Nat} : ∀ {s : SExpr} {ss : List SExpr} {vs : List Ode.Val}, args s = some ss → Ode.evalList (Ode.evalSpec olds f env) s = some vs → Each (fun s v => Is olds env s v) ss vs
  | .nil, _, _, h, x => by cases h; cases x; exact .nil
  | .cons a r, _, _, h, x => by
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Ode.evalList] at x
    split at x
    · rename_i v vs hv hvs; cases x; exact .cons ⟨f, hv⟩ (args_inv hl hvs)
    · cases x
  | .num _, _, _, h, _ | .name _, _, _, h, _ | .bin .., _, _, h, _ | .ifx .., _, _, h, _ | .index .., _, _, h, _ | .call .., _, _, h, _ | .list _, _, _, h, _
  | .letx .., _, _, h, _ | .each .., _, _, h, _ | .slice .., _, _, h, _ | .withx .., _, _, h, _ => by simp [args] at h

/-- A definition of the restated contract, applied. -/
theorem Is.call {f : String} {s : SExpr} {ss : List SExpr} {v : Ode.Val} {d : Def} (own : Ode.native f = false) (hd : Ode.findDef olds f = some d) (hs : args s = some ss)
    (h : Is olds env (.call f s) v) : ∃ vs, Each (fun s v => Is olds env s v) ss vs ∧ d.params.length = vs.length ∧ Is olds (d.params.zip vs) d.body v := by
  obtain ⟨g, hg⟩ := h
  cases g with | zero => simp [Ode.evalSpec] at hg | succ g =>
  simp only [Ode.native, Bool.or_eq_false_iff] at own
  simp only [Ode.evalSpec] at hg
  cases hvs : Ode.evalList (Ode.evalSpec olds g env) s with
  | none => simp [hvs] at hg
  | some vs =>
    simp only [hvs, own.1, own.2, hd, Bool.false_eq_true, ite_false] at hg
    split at hg
    · rename_i len; exact ⟨vs, args_inv hs hvs, by simpa using len, ⟨g, hg⟩⟩
    · cases hg

/-- `every`, from each of its cases. -/
theorem Has.all {l body : Expr} {xs : List Val} (hl : Has defs E l (.list xs)) (h : ∀ x ∈ xs, Has defs { E with vars := E.vars ++ [x] } body (.bool true)) :
    Has defs E (.through .all l body) (.bool true) := by
  have some_ : ∃ n, ∀ x ∈ xs, eval defs n { E with vars := E.vars ++ [x] } body = some (.bool true) := by
    clear hl
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨n, hn⟩ := ih fun y hy => h y (by simp [hy])
      obtain ⟨m, hm⟩ := h x (by simp)
      refine ⟨max n m, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact eval_mono (Nat.le_max_right ..) hm
      · exact eval_mono (Nat.le_max_left ..) (hn y hy)
  obtain ⟨n, hn⟩ := some_
  obtain ⟨m, hm⟩ := hl
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_right n m) hm, Through.apply]
  have all : ∀ x ∈ xs, eval defs (max n m) { E with vars := E.vars ++ [x] } body = some (.bool true) := fun x hx => eval_mono (Nat.le_max_left ..) (hn x hx)
  clear hm hn h
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, all x (by simp), ih fun y hy => all y (by simp [hy]), both]

/-- `sum`, from each of its numbers. -/
theorem Has.sum {l body : Expr} {xs : List Val} {ns : List Int} (hl : Has defs E l (.list xs)) (h : Each (fun x (n : Int) => Has defs { E with vars := E.vars ++ [x] } body (.int n)) xs ns) :
    Has defs E (.through .sum l body) (.int ns.sum) := by
  have all : ∃ m, ∀ k, m ≤ k → Through.sum.apply (xs.map fun v => eval defs k { E with vars := E.vars ++ [v] } body) = some (.int ns.sum) := by
    clear hl
    induction h with
    | nil => exact ⟨0, fun _ _ => rfl⟩
    | cons hx _ ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := hx
      refine ⟨max n m, fun k hk => ?_⟩
      have e1 := eval_mono (Nat.le_trans (Nat.le_max_left ..) hk) hn
      have e2 := hm k (Nat.le_trans (Nat.le_max_right ..) hk)
      simp only [Through.apply, List.map_cons, List.foldr_cons, List.sum_cons] at e2 ⊢
      rw [e1, e2]
  obtain ⟨m, hm⟩ := all
  obtain ⟨n, hn⟩ := hl
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_left n m) hn]
  exact hm _ (Nat.le_max_right n m)

/-- `some`, from one of its cases. -/
theorem Has.any {l body : Expr} {xs : List Val} {x : Val} (hl : Has defs E l (.list xs)) (hx : x ∈ xs) (h : Has defs { E with vars := E.vars ++ [x] } body (.bool true)) :
    Has defs E (.through .any l body) (.bool true) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hl
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_right n m) hm, Through.apply]
  have one := eval_mono (Nat.le_max_left n m) hn
  clear hm hn
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [one]; rfl
    · rw [ih hx]; unfold either; split <;> simp_all

/-- `every` is false where one of its cases is. -/
theorem Has.all_false {l body : Expr} {xs : List Val} {x : Val} (hl : Has defs E l (.list xs)) (hx : x ∈ xs) (h : Has defs { E with vars := E.vars ++ [x] } body (.bool false)) :
    Has defs E (.through .all l body) (.bool false) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hl
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_right n m) hm, Through.apply]
  have one := eval_mono (Nat.le_max_left n m) hn
  clear hm hn
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [one]; rfl
    · rw [ih hx]; unfold both; split <;> simp_all

/-- `some` is false where each of its cases is. -/
theorem Has.any_false {l body : Expr} {xs : List Val} (hl : Has defs E l (.list xs)) (h : ∀ x ∈ xs, Has defs { E with vars := E.vars ++ [x] } body (.bool false)) :
    Has defs E (.through .any l body) (.bool false) := by
  have some_ : ∃ n, ∀ x ∈ xs, eval defs n { E with vars := E.vars ++ [x] } body = some (.bool false) := by
    clear hl
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨n, hn⟩ := ih fun y hy => h y (by simp [hy])
      obtain ⟨m, hm⟩ := h x (by simp)
      refine ⟨max n m, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact eval_mono (Nat.le_max_right ..) hm
      · exact eval_mono (Nat.le_max_left ..) (hn y hy)
  obtain ⟨n, hn⟩ := some_
  obtain ⟨m, hm⟩ := hl
  refine ⟨max n m + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_right n m) hm, Through.apply]
  have all : ∀ x ∈ xs, eval defs (max n m) { E with vars := E.vars ++ [x] } body = some (.bool false) := fun x hx => eval_mono (Nat.le_max_left ..) (hn x hx)
  clear hm hn h
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, all x (by simp), ih fun y hy => all y (by simp [hy]), either]

/-- And from a `some` that is true one case, and from an `every` that is true all. -/
theorem Has.any_inv {l body : Expr} (h : Has defs E (.through .any l body) (.bool true)) :
    ∃ xs x, Has defs E l (.list xs) ∧ x ∈ xs ∧ Has defs { E with vars := E.vars ++ [x] } body (.bool true) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i xs hl
    refine ⟨xs, ?_⟩
    have : ∃ x ∈ xs, eval defs n { E with vars := E.vars ++ [x] } body = some (.bool true) := by
      clear hl
      simp only [Through.apply] at hn
      induction xs with
      | nil => cases hn
      | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons] at hn
        unfold either at hn
        split at hn
        · exact ⟨x, by simp, by assumption⟩
        · rename_i e _; obtain ⟨y, m, hy⟩ := ih e; exact ⟨y, by simp [m], hy⟩
        · cases hn
        · cases hn
    obtain ⟨x, m, hx⟩ := this
    exact ⟨x, ⟨n, hl⟩, m, ⟨n, hx⟩⟩
  · cases hn

theorem Has.all_inv {l body : Expr} (h : Has defs E (.through .all l body) (.bool true)) :
    ∃ xs, Has defs E l (.list xs) ∧ ∀ x ∈ xs, Has defs { E with vars := E.vars ++ [x] } body (.bool true) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i xs hl
    refine ⟨xs, ⟨n, hl⟩, ?_⟩
    clear hl
    simp only [Through.apply] at hn
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons] at hn
      unfold both at hn
      split at hn
      · cases hn
      · cases hn
      · rename_i h1 h2
        intro y m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨n, h1⟩
        · exact ih h2 y m
      · cases hn
  · cases hn

theorem isBit_right (R : Related K defs E env) {shows : List Fact → Bool → Expr → Bool} (S : Showing defs E olds env shows) {e : Expr} {s : SExpr} {v : Ode.Val} (h : isBit shows K e s = true)
    (i : Is olds env s v) : ∃ b : Bool, v = .int (if b then 1 else 0) ∧ Has defs E e (.bool b) := by
  unfold isBit at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨⟨b, has, only⟩, _⟩ := isFlag_right (olds := olds) R h
    exact ⟨b, only v i, has⟩
  · obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨A, l⟩, m, ha, hl⟩ := branches_right s v i
    have h := List.all_eq_true.mp h _ m
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨true, hl.num.1, S h ha⟩
    · exact ⟨false, hl.num.1, S h ha⟩

theorem simple_fixed {e : Expr} (h : e ∈ simple K) : e.fixed K.vars = true := by
  simp only [simple, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, lt, rfl⟩ <;> first | rfl | simpa [Expr.fixed] using lt

section
variable {off : Expr → SExpr → Option Int} {shows : List Fact → Bool → Expr → Bool}

/-- What an argument is, its value stands for. -/
theorem binding_right (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows) {s : SExpr} {m : Means} {v : Ode.Val} (h : binding off shows K s = some m)
    (i : Is olds env s v) : m.fixed K.vars = true ∧ m.Stands defs E v := by
  unfold binding at h
  split at h
  · split at h
    · rename_i x m' hx
      split at h <;> cases h
      obtain ⟨u, there, st⟩ := R.names hx
      cases there.symm.trans i.name
      exact ⟨by assumption, st⟩
    · cases h
  · split at h
    · rename_i he
      cases h
      obtain ⟨e, me, he⟩ := List.exists_of_findSome?_eq_some he
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨n, rfl, hn⟩ := O hc i
      exact ⟨simple_fixed me, n, rfl, hn⟩
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b, rfl, hb⟩ := isBit_right R S (by simpa using List.find?_some he) i
      exact ⟨simple_fixed (List.mem_of_find?_eq_some he), b, rfl, hb⟩

theorem lookup_mem {α : Type} {x : String} {v : α} : ∀ {l : List (String × α)}, l.lookup x = some v → (x, v) ∈ l
  | [], h => by simp at h
  | (y, w) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_zip_none {α : Type} {p : String} : ∀ {ps : List String} {vs : List α}, ps.contains p = false → (ps.zip vs).lookup p = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | q :: ps, v :: vs, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    simp only [List.zip_cons_cons, List.lookup_cons, h.1]
    exact lookup_zip_none h.2

/-- What `bindings` gives: each name stands for what its argument was. -/
theorem bindings_right (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows) :
    ∀ {ps : List String} {ss : List SExpr} {ws : List Ode.Val} {names : List (String × Means)}, bindings off shows K ps ss = some names → Each (fun s v => Is olds env s v) ss ws →
    ps.length = ws.length ∧ ps.Nodup ∧ ∀ {p m}, names.lookup p = some m → ps.contains p = true ∧ m.fixed K.vars = true ∧ ∃ v, (ps.zip ws).lookup p = some v ∧ m.Stands defs E v
  | [], [], _, _, h, f => by cases h; cases f; exact ⟨rfl, List.nodup_nil, by simp⟩
  | [], _ :: _, _, _, h, _ => by simp [bindings] at h
  | _ :: _, [], _, _, h, _ => by simp [bindings] at h
  | p :: ps, s :: ss, _, names, h, f => by
    cases f with | @cons _ w _ ws hs f =>
    simp only [bindings] at h
    split at h
    · rename_i ns m hb hm
      obtain ⟨len, nd, all⟩ := bindings_right R O S hb f
      split at h
      · cases h
      · rename_i new
        cases h
        have new : ps.contains p = false := by simpa using new
        obtain ⟨fx, st⟩ := binding_right R O S hm hs
        refine ⟨by simp [len], List.nodup_cons.mpr ⟨by simpa using new, nd⟩, fun {q m'} h => ?_⟩
        simp only [List.lookup_cons] at h
        split at h
        · rename_i e; cases h; cases eq_of_beq e
          exact ⟨by simp, fx, w, by simp, st⟩
        · rename_i e
          obtain ⟨a, b, v, c, d⟩ := all h
          exact ⟨by rw [List.contains_cons, a, Bool.or_true], b, v, by simp only [List.zip_cons_cons, List.lookup_cons, e]; exact c, d⟩
    · cases h
end

theorem Each.append_inv {α β : Type} {R : α → β → Prop} {a : α} : ∀ {as : List α} {vs : List β}, Each R (as ++ [a]) vs → ∃ ws w, vs = ws ++ [w] ∧ Each R as ws ∧ R a w
  | [], _, h => by cases h with | cons h t => cases t; exact ⟨[], _, rfl, .nil, h⟩
  | _ :: as, _, h => by
    cases h with | cons h t =>
    obtain ⟨ws, w, rfl, f, r⟩ := Each.append_inv t
    exact ⟨_ :: ws, w, rfl, .cons h f, r⟩

theorem Each.length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {vs : List β}, Each R as vs → as.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [t.length]

/-- The parameters of a definition, by their own names, are what it was applied to. -/
theorem own_names {n : String} {x : Ode.Val} : ∀ {ps : List String} {ws us : List Ode.Val} {front : List (String × Ode.Val)}, ps.Nodup → (∀ p ∈ ps, front.lookup p = none) → ps.length = ws.length →
    Each (fun s v => Is olds (front ++ (ps.zip ws ++ [(n, x)])) s v) (ps.map SExpr.name) us → us = ws
  | [], ws, us, _, _, _, len, h => by cases h; cases ws with | nil => rfl | cons _ _ => simp at len
  | p :: ps, [], _, _, _, _, len, _ => by simp at len
  | p :: ps, w :: ws, us, front, nd, free, len, h => by
    cases h with | cons h t =>
    have hp : List.lookup p (front ++ ((p :: ps).zip (w :: ws) ++ [(n, x)])) = some w := by
      rw [List.lookup_append, free p (by simp)]; simp
    cases h.name.symm.trans hp
    have move : front ++ ((p :: ps).zip (w :: ws) ++ [(n, x)]) = (front ++ [(p, w)]) ++ (ps.zip ws ++ [(n, x)]) := by simp
    rw [move] at t
    have nd := List.nodup_cons.mp nd
    rw [own_names nd.2 (fun q hq => by
      rw [List.lookup_append, free q (by simp [hq])]
      have : q ≠ p := fun e => nd.1 (e ▸ hq)
      simp [this]) (by simpa using len) t]

theorem args_applied : ∀ l : List SExpr, args (onwards.applied l) = some l
  | [] => rfl
  | a :: l => by simp [onwards.applied, args, args_applied l]

theorem findDef_name {f : String} {d : Def} (h : Ode.findDef olds f = some d) : d.name = f := by
  simpa using List.find?_some h

/-- The names of a definition that goes through numbers, where it has come to the number `c`. -/
def At (ps : List String) (ws : List Ode.Val) (n : String) (c : Int) : List (String × Ode.Val) := ps.zip ws ++ [(n, .int c)]

theorem At.count {ps : List String} {ws : List Ode.Val} {n : String} {c : Int} (new : ps.contains n = false) : (At ps ws n c).lookup n = some (.int c) := by
  unfold At; rw [List.lookup_append, lookup_zip_none new]; simp

/-- What it is of the next number. -/
theorem onwards_right {f : Def} {ps : List String} {ws : List Ode.Val} {n : String} {down : Bool} {c : Int} {v : Ode.Val} (native : Ode.native f.name = false) (hd : Ode.findDef olds f.name = some f)
    (params : f.params = ps ++ [n]) (nd : ps.Nodup) (len : ps.length = ws.length) (new : ps.contains n = false) (i : Is olds (At ps ws n c) (onwards f ps n down) v) :
    Is olds (At ps ws n (if down then c - 1 else c + 1)) f.body v ∧ (down = true → 1 ≤ c) := by
  obtain ⟨us, hus, _, next⟩ := i.call native hd (args_applied _)
  obtain ⟨us, u, rfl, hus, hu⟩ := hus.append_inv
  cases own_names (front := []) nd (by simp) len hus
  obtain ⟨x, y, hx, hy, e⟩ := hu.bin
  cases hx.name.symm.trans (At.count new); cases hy.num.1
  have zip : (ps ++ [n]).zip (ws ++ [u]) = ps.zip ws ++ [(n, u)] := by rw [List.zip_append len]; rfl
  rw [params, zip] at next
  cases down
  · simp only [Bool.false_eq_true, ite_false, Ode.binop, String.reduceBEq, ite_true, Option.some.injEq] at e ⊢
    subst e; exact ⟨next, fun h => h.elim⟩
  · simp only [ite_true, Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false] at e ⊢
    split at e <;> cases e
    exact ⟨next, fun _ => by assumption⟩

/-- With the variable that a definition has come to. -/
theorem Related.next (R : Related K defs E env) {names : List (String × Means)} {ps : List String} {ws : List Ode.Val} {n : String} {down : Bool} {c : Int}
    (all : ∀ {p m}, names.lookup p = some m → ps.contains p = true ∧ m.fixed K.vars = true ∧ ∃ v, (ps.zip ws).lookup p = some v ∧ m.Stands defs E v) (new : ps.contains n = false) :
    Related (K.next names n down) defs { E with vars := E.vars ++ [.int (if down then c - 1 else c)] } (At ps ws n c) := by
  have A := Alike.more E (.int (if down then c - 1 else c))
  rw [R.vars] at A
  refine R.var _ fun {y m} h => ?_
  simp only [List.lookup_cons] at h
  split at h
  · rename_i e; cases eq_of_beq e; cases h
    have var : Has defs { E with vars := E.vars ++ [.int (if down then c - 1 else c)] } (.var K.vars) (.int (if down then c - 1 else c)) := Has.var (by rw [← R.vars]; simp)
    exact ⟨_, At.count new, c, rfl, by cases down <;> simpa using var⟩
  · obtain ⟨_, fx, v, there, st⟩ := all h
    exact ⟨v, by unfold At; rw [List.lookup_append, there]; rfl, A.stands fx st⟩

/-- What is known of one number is so. -/
theorem Related.one (R : Related K defs E env) {names : List (String × Means)} {ps : List String} {ws : List Ode.Val} {n : String} {down : Bool} {lo hi : Expr} {a b c : Int}
    (all : ∀ {p m}, names.lookup p = some m → ps.contains p = true ∧ m.fixed K.vars = true ∧ ∃ v, (ps.zip ws).lookup p = some v ∧ m.Stands defs E v) (new : ps.contains n = false)
    (flo : lo.fixed K.vars = true) (fhi : hi.fixed K.vars = true)
    (ha : Has defs E lo (.int a)) (hb : Has defs E hi (.int b)) (h1 : a ≤ if down then c - 1 else c) (h2 : (if down then c - 1 else c) < b) :
    Related ((K.next names n down).and [.op .le lo (.var K.vars), .op .lt (.var K.vars) hi]) defs { E with vars := E.vars ++ [.int (if down then c - 1 else c)] } (At ps ws n c) := by
  have A := Alike.more E (.int (if down then c - 1 else c))
  rw [R.vars] at A
  have var : Has defs { E with vars := E.vars ++ [.int (if down then c - 1 else c)] } (.var K.vars) (.int (if down then c - 1 else c)) := Has.var (by rw [← R.vars]; simp)
  refine (R.next all new).and fun e m _ => ?_
  rcases List.mem_cons.mp m with rfl | m
  · exact (A.to flo _ ha).op var (by simpa [Op.apply] using h1)
  · rw [List.mem_singleton.mp m]; exact var.op (A.to fhi _ hb) (by simpa [Op.apply] using h2)

/-- **A definition that goes through the numbers one by one.** `P c d v`: this is so of the numbers from `c` up to `d`, where the definition is `v`.
Where it is so of none of them, and of one number and the others wherever it is so of the others, it is so of all. -/
theorem walks_right (R : Related K defs E env) {off : Known → Expr → SExpr → Option Int} {shows : Known → List Fact → Bool → Expr → Bool}
    (O : ∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Shift defs E olds env (off K))
    (S : ∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Showing defs E olds env (shows K))
    {fuel : Nat} {lo hi : Expr} {f : Def} {ss : List SExpr} {vs : List Ode.Val} {v : Ode.Val} {w : Walk} (m : w ∈ walks fuel off shows K lo hi f ss)
    (native : Ode.native f.name = false) (hd : Ode.findDef olds f.name = some f) (hs : Each (fun s v => Is olds env s v) ss vs) (i : Is olds (f.params.zip vs) f.body v) :
    ∃ a b : Int, Has defs E lo (.int a) ∧ Has defs E hi (.int b) ∧ ∀ P : Int → Int → Ode.Val → Prop, (∀ c d, d ≤ c → P c d (.int w.last)) →
      (∀ {c d j c' d' : Int} {env' : List (String × Ode.Val)} {v : Ode.Val}, (c' = c ∧ d' = j ∧ d = j + 1 ∨ c' = j + 1 ∧ d' = d ∧ c = j) → c ≤ j → j < d →
        Related w.one defs { E with vars := E.vars ++ [.int j] } env' → Is olds env' w.rest v → (∀ u, Is olds env' w.on u → P c' d' u) → P c d v) → P a b v := by
  unfold walks at m
  split at m
  · rename_i n ps start rs hparams hargs
    have hparams : f.params = ps.reverse ++ [n] := by rw [← List.reverse_reverse f.params, hparams]; simp
    have hargs : ss = rs.reverse ++ [start] := by rw [← List.reverse_reverse ss, hargs]; simp
    split at m
    · simp at m
    · rename_i cond
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at cond
      obtain ⟨⟨hn, flo⟩, fhi⟩ := cond
      have new : ps.reverse.contains n = false := by simpa using hn
      split at m
      · rename_i ns o x y last rest hb hbody
        obtain ⟨down, _, h⟩ := List.mem_filterMap.mp m
        obtain ⟨cond, h⟩ := Option.ite_none_right_eq_some.mp h
        · cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at cond
          obtain ⟨⟨hstart, rfl⟩, htest⟩ := cond
          rw [hargs] at hs
          obtain ⟨ws, w, rfl, hws, hw⟩ := hs.append_inv
          obtain ⟨c0, rfl, h0⟩ := Shift.same (O R) (beq_iff_eq.mpr hstart) hw
          obtain ⟨len, nd, names⟩ := bindings_right R (O R) (S R) hb hws
          have zip (x : Ode.Val) : (ps.reverse ++ [n]).zip (ws ++ [x]) = ps.reverse.zip ws ++ [(n, x)] := by rw [List.zip_append len]; rfl
          rw [hparams, zip] at i
          -- what it says where it has come to `c`: that this is the end, or something of one number
          have step (c : Int) {v : Ode.Val} (i : Is olds (At ps.reverse ws n c) f.body v) : ∃ d : Int, Has defs E (if down then lo else hi) (.int d) ∧
              ((if down then c ≤ d else d ≤ c) ∧ v = .int last ∨ (if down then d < c else c < d) ∧ Is olds (At ps.reverse ws n c) rest v) := by
            rw [hbody] at i
            have R1 := R.next (down := down) (c := c) names new
            have A := Alike.more E (.int (if down then c - 1 else c))
            rw [R.vars] at A
            have var : Has defs { E with vars := E.vars ++ [.int (if down then c - 1 else c)] } (.var K.vars) (.int (if down then c - 1 else c)) := Has.var (by rw [← R.vars]; simp)
            -- the test, where it has the value `t`
            have at_ {t : Bool} (ht : Is olds (At ps.reverse ws n c) (.bin "<=" x y) (.bool t)) : ∃ d : Int, Has defs E (if down then lo else hi) (.int d) ∧ decide (if down then c ≤ d else d ≤ c) = t := by
              obtain ⟨u, w, hu, hw, e⟩ := ht.bin
              cases down
              · obtain ⟨n', m', c', rfl, rfl, h1, h2⟩ := level_right R1 (O R1) (by simpa using htest) hu hw
                have := Val.int.inj (h2.unique var)
                exact ⟨n' - c', A.back.to fhi _ h1, by rw [← Ode.Val.bool.inj (Option.some.inj e)]; simp only [Bool.false_eq_true, ite_false] at this ⊢; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega⟩
              · obtain ⟨n', m', c', rfl, rfl, h1, h2⟩ := level_right R1 (O R1) (by simpa using htest) hu hw
                have := Val.int.inj (h1.unique (var.op (Has.num 1) rfl))
                exact ⟨m' - c', A.back.to flo _ h2, by rw [← Ode.Val.bool.inj (Option.some.inj e)]; simp only [ite_true] at this ⊢; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega⟩
            rcases i.ifx with ⟨t, i'⟩ | ⟨t, i'⟩ <;> obtain ⟨d, hd, e⟩ := at_ t
            · exact ⟨d, hd, .inl ⟨by simpa using e, i'.num.1⟩⟩
            · exact ⟨d, hd, .inr ⟨by cases down <;> simpa using e, i'⟩⟩
          obtain ⟨d0, hd0, _⟩ := step c0 i
          obtain ⟨a, b, ha, hb', e0, ed⟩ : ∃ a b : Int, Has defs E lo (.int a) ∧ Has defs E hi (.int b) ∧ c0 = (if down then b else a) ∧ d0 = if down then a else b := by
            cases down
            · exact ⟨c0, d0, by simpa using h0, by simpa using hd0, rfl, rfl⟩
            · exact ⟨d0, c0, by simpa using hd0, by simpa using h0, rfl, rfl⟩
          refine ⟨a, b, ha, hb', fun P none one => ?_⟩
          have key : ∀ (m : Nat) (c : Int) (v : Ode.Val), (if down then c - a else b - c).toNat = m → (if down then c ≤ b else a ≤ c) → Is olds (At ps.reverse ws n c) f.body v →
              P (if down then a else c) (if down then c else b) v := by
            intro m
            induction m with
            | zero =>
              intro c v e _ i
              obtain ⟨d, hd, h⟩ := step c i
              cases hd.unique hd0
              rcases h with ⟨fin, rfl⟩ | ⟨more, _⟩
              · exact none _ _ (by rw [ed] at fin; cases down <;> simpa using fin)
              · rw [ed] at more; cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at more e <;> omega
            | succ m ih =>
              intro c v e within i
              obtain ⟨d, hd', h⟩ := step c i
              cases hd'.unique hd0
              rcases h with ⟨fin, rfl⟩ | ⟨more, i⟩
              · exact none _ _ (by rw [ed] at fin; cases down <;> simpa using fin)
              · rw [ed] at more
                have low : a ≤ if down then c - 1 else c := by cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at more within ⊢ <;> omega
                have high : (if down then c - 1 else c) < b := by cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at more within ⊢ <;> omega
                refine one (c' := if down then a else c + 1) (d' := if down then c - 1 else b) ?_ ?_ ?_ (R.one names new flo fhi ha hb' low high) i fun u hu => ?_
                · cases down <;> simp
                · cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at low ⊢ <;> omega
                · cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at high ⊢ <;> omega
                · have := ih (if down then c - 1 else c + 1) u (by cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;> omega)
                    (by cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at more within ⊢ <;> omega) (onwards_right native hd hparams nd len new hu).1
                  cases down <;> simpa using this
          have := key _ c0 v rfl (by rw [e0]; cases down <;> simp) i
          rw [e0] at this
          cases down <;> simpa using this
      · simp at m
  · simp at m

/-- It is what the `every` is, or the `some`. It is 1 or 0, and the one of the two that `ranged` was asked about says whether that holds. -/
theorem ranged_right (R : Related K defs E env) {off : Known → Expr → SExpr → Option Int} {shows : Known → List Fact → Bool → Expr → Bool}
    (O : ∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Shift defs E olds env (off K))
    (S : ∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Showing defs E olds env (shows K))
    {fuel : Nat} {yes all : Bool} {lo hi body : Expr} {f : Def} {ss : List SExpr} {vs : List Ode.Val} {v : Ode.Val} (h : ranged fuel off shows yes K all lo hi body f ss = true)
    (native : Ode.native f.name = false) (hd : Ode.findDef olds f.name = some f) (hs : Each (fun s v => Is olds env s v) ss vs) (i : Is olds (f.params.zip vs) f.body v) :
    (v = .int 0 ∨ v = .int 1) ∧ (v = .int (if yes then 1 else 0) → Has defs E (.through (if all then .all else .any) (.op .range lo hi) body) (.bool yes)) := by
  obtain ⟨w, mw, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlast, _⟩, hends⟩ := h
  obtain ⟨a, b, ha, hb, through⟩ := walks_right R O S mw native hd hs i
  let B (j : Int) : Prop := Has defs { E with vars := E.vars ++ [.int j] } body (.bool yes)
  let Q (c d : Int) : Prop := if yes = all then ∀ j, c ≤ j → j < d → B j else ∃ j, c ≤ j ∧ j < d ∧ B j
  have so : (v = .int 0 ∨ v = .int 1) ∧ (v = .int (if yes then 1 else 0) → Q a b) := by
    refine through (fun c d v => (v = .int 0 ∨ v = .int 1) ∧ (v = .int (if yes then 1 else 0) → Q c d)) (fun c d le => ?_) fun {c d j c' d' env' v} ends low high R1 i others => ?_
    · rw [hlast]
      refine ⟨by cases all <;> simp, fun e => ?_⟩
      have same : yes = all := by cases yes <;> cases all <;> simp at e ⊢
      show if yes = all then _ else _
      rw [ite_eq_left same]
      intro j _ _; omega
    · obtain ⟨⟨A, l⟩, mem, told, hl⟩ := branches_right w.rest v i
      have cond := List.all_eq_true.mp hends _ mem
      dsimp only at cond
      have this (h : shows w.one A yes body = true) : B j := S R1 h told
      by_cases el : l = w.on
      · rw [ite_eq_left (by simpa using el)] at cond
        rw [el] at hl
        obtain ⟨v01, q⟩ := others v hl
        refine ⟨v01, fun e => ?_⟩
        have q : if yes = all then _ else _ := q e
        show if yes = all then _ else _
        by_cases same : yes = all
        · rw [ite_eq_left same] at q ⊢
          have b := this (by simpa [same] using cond)
          intro k h1 h2
          by_cases ek : k = j
          · rw [ek]; exact b
          · exact q k (by omega) (by omega)
        · rw [ite_eq_right same] at q ⊢
          obtain ⟨k, h1, h2, hB⟩ := q
          exact ⟨k, by omega, by omega, hB⟩
      · rw [ite_eq_right (by simpa using el)] at cond
        by_cases el : l = .num (if yes then 1 else 0)
        · rw [ite_eq_left (by simpa using el)] at cond
          rw [el] at hl
          refine ⟨by rw [hl.num.1]; cases yes <;> simp, fun _ => ?_⟩
          rcases Bool.or_eq_true_iff.mp cond with cond | cond
          · obtain ⟨other, cond⟩ := Bool.and_eq_true_iff.mp cond
            show if yes = all then _ else _
            rw [ite_eq_right (by simpa using other)]
            exact ⟨j, low, high, this cond⟩
          · obtain ⟨g, hg, cond⟩ := List.any_eq_true.mp cond
            have := (R1.given hg).2.unique (S R1 cond told)
            cases this
        · rw [ite_eq_right (by simpa using el)] at cond
          rw [eq_of_beq cond] at hl
          exact ⟨by rw [hl.num.1]; cases yes <;> simp, fun e => by rw [hl.num.1] at e; cases yes <;> simp at e⟩
  obtain ⟨v01, q⟩ := so
  refine ⟨v01, fun e => ?_⟩
  have q : if yes = all then ∀ j, a ≤ j → j < b → B j else ∃ j, a ≤ j ∧ j < b ∧ B j := q e
  have range := ha.op hb (o := .range) rfl
  have there {j : Int} (h1 : a ≤ j) (h2 : j < b) : Val.int j ∈ (List.range (b - a).toNat).map fun (k : Nat) => Val.int (a + k) :=
    List.mem_map.mpr ⟨(j - a).toNat, List.mem_range.mpr (by omega), by rw [show a + ((j - a).toNat : Int) = j by omega]⟩
  have each {x : Val} (h : x ∈ (List.range (b - a).toNat).map fun (k : Nat) => Val.int (a + k)) : ∃ j, x = .int j ∧ a ≤ j ∧ j < b := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hk
    exact ⟨_, rfl, by omega, by omega⟩
  cases yes <;> cases all <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] at q ⊢
  · exact Has.any_false range fun x hx => by obtain ⟨j, rfl, h1, h2⟩ := each hx; exact q j h1 h2
  · obtain ⟨j, h1, h2, hB⟩ := q; exact Has.all_false range (there h1 h2) hB
  · obtain ⟨j, h1, h2, hB⟩ := q; exact Has.any range (there h1 h2) hB
  · exact Has.all range fun x hx => by obtain ⟨j, rfl, h1, h2⟩ := each hx; exact q j h1 h2

/-- The numbers from `a` up to `b`. -/
def ints (a b : Int) : List Val := (List.range (b - a).toNat).map fun (k : Nat) => .int (a + k)

theorem ints_last {a j : Int} (h : a ≤ j) : ints a (j + 1) = ints a j ++ [.int j] := by
  unfold ints
  rw [show (j + 1 - a).toNat = (j - a).toNat + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  rw [show a + ((j - a).toNat : Int) = j by omega]

theorem ints_first {j b : Int} (h : j < b) : ints j b = .int j :: ints (j + 1) b := by
  unfold ints
  rw [show (b - j).toNat = (b - (j + 1)).toNat + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map, show j + ((0 : Nat) : Int) = j by omega]
  exact congrArg _ (List.map_congr_left fun k _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega)

/-- One part of a sum, and the others. -/
theorem others_right {x : SExpr} : ∀ {l l' : List (Int × Part)} {vs : List Ode.Val}, others x l = some l' → Parts olds env defs E l vs →
    ∃ v vs', Is olds env x v ∧ Parts olds env defs E l' vs' ∧ ∀ (n : Int) (ms' : List Int), v = .int n → vs' = ms'.map .int → ∃ ms, vs = ms.map .int ∧ total l ms = n + total l' ms'
  | [], _, _, h, _ => by cases h
  | p :: l, _, _, h, .cons (b := v) (bs := vs) hp t => by
    unfold others at h
    split at h
    · rename_i c
      cases h; subst c
      exact ⟨v, vs, hp, t, fun n ms' e1 e2 => ⟨n :: ms', by rw [e1, e2]; rfl, by simp [total]⟩⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨u, us, hu, t', out⟩ := others_right hm t
      refine ⟨u, v :: us, hu, .cons hp t', fun n ms' e1 e2 => ?_⟩
      obtain ⟨y, ms1, rfl, e3, e4⟩ := List.map_eq_cons_iff.mp e2.symm
      obtain ⟨ms, e5, tot⟩ := out n ms1 e1 e4.symm
      exact ⟨y :: ms, by rw [e5, ← e3]; rfl, by simp only [total]; omega⟩

/-- It is what the `sum` is. -/
theorem added_right (R : Related K defs E env) {off : Known → Expr → SExpr → Option Int} {shows : Known → List Fact → Bool → Expr → Bool}
    (O : ∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Shift defs E olds env (off K))
    (S : ∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Showing defs E olds env (shows K))
    {fuel : Nat} {lo hi body : Expr} {f : Def} {ss : List SExpr} {vs : List Ode.Val} {v : Ode.Val} (h : added fuel off shows K lo hi body f ss = true)
    (native : Ode.native f.name = false) (hd : Ode.findDef olds f.name = some f) (hs : Each (fun s v => Is olds env s v) ss vs) (i : Is olds (f.params.zip vs) f.body v) :
    ∃ n : Int, v = .int n ∧ Has defs E (.through .sum (.op .range lo hi) body) (.int n) := by
  obtain ⟨w, mw, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlast, h⟩ := h
  obtain ⟨l, mem, hover⟩ := Option.any_eq_true _ _ |>.mp h
  obtain ⟨a, b, ha, hb, through⟩ := walks_right R O S mw native hd hs i
  obtain ⟨ns, rfl, each⟩ : ∃ ns : List Int, v = .int ns.sum ∧ Each (fun x (n : Int) => Has defs { E with vars := E.vars ++ [x] } body (.int n)) (ints a b) ns := by
    refine through (fun c d v => ∃ ns : List Int, v = .int ns.sum ∧ Each (fun x (n : Int) => Has defs { E with vars := E.vars ++ [x] } body (.int n)) (ints c d) ns)
      (fun c d le => ⟨[], by rw [hlast]; rfl, by rw [show ints c d = [] by unfold ints; rw [Int.toNat_eq_zero.mpr (by omega)]; rfl]; exact .nil⟩) fun {c d j c' d' env' v} ends low high R1 i theirs => ?_
    obtain ⟨us, hus, out⟩ := R1.sumThere (fuel := fuel) i
    obtain ⟨u, us', hu, hus', back⟩ := others_right mem hus
    obtain ⟨ns, rfl, each⟩ := theirs u hu
    obtain ⟨ms', e1, comes⟩ := over_right (O R1) (eq_of_beq hover) hus'
    obtain ⟨ms, e2, tot⟩ := back _ ms' rfl e1
    obtain ⟨x, hx, here⟩ : ∃ x : Int, x = _ ∧ Has defs { E with vars := E.vars ++ [.int j] } body (.int x) := ⟨_, rfl, R1.sum.mp comes⟩
    rw [out ms e2]
    rcases ends with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨ns ++ [x], by rw [List.sum_append, List.sum_cons, List.sum_nil]; congr 1; simp only at tot hx ⊢; omega, by rw [ints_last low]; exact each.append (.cons here .nil)⟩
    · exact ⟨x :: ns, by rw [List.sum_cons]; congr 1; simp only at tot hx ⊢; omega, by rw [ints_first high]; exact .cons here each⟩
  exact ⟨_, rfl, Has.sum (ha.op hb (o := .range) rfl) each⟩

/-! ## Definitions that are there as definitions -/

/-- An array of so many numbers is one of any length too. -/
theorem Kind.looser {l n : Option Nat} {κ : Kind} {v : Val} (e : n = none ∨ n = l) (h : (Kind.list l κ).has v = true) : (Kind.list n κ).has v = true := by
  rcases e with rfl | rfl
  · cases l with
    | none => exact h
    | some l =>
      cases v with
      | list vs => unfold Kind.has at h ⊢; exact (Bool.and_eq_true_iff.mp h).2
      | _ => unfold Kind.has at h; cases h
  · exact h

theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by cases o <;> simp_all

theorem Related.width (R : Related K defs E env) {a : Expr} {n : Option Nat} {el : Kind} {v : Val} (h : K.array a = some n) (hu : K.element a = some el) (x : Has defs E a v) :
    (Kind.list n el).has v = true := by
  have both_ {k : Nat} (h : Known.array.elements K.takes[k]? = some n) (hu : (match K.takes[k]? with | some (.list _ el) => some el | _ => none) = some el) : K.takes[k]? = some (.list n el) := by
    unfold Known.array.elements at h
    split at h <;> cases h <;> (rename_i e; rw [e] at hu; cases hu; exact e)
  unfold Known.array at h
  unfold Known.element at hu
  split at h
  · exact R.kinds (both_ h hu) (.inl x.param_inv)
  · split at h
    · exact R.kinds (both_ h hu) (.inr x.old_inv)
    · cases h
  · rename_i k
    obtain ⟨⟨k', m, w⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [hf, Option.map_some, Option.some.injEq] at hu
    cases hu
    have hfk : k' = k := eq_of_beq (by simpa using List.find?_some hf)
    subst hfk
    obtain ⟨ds, hd, len, small⟩ := R.hereArr (List.mem_of_find?_eq_some hf)
    cases x.unique hd
    simp only [Kind.has, List.length_map, len, beq_self_eq_true, Bool.true_and]
    exact hasAll_unsigned small
  · cases h

theorem within_right (R : Related K defs E env) {w : Nat} {a : Expr} {n : Int} (h : parameter.within K w a = true) (x : Has defs E a (.int n)) : (Kind.signed w).has (.int n) = true := by
  have of_kind {κ : Option Kind} (h : parameter.isSigned w κ = true) (there : ∀ k, κ = some k → k.has (.int n) = true) : (Kind.signed w).has (.int n) = true := by
    unfold parameter.isSigned at h
    split at h
    · cases eq_of_beq h; exact there _ rfl
    · cases h
  unfold parameter.within at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases hw : a.whole with
    | none => simp [hw] at h
    | some m => cases x.unique (Expr.whole_has hw); simpa [hw] using h
  · split at h
    · exact of_kind h fun k hk => R.kinds hk (.inl x.param_inv)
    · exact of_kind h fun k hk => R.kinds hk (.inr x.old_inv)
    · exact of_kind h fun k hk => by obtain ⟨v, hv, kv⟩ := R.result hk; cases hv.symm.trans x.result_inv; exact kv
    · -- an element of an array
      rename_i a j
      unfold parameter.isSigned at h
      split at h
      · rename_i u hel
        cases eq_of_beq h
        obtain ⟨l, i, hl, _, e⟩ := x.index_inv
        obtain ⟨n', kd⟩ := R.element hel hl
        obtain ⟨xs, e', each, _⟩ := Kind.ints Kind.signed_number kd
        cases e'
        unfold Accord.element at e
        split at e
        · split at e
          · rw [List.getElem?_map] at e
            obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp e
            cases e
            exact each _ (List.mem_of_getElem? hy)
          · cases e
        · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e; cases e
        · cases e
      · cases h
    · cases h

section
variable {off : Expr → SExpr → Option Int} {shows : List Fact → Bool → Expr → Bool}

private theorem mapM_range_slice {l : List Val} : ∀ (m start : Nat), start + m ≤ l.length →
    ((List.range m).map fun k : Nat => Val.int ((start : Int) + k)).mapM
      (fun v : Val => match v with | .int i => if 0 ≤ i then l[i.toNat]? else none | _ => none)
    = some ((l.drop start).take m)
  | 0, start, _ => by simp
  | m + 1, start, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hlt : start < l.length := by omega
    have hdrop : l.drop start = l[start] :: l.drop (start + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop, List.take_succ_cons, List.mapM_cons]
    have h1 : (match Val.int ((start : Int) + (0 : Nat)) with | .int i => if 0 ≤ i then l[i.toNat]? else none | _ => none) = some l[start] := by
      simp [Int.natCast_nonneg, List.getElem?_eq_getElem hlt]
    have hih := mapM_range_slice (l := l) m (start + 1) (by omega)
    have hfun : ((fun k : Nat => Val.int ((start : Int) + k)) ∘ Nat.succ) =
        (fun k : Nat => Val.int (((start + 1 : Nat) : Int) + (k : Int))) := by
      funext k; simp only [Function.comp_def]; congr 1; omega
    rw [h1, hfun, hih]; rfl

private theorem element_range_slice {l : List Val} (m start : Nat) (h : start + m ≤ l.length) :
    element l (.list ((List.range m).map fun k : Nat => Val.int ((start : Int) + k))) = some (.list ((l.drop start).take m)) := by
  unfold element
  dsimp only
  have hm := mapM_range_slice (l := l) m start h
  have hfun : (fun v : Val => match v with | .int i => if 0 ≤ i then l[i.toNat]? else none | _ => none) =
      (fun v : Val => match v with | .int i => if 0 ≤ i then l[i.toNat]? else none | _ => none) := rfl
  exact congrArg (Option.map Val.list) hm

/-- What an array argument predicate `arr` has to establish. -/
def ArrRight (defs : List Definition) (E : Env) (olds : List Def) (env : List (String × Ode.Val)) (arr : Nat → Nat → Expr → SExpr → Bool) : Prop :=
  ∀ {m w : Nat} {a : Expr} {s : SExpr} {v : Ode.Val}, 0 < m → 1 < w → arr m w a s = true → Is olds env s v →
    ∃ (bs : List Ode.Val) (ds : List Nat), v = .list bs ∧ Has defs E a (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = m ∧ (∀ d ∈ ds, d < 256 ^ w) ∧ bs.length = w * m ∧
      ∀ i (h : i < ds.length), Ode.digits bs w (w * i) = some (ds[i] : Int)

/-- Fuel-explicit version of `ArrRight`: holds for array expressions evaluated at `Ode.evalSpec` fuel `F`. -/
def ArrRightAt (defs : List Definition) (E : Env) (olds : List Def) (F : Nat) (env : List (String × Ode.Val)) (arr : Nat → Nat → Expr → SExpr → Bool) : Prop :=
  ∀ {m w : Nat} {a : Expr} {s : SExpr} {v : Ode.Val}, 0 < m → 1 < w → arr m w a s = true → Ode.evalSpec olds F env s = some v →
    ∃ (bs : List Ode.Val) (ds : List Nat), v = .list bs ∧ Has defs E a (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = m ∧ (∀ d ∈ ds, d < 256 ^ w) ∧ bs.length = w * m ∧
      ∀ i (h : i < ds.length), Ode.digits bs w (w * i) = some (ds[i] : Int)

/-- What a parameter of a definition stands for inside of it, its argument was (fuel-explicit in `ArrRightAt`). -/
theorem parameter_right_at (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows)
    {arr : Nat → Nat → Expr → SExpr → Bool} {F : Nat} (A : ArrRightAt defs E olds F env arr) {fuel j : Nat} {k : Kind} {a : Expr} {s : SExpr} {m : Means} {v : Ode.Val}
    (h : parameter defs fuel off shows arr K j k a s = some m) (i : Ode.evalSpec olds F env s = some v) :
    ∃ u : Val, Has defs E a u ∧ k.has u = true ∧ ∀ {E' : Env}, E'.params[j]? = some u → m.Stands defs E' v := by
  have isV : Is olds env s v := ⟨F, i⟩
  unfold parameter at h
  split at h
  · split at h <;> cases h
    obtain ⟨b, rfl, hb⟩ := isBit_right R S (by assumption) isV
    exact ⟨.bool b, hb, by unfold Kind.has; rfl, fun h => ⟨b, rfl, Has.param h⟩⟩
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, rfl, hn⟩ := O hc isV
    exact ⟨.int (n - c), hn, by unfold Kind.has; rfl, fun h => ⟨n, rfl, Has.param h⟩⟩
  · split at h
    · rename_i fit
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n, rfl, hn⟩ := O hc isV
      obtain ⟨n0, n1⟩ := fits_right R fit hn
      exact ⟨.int (n - c), hn, unsigned_has n0 (by rw [Int.natCast_pow] at n1; exact n1), fun h => ⟨n, rfl, Has.param h⟩⟩
    · cases h
  · split at h
    · rename_i fit
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨n, rfl, hn⟩ := O hc isV
      exact ⟨.int (n - c), hn, within_right R fit hn, fun h => ⟨n, rfl, Has.param h⟩⟩
    · cases h
  · dsimp only at h
    have splitOr : ∀ {α : Type} {x y : Option α} {z : α}, (x <|> y) = some z → x = some z ∨ y = some z := fun {α x y z} hh => by cases x with | none => exact .inr hh | some _ => exact .inl hh
    rcases splitOr h with h | h
    · split at h
      · split at h
        · rename_i x a' w m' hx ha
          split at h <;> cases h
          rename_i c
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at c
          obtain ⟨⟨rfl, e⟩, hw⟩ := c
          obtain ⟨_, there, bs, vs, rfl, w0, has, len, dig⟩ := R.names hx
          cases isV.name.symm.trans there
          obtain ⟨el', hel, same⟩ := any_some hw
          cases Kind.same_eq same
          exact ⟨_, has, Kind.looser e (R.width ha hel has), fun h => ⟨bs, vs, rfl, w0, Has.param h, len, dig⟩⟩
        · cases h
      · rename_i x loS hiS _
        split at h
        · rename_i base lo hi m' _
          split at h <;> cases h
          rename_i cond
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cond
          obtain ⟨⟨⟨⟨⟨hm0, hkx⟩, hel⟩, hlo⟩, hhi⟩, hspan⟩ := cond
          cases F with | zero => simp [Ode.evalSpec] at i | succ F' =>
          simp only [Ode.evalSpec] at i
          cases ha_ev : Ode.evalSpec olds F' env (.name x) with
          | none => simp [ha_ev] at i
          | some va =>
            cases va with
            | list bs =>
              cases hlo_ev : Ode.evalSpec olds F' env loS with
              | none => simp [ha_ev, hlo_ev] at i
              | some vlo =>
                cases vlo with
                | int iv =>
                  cases hhi_ev : Ode.evalSpec olds F' env hiS with
                  | none => simp [ha_ev, hlo_ev, hhi_ev] at i
                  | some vhi =>
                    cases vhi with
                    | int jv =>
                      simp only [ha_ev, hlo_ev, hhi_ev] at i
                      by_cases hbounds : 0 ≤ iv ∧ iv ≤ jv ∧ jv ≤ bs.length
                      · simp only [hbounds, and_self, ite_true, Option.some.injEq] at i
                        subst i
                        obtain ⟨_, there, bs', vs, heq_bs, _, hbase, hblen, hdig⟩ := R.names hkx
                        have hx_lu : env.lookup x = some (.list bs) := Is.name ⟨F', ha_ev⟩
                        cases hx_lu.symm.trans there
                        cases heq_bs
                        obtain ⟨el', hel', hsame⟩ := any_some hel
                        cases Kind.same_eq hsame
                        have hkind_base : (Kind.list none (.unsigned 1)).has (.list (vs.map .int)) = true := by
                          cases base with
                          | param k =>
                            unfold Known.element at hel'
                            cases hk : K.takes[k]? with
                            | none => simp [hk] at hel'
                            | some t =>
                              cases t <;> simp [hk] at hel'; cases hel'
                              exact Kind.looser (.inl rfl) (R.kinds hk (.inl hbase.param_inv))
                          | old k =>
                            unfold Known.element at hel'
                            cases hk : K.takes[k]? with
                            | none => simp [hk] at hel'
                            | some t =>
                              cases t <;> simp [hk] at hel'; cases hel'
                              exact Kind.looser (.inl rfl) (R.kinds hk (.inr hbase.old_inv))
                          | here k =>
                            unfold Known.element at hel'
                            obtain ⟨⟨_, n_h, w_h⟩, hfind, he⟩ := Option.map_eq_some_iff.mp hel'
                            injection he with he; subst he
                            have ha_h : K.array (.here k) = some (some n_h) := by simp [Known.array, hfind]
                            have he_h : K.element (.here k) = some (.unsigned 1) := by simp [Known.element, hfind]
                            exact Kind.looser (.inl rfl) (R.width ha_h he_h hbase)
                          | _ => simp [Known.element] at hel'
                        obtain ⟨ds, hds_eq, hsmall, _⟩ := Kind.numbers hkind_base
                        have hvs_eq : vs = ds.map fun d : Nat => (d : Int) :=
                          (List.map_inj_right fun _ _ h => Val.int.inj h).mp (by simpa [Function.comp_def] using Val.list.inj hds_eq)
                        subst hvs_eq
                        obtain ⟨loN, heq_lo, hlo_has⟩ := O hlo ⟨F', hlo_ev⟩
                        cases heq_lo; rw [Int.sub_zero] at hlo_has
                        obtain ⟨hiN, heq_hi, hhi_has⟩ := O hhi ⟨F', hhi_ev⟩
                        cases heq_hi; rw [Int.sub_zero] at hhi_has
                        obtain ⟨hiN2, heq_sp, hlo_has2⟩ := O hspan ⟨F', hhi_ev⟩
                        cases heq_sp
                        have hdiff : jv - iv = (m' : Int) := by
                          have := hlo_has.unique hlo_has2; injection this with h1; omega
                        obtain ⟨start, rfl⟩ := Int.eq_ofNat_of_zero_le hbounds.1
                        have hlen_ds : bs.length = ds.length := by simpa using hblen
                        have hsm_le : start + m' ≤ ds.length := by omega
                        have hslice_bs : ((bs.drop start).take (jv - (start : Int)).toNat) = ((bs.drop start).take m') := by
                          rw [hdiff, Int.toNat_natCast]
                        simp only [Int.toNat_natCast]
                        rw [hslice_bs]
                        let sub := (ds.drop start).take m'
                        have hsub_len : sub.length = m' := by simp [sub]; omega
                        have hsub_small : ∀ d ∈ sub, d < 256 ^ 1 := fun d hd => by
                          have h1 : d ∈ ds.drop start := List.mem_of_mem_take hd
                          have h2 : d ∈ ds := List.mem_of_mem_drop h1
                          simpa using hsmall d h2
                        have hrange : Has defs E (.op .range lo hi) (.list ((List.range m').map fun k : Nat => Val.int ((start : Int) + k))) := by
                          have h1 := hlo_has.op hhi_has (show Op.range.apply (.int start) (.int jv) = some (.list ((List.range (jv - start).toNat).map fun k : Nat => Val.int ((start : Int) + k))) by rfl)
                          rwa [hdiff, Int.toNat_natCast] at h1
                        have helem : element (ds.map fun d : Nat => Val.int d) (.list ((List.range m').map fun k : Nat => Val.int ((start : Int) + k))) = some (.list (sub.map fun d : Nat => Val.int d)) := by
                          rw [element_range_slice (l := ds.map fun d : Nat => Val.int d) m' start (by simp; omega)]
                          simp [sub, List.map_drop, List.map_take]
                        have hidx_has : Has defs E (.index base (.op .range lo hi)) (.list (sub.map fun d : Nat => Val.int d)) :=
                          (by simpa [Function.comp_def] using hbase : Has defs E base (.list (ds.map fun d : Nat => Val.int d))).index hrange helem
                        refine ⟨.list (sub.map fun d : Nat => Val.int d), hidx_has, ?_, fun hp => ?_⟩
                        · simp only [Kind.has, List.length_map, hsub_len, beq_self_eq_true, Bool.true_and]
                          exact hasAll_unsigned hsub_small
                        · refine ⟨(bs.drop start).take m', sub.map fun d : Nat => (d : Int), rfl, by omega, by simpa [Function.comp_def] using Has.param hp, ?_, fun idx hidx => ?_⟩
                          · simp [sub]; omega
                          · have hlt : idx < m' := by simp only [List.length_map, sub, List.length_take, List.length_drop] at hidx; omega
                            have hlt_ds : start + idx < ds.length := by omega
                            have hdig_orig := hdig (start + idx) (by simpa using hlt_ds)
                            simp only [Nat.one_mul, List.getElem_map] at hdig_orig ⊢
                            have hget_bs : ((bs.drop start).take m')[idx]? = bs[start + idx]? := by
                              rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
                            have hget_sub : sub[idx]'(by omega) = ds[start + idx]'hlt_ds := by
                              simp [sub]
                            simp only [Ode.digits, hget_bs]
                            rw [hget_sub]
                            simpa only [Ode.digits] using hdig_orig
                      · simp [hbounds] at i
                    | _ => simp [ha_ev, hlo_ev, hhi_ev] at i
                | _ => simp [ha_ev, hlo_ev] at i
            | _ => simp [ha_ev] at i
        · cases h
      · cases h
    · split at h
      · rename_i m' w'
        split at h <;> cases h
        rename_i c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        obtain ⟨⟨hm, hw⟩, ha⟩ := c
        obtain ⟨bs, ds, rfl, has, hlen, hsmall, hblen, hdig⟩ := A hm hw ha i
        refine ⟨.list (ds.map fun (d : Nat) => .int d), has, ?_, fun hp => ?_⟩
        · simp only [Kind.has, List.length_map, hlen, beq_self_eq_true, Bool.true_and]
          exact hasAll_unsigned hsmall
        · refine ⟨bs, ds.map fun (d : Nat) => (d : Int), rfl, by omega, by simpa [Function.comp_def] using Has.param hp, by simpa [hlen] using hblen, fun idx hidx => ?_⟩
          have hlt : idx < ds.length := by simpa using hidx
          rw [List.getElem_map, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hsmall _ (List.getElem_mem hlt)))]
          exact hdig idx hlt
      · cases h
  · cases h

theorem parameters_right_at (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows)
    {arr : Nat → Nat → Expr → SExpr → Bool} {F : Nat} (A : ArrRightAt defs E olds F env arr) {fuel : Nat} :
    ∀ {ks : List Kind} {j : Nat} {as : List Expr} {xs : List String} {ss : List SExpr} {names : List (String × Means)} {vs : List Ode.Val},
    parameters defs fuel off shows arr K j ks as xs ss = some names → Each (fun s v => Ode.evalSpec olds F env s = some v) ss vs →
    ∃ us, Each (fun a u => Has defs E a u) as us ∧ ks.length = us.length ∧ (∀ x ∈ ks.zip us, x.1.has x.2 = true) ∧
      ∀ {E' : Env}, (∀ (i : Nat) u, us[i]? = some u → E'.params[j + i]? = some u) → ∀ {x m}, names.lookup x = some m → ∃ v, (xs.zip vs).lookup x = some v ∧ m.Stands defs E' v := by
  intro ks
  induction ks with
  | nil =>
    intro j as xs ss names vs h f
    cases as with
    | cons _ _ => cases h
    | nil =>
    cases xs with
    | cons _ _ => cases h
    | nil =>
    cases ss with
    | cons _ _ => cases h
    | nil =>
    cases f; cases h
    exact ⟨[], .nil, rfl, fun _ m => (nomatch m), fun _ _ _ hlu => by cases hlu⟩
  | cons k ks ih =>
    intro j as xs ss names vs h f
    cases as with
    | nil => cases h
    | cons a as =>
    cases xs with
    | nil => cases h
    | cons x xs =>
    cases ss with
    | nil => cases h
    | cons s ss =>
    cases f with | cons h1 frest =>
    unfold parameters at h
    cases hp : parameter defs fuel off shows arr K j k a s with
    | none => rw [hp] at h; cases h
    | some m =>
    cases hps : parameters defs fuel off shows arr K (j + 1) ks as xs ss with
    | none => rw [hp, hps] at h; cases h
    | some rest =>
    rw [hp, hps] at h
    dsimp only at h
    split at h <;> cases h
    rename_i hnx
    obtain ⟨u, hu, hk, hst⟩ := parameter_right_at R O S A hp h1
    obtain ⟨us, hus, hlen, hks, hall⟩ := ih hps frest
    refine ⟨u :: us, .cons hu hus, by simp [hlen], fun y hy => ?_, fun {E'} he {y my} hlu => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hk
      · exact hks y hy
    · simp only [List.lookup_cons, List.zip_cons_cons] at hlu ⊢
      split at hlu
      · cases hlu
        exact ⟨_, rfl, hst (he 0 u rfl)⟩
      · exact hall (fun i u' hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using he (i + 1) u' hi) hlu

theorem isNum_has : ∀ {ps : List Kind} {as : List Expr} {us : List Val},
    Each (fun a u => Has defs E a u) as us → ps.length = us.length →
    (∀ x ∈ ps.zip us, x.1.has x.2 = true) → ∀ {e : Expr},
    ((ps.zip as).any fun (k, a) => a == e && match k with | .int | .unsigned _ | .signed _ => true | _ => false) = true →
    ∃ n : Int, Has defs E e (.int n) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ h; simp at h
  | cons p ps ih =>
    intro as us f hlen hkinds e h
    cases f with
    | nil => simp at hlen
    | @cons a u as' us' ha frest =>
      simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hk⟩ | htail
      · have hkind : p.has u = true := hkinds (p, u) (by simp)
        cases p with
        | int => cases u with | int n => exact ⟨n, ha⟩ | _ => simp [Kind.has] at hkind
        | unsigned w => obtain ⟨n, e', _⟩ := Kind.number hkind; exact ⟨n, e' ▸ ha⟩
        | signed w => obtain ⟨n, e'⟩ := Kind.signed_number hkind; exact ⟨n, e' ▸ ha⟩
        | _ => simp at hk
      · exact ih frest (by simp at hlen; omega) (fun x hx => hkinds x (by simp [hx])) htail

theorem metArg_true (R : Related K defs E env) {ps : List Kind} {as : List Expr} {vs : List Val} {names : List Expr}
    (f : Each (fun a v => Has defs E a v) as vs) (hlen : ps.length = vs.length)
    (hkinds : ∀ x ∈ ps.zip vs, x.1.has x.2 = true) {r : Expr} (h : (r.put as).any (metArg K ps as) = true) :
    True' defs { params := vs, names := names } r := by
  obtain ⟨b, hp, hm⟩ := any_some h
  refine (Expr.put_iff f hp).1 _ ?_
  unfold metArg at hm
  dsimp only at hm
  rcases Bool.or_eq_true_iff.mp hm with h1 | h2
  · have := met_true (names := names) f (by rw [hp]; exact h1)
    exact (Expr.put_iff f hp).2 _ this
  · split at h2
    · rename_i e
      simp only [Bool.and_eq_true] at h2
      obtain ⟨n, hn⟩ := isNum_has f hlen hkinds h2.1
      rcases Bool.or_eq_true_iff.mp h2.2 with hnat | hsub
      · have n0 := natural_right R hnat hn
        exact (Has.num 0).op hn (by simp [Op.apply, n0])
      · cases e with
        | op o_s x one =>
          cases o_s <;> try cases hsub
          cases one with
          | num k1 =>
            cases k1 with
            | zero => simp at hsub
            | succ k1 =>
              cases k1 with
              | succ _ => simp at hsub
              | zero =>
                simp only [Bool.and_eq_true, Bool.or_eq_true] at hsub
                obtain ⟨hge, hne⟩ := hsub
                obtain ⟨vx, v1, hvx, hv1, hsub_op⟩ := hn.op_inv (by decide) (by decide)
                cases hv1.unique (Has.num 1)
                cases vx <;> simp only [Op.apply, reduceCtorEq] at hsub_op
                cases hsub_op
                rename_i vx'
                have h0x := (R.given (List.contains_iff_mem.mp hge)).2
                obtain ⟨v0, vx2, hv0, hvx2, hle_op⟩ := h0x.op_inv (by decide) (by decide)
                cases hv0.unique (Has.num 0); cases hvx.unique hvx2
                simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hle_op
                have hpos : 0 < vx' := by
                  rcases hne with (h1 | h2) | h3
                  · have hg := (R.given (List.contains_iff_mem.mp h1)).2
                    obtain ⟨u1, u2, hu1, hu2, hop⟩ := hg.op_inv (by decide) (by decide)
                    cases hu1.unique hvx; cases hu2.unique (Has.num 0)
                    simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hop
                    have : vx' ≠ 0 := fun e => hop (congrArg Val.int e)
                    omega
                  · have hg := (R.given (List.contains_iff_mem.mp h2)).2
                    obtain ⟨u1, u2, hu1, hu2, hop⟩ := hg.op_inv (by decide) (by decide)
                    cases hu1.unique (Has.num 0); cases hu2.unique hvx
                    simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hop
                    have : vx' ≠ 0 := fun e => hop (congrArg Val.int e.symm)
                    omega
                  · have hg := (R.given (List.contains_iff_mem.mp h3)).2
                    obtain ⟨u1, u2, hu1, hu2, hop⟩ := hg.op_inv (by decide) (by decide)
                    cases hu1.unique (Has.num 0); cases hu2.unique hvx
                    simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hop
                    omega
                exact (Has.num 0).op hn (by simp [Op.apply]; omega)
          | _ => simp at hsub
        | _ => simp at hsub
    · rename_i c x c' x'
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨⟨⟨hx, hc'⟩, hc⟩, hnat⟩, hnum⟩ := h2
      subst hx; subst hc'
      cases hcc : c'.const with
      | none => rw [hcc] at hc; cases hc
      | some m =>
        simp only [hcc, Option.any_some, decide_eq_true_eq] at hc
        obtain ⟨q, hq⟩ := isNum_has f hlen hkinds hnum
        obtain ⟨vx, vc, hvx, hvc, hdiv_op⟩ := hq.op_inv (by decide) (by decide)
        cases hvc.unique (Expr.const_has hcc)
        cases vx <;> simp only [Op.apply, reduceCtorEq] at hdiv_op
        have mpos : (0 : Int) < m := Int.natCast_pos.mpr hc
        simp only [mpos, ite_true, Option.some.injEq, Val.int.injEq] at hdiv_op
        subst hdiv_op
        rename_i vx'
        have hx0 := natural_right R hnat hvx
        obtain ⟨vxN, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
        have hfd : Int.fdiv (vxN : Int) (m : Int) = ((vxN / m : Nat) : Int) := by
          rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt mpos)]; rfl
        have hmul_le : (m : Int) * Int.fdiv (vxN : Int) (m : Int) ≤ (vxN : Int) := by
          rw [hfd]; exact_mod_cast Nat.mul_div_le vxN m
        have hmul_has : Has defs E (.op .mul c' (.op .div x' c')) (.int ((m : Int) * Int.fdiv (vxN : Int) (m : Int))) :=
          (Expr.const_has hcc).op hq (by simp [Op.apply])
        exact hmul_has.op hvx (by simp [Op.apply, hmul_le])
    · rename_i c x b'
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨hc, hnum⟩, hgiv⟩ := h2
      cases hcc : c.const with
      | none => simp [hcc] at hc
      | some m =>
        simp only [hcc, Option.any_some, decide_eq_true_eq] at hc
        obtain ⟨vsub, hvsub⟩ := isNum_has f hlen hkinds hnum
        obtain ⟨vx, v1, hvx, hv1, hsub_op⟩ := hvsub.op_inv (by decide) (by decide)
        cases hv1.unique (Has.num 1)
        cases vx <;> simp only [Op.apply, reduceCtorEq] at hsub_op
        cases hsub_op
        rename_i vx'
        have hg := (R.given (List.contains_iff_mem.mp hgiv)).2
        obtain ⟨vmul, vb, hvmul, hvb, hle_op⟩ := hg.op_inv (by decide) (by decide)
        obtain ⟨vc2, vx2, hvc2, hvx2, hmul_op⟩ := hvmul.op_inv (by decide) (by decide)
        cases hvc2.unique (Expr.const_has hcc); cases hvx2.unique hvx
        cases hmul_op
        cases vb <;> simp only [Op.apply, reduceCtorEq, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hle_op
        rename_i vb'
        have hle' : (m : Int) * (vx' - 1) ≤ vb' := by
          have : (m : Int) * (vx' - 1) = (m : Int) * vx' - (m : Int) := by rw [Int.mul_sub, Int.mul_one]
          omega
        have hmul_has : Has defs E (.op .mul c (.op .sub x (.num 1))) (.int ((m : Int) * (vx' - 1))) :=
          (Expr.const_has hcc).op hvsub (by simp [Op.apply])
        exact hmul_has.op hvb (by simp [Op.apply, hle'])
    · rename_i e b'
      simp only [Bool.and_eq_true] at h2
      obtain ⟨hnum, hcond⟩ := h2
      rcases Bool.or_eq_true_iff.mp hcond with hgiv | hrest
      · exact (R.given (by simpa using hgiv)).2
      · have byGiven {d : Nat} (hb : b'.const = some d) (hgiv : (K.given.any fun g => match g with | .op .lt e' hi => e' == e && hi.const.any (· ≤ d) | _ => false) = true) :
            Has defs E (.op .lt e b') (.bool true) := by
          obtain ⟨g, mg, hg⟩ := List.any_eq_true.mp hgiv
          cases g with
          | op og e' hi =>
            cases og with
            | lt =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hg
              obtain ⟨rfl, hhi⟩ := hg
              obtain ⟨hval, hhic, hle⟩ := any_some hhi
              have hltg := (R.given mg).2
              obtain ⟨ve, vhi, hve, hvhi, hlt2⟩ := hltg.op_inv (by decide) (by decide)
              cases hvhi.unique (Expr.const_has hhic)
              cases ve <;> simp only [Op.apply, reduceCtorEq, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hlt2
              have hlt' : _ < (d : Int) := Int.lt_of_lt_of_le hlt2 (Int.ofNat_le.mpr (of_decide_eq_true hle))
              exact hve.op (Expr.const_has hb) (by simp [Op.apply, hlt'])
            | _ => simp at hg
          | _ => simp at hg
        split at hrest
        · rename_i x m d hb
          obtain ⟨c, hm', hc⟩ := any_some hrest
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hv⟩ := isNum_has f hlen hkinds hnum
          obtain ⟨vx, vm, _, hvm, hop⟩ := hv.op_inv (by decide) (by decide)
          cases hvm.unique (Expr.const_has hm')
          cases vx with
          | int x' =>
            simp only [Op.apply] at hop
            split at hop <;> cases hop
            rename_i pos
            rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)] at hv
            have hlt : x' % (c : Int) < (d : Int) := Int.lt_of_lt_of_le (Int.emod_lt_of_pos x' pos) (Int.ofNat_le.mpr hc.2)
            exact hv.op (Expr.const_has hb) (by simp [Op.apply, hlt])
          | _ => simp [Op.apply] at hop
        · rename_i x m d hb
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨hnat, hrest⟩ := hrest
          obtain ⟨c, hm', hc⟩ := any_some hrest
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨cpos, hgiv⟩ := hc
          obtain ⟨g, mg, hg⟩ := List.any_eq_true.mp hgiv
          cases g with
          | op og x' hi =>
            cases og with
            | lt =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hg
              obtain ⟨rfl, hhi⟩ := hg
              obtain ⟨hval, hhic, hle⟩ := any_some hhi
              have hltg := (R.given mg).2
              obtain ⟨n, hv⟩ := isNum_has f hlen hkinds hnum
              obtain ⟨vx, vm, hvx, hvm, hop⟩ := hv.op_inv (by decide) (by decide)
              cases hvm.unique (Expr.const_has hm')
              cases vx <;> simp only [Op.apply, reduceCtorEq] at hop
              split at hop <;> cases hop
              rename_i xn pos
              have x0 := natural_right R hnat hvx
              obtain ⟨vx2, vhi, hvx2, hvhi, hlt2⟩ := hltg.op_inv (by decide) (by decide)
              cases hvx2.unique hvx
              cases hvhi.unique (Expr.const_has hhic)
              simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hlt2
              rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt pos)] at hv
              obtain ⟨xn', rfl⟩ := Int.eq_ofNat_of_zero_le x0
              have hxlt : xn' < c * d := Nat.lt_of_lt_of_le (Int.ofNat_lt.mp hlt2) (of_decide_eq_true hle)
              have hdiv : xn' / c < d := Nat.div_lt_of_lt_mul hxlt
              have hdiv' : (xn' : Int) / (c : Int) < (d : Int) := by exact_mod_cast hdiv
              exact hv.op (Expr.const_has hb) (by simp [Op.apply, hdiv'])
            | _ => simp at hg
          | _ => simp at hg
        · rename_i d hb
          exact byGiven hb hrest
        · cases hrest
    · cases h2

private theorem evalList_args_at {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} :
    ∀ {s : SExpr} {ss : List SExpr} {vs : List Ode.Val},
      args s = some ss → Ode.evalList (Ode.evalSpec olds F env) s = some vs →
      Each (fun s v => Ode.evalSpec olds F env s = some v) ss vs
  | .nil, ss, vs, hs, hv => by
    simp only [args, Option.some.injEq] at hs; subst hs
    simp only [Ode.evalList, Option.some.injEq] at hv; subst hv
    exact .nil
  | .cons a r, ss, vs, hs, hv => by
    simp only [args] at hs
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hs
    simp only [Ode.evalList] at hv
    cases ha : Ode.evalSpec olds F env a with
    | none => simp [ha] at hv
    | some va =>
    cases hr : Ode.evalList (Ode.evalSpec olds F env) r with
    | none => simp [ha, hr] at hv
    | some vrs =>
      simp only [ha, hr, Option.some.injEq] at hv; subst hv
      exact .cons ha (evalList_args_at hrs hr)
  | .num _, _, _, hs, _ | .name _, _, _, hs, _ | .bin _ _ _, _, _, hs, _ | .ifx _ _ _, _, _, hs, _
  | .index _ _, _, _, hs, _ | .call _ _, _, _, hs, _ | .list _, _, _, hs, _ | .letx _ _ _, _, _, hs, _
  | .each _ _ _ _, _, _, hs, _ | .slice _ _ _, _, _, hs, _ | .withx _ _, _, _, hs, _ => by simp [args] at hs

/-- **Inside of a definition** (with fuel-explicit array argument matching and `evalSpec` fuel decrease). -/
theorem innerArr_right_at (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows)
    {arr : Nat → Nat → Expr → SExpr → Bool} {F : Nat} (A : ArrRightAt defs E olds F env arr) {fuel k : Nat} {as : Expr} {f : String} {s s' : SExpr} {K' : Known} {e' : Expr} {v : Ode.Val}
    (h : innerArr defs olds fuel off shows arr K k as f s = some (K', e', s')) (i : Ode.evalSpec olds (F + 1) env (.call f s) = some v) :
    ∃ E' env' d o, defs[k]? = some d ∧ Ode.findDef olds f = some o ∧ e' = d.body ∧ s' = o.body ∧
      K' = { takes := d.params, names := K'.names, here := d.names, given := d.requires.filter (·.fixed 0), old := false } ∧
      Related K' defs E' env' ∧ Ode.evalSpec olds F env' o.body = some v ∧ ∀ w, Has defs E' d.body w → Has defs E (.use k as) w := by
  unfold innerArr at h
  split at h
  · rename_i d as' o ss hd has hf hss
    split at h
    · rename_i c
      obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨names, hn, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      simp only [Ode.evalSpec] at i
      cases hvs_ev : Ode.evalList (Ode.evalSpec olds F env) s with
      | none => simp [hvs_ev] at i
      | some vs =>
      simp only [hvs_ev] at i
      have hnot_len : (f == "len") = false := by
        have : Ode.native f = false := by simpa using c1
        unfold Ode.native at this; simp only [Bool.or_eq_false_iff] at this; exact this.1
      have hnot_own : Ode.own.contains f = false := by
        have : Ode.native f = false := by simpa using c1
        unfold Ode.native at this; simp only [Bool.or_eq_false_iff] at this; exact this.2
      simp only [hnot_len, Bool.false_eq_true, ite_false, hnot_own, hf] at i
      split at i <;> try cases i
      have hvs := evalList_args_at hss hvs_ev
      obtain ⟨us, hus, len, kinds, all⟩ := parameters_right_at R O S A hn hvs
      have hreq : ∀ r ∈ d.requires, Has defs { params := us, names := d.names } r (.bool true) :=
        fun r hr => metArg_true R hus len kinds (List.all_eq_true.mp c2 r hr)
      refine ⟨{ params := us, names := d.names }, o.params.zip vs, d, o, hd, hf, rfl, rfl, rfl,
        ⟨all (by simp), rfl, rfl, fun {j κ v} hk hv => ?_, fun {j κ} hk => ⟨?_, by simp⟩,
          by simp, fun {r} hr => let ⟨mr, fr⟩ := List.mem_filter.mp hr; ⟨fr, hreq r mr⟩, by simp⟩, i, fun w hw => ?_⟩
      · have hv : us[j]? = some v := by simpa using hv
        exact kinds (κ, v) (List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hk, hv⟩⟩)
      · have lt : j < d.params.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨us[j]'(by omega), by simp⟩
      · exact Has.use hd (Expr.toList_has has hus) len kinds hreq hw
    · cases h
  · cases h

/-- **Inside of a definition** (with array argument matching). -/
theorem innerArr_right (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows)
    {arr : Nat → Nat → Expr → SExpr → Bool} (A : ArrRight defs E olds env arr) {fuel k : Nat} {as : Expr} {f : String} {s s' : SExpr} {K' : Known} {e' : Expr} {v : Ode.Val}
    (h : innerArr defs olds fuel off shows arr K k as f s = some (K', e', s')) (i : Is olds env (.call f s) v) :
    ∃ E' env', Related K' defs E' env' ∧ Is olds env' s' v ∧ ∀ w, Has defs E' e' w → Has defs E (.use k as) w := by
  obtain ⟨F, hF⟩ := i
  cases F with | zero => simp [Ode.evalSpec] at hF | succ F' =>
  obtain ⟨E', env', d, o, _, _, rfl, rfl, _, R', i', out⟩ := innerArr_right_at R O S (fun hm hw ha hf => A hm hw ha ⟨F', hf⟩) h hF
  exact ⟨E', env', R', ⟨F', i'⟩, out⟩

/-- **Inside of a definition**: what the body of the one there is, the body of the one here is, and that is what this one comes to. -/
theorem inner_right (R : Related K defs E env) (O : Shift defs E olds env off) (S : Showing defs E olds env shows) {fuel k : Nat} {as : Expr} {f : String} {s s' : SExpr} {K' : Known} {e' : Expr} {v : Ode.Val}
    (h : inner defs olds fuel off shows K k as f s = some (K', e', s')) (i : Is olds env (.call f s) v) :
    ∃ E' env', Related K' defs E' env' ∧ Is olds env' s' v ∧ ∀ w, Has defs E' e' w → Has defs E (.use k as) w :=
  innerArr_right R O S (fun _ _ h => by cases h) h i
end

/-! ## The places of an array, and its elements -/

/-- Two settings that are one but for the variable `k`: in the first it is a place of the array `a`, in the other it is the element there. -/
structure Moved (defs : List Definition) (k : Nat) (a : Expr) (E E' : Env) : Prop where
  rest : ({ E with vars := [] } : Env) = { E' with vars := [] }
  len : E.vars.length = E'.vars.length
  lt : k < E.vars.length
  same : ∀ i, i ≠ k → E.vars[i]? = E'.vars[i]?
  elem : ∀ {l i v}, Has defs E a (.list l) → E.vars[k]? = some i → element l i = some v → E'.vars[k]? = some v

theorem Moved.more {k : Nat} {a : Expr} {E E' : Env} (M : Moved defs k a E E') (fa : a.fixed 0 = true) (y : Val) :
    Moved defs k a { E with vars := E.vars ++ [y] } { E' with vars := E'.vars ++ [y] } where
  rest := M.rest
  len := by simp [M.len]
  lt := by have := M.lt; simp; omega
  same := fun i h => by
    have := M.same i h; have := M.len
    by_cases lt : i < E.vars.length
    · simp only [List.getElem?_append_left lt, List.getElem?_append_left (M.len ▸ lt), M.same i h]
    · simp only [List.getElem?_append_right (Nat.le_of_not_lt lt), List.getElem?_append_right (M.len ▸ Nat.le_of_not_lt lt), M.len]
  elem := fun {l i v} ha hi he => by
    have hi : E.vars[k]? = some i := by simpa only [List.getElem?_append_left M.lt] using hi
    have ha : Has defs E a (.list l) := (Alike.mk (n := 0) (E := { E with vars := E.vars ++ [y] }) (E' := E) rfl rfl rfl rfl (fun k h => by omega)).to fa _ ha
    simpa only [List.getElem?_append_left (M.len ▸ M.lt)] using M.elem ha hi he

theorem Moved.eval {k : Nat} {a : Expr} (fa : a.fixed 0 = true) : ∀ (n : Nat) {E E' : Env}, Moved defs k a E E' → ∀ e : Expr, Le (Accord.eval defs n E (e.at k a)) (Accord.eval defs n E' e)
  | 0, _, _, _, _ => fun _ h => by simp [Accord.eval] at h
  | n + 1, E, E', M, e => by
    have ih := fun e => Moved.eval fa n M e
    have rest := M.rest
    have params : E.params = E'.params := by have := congrArg Env.params rest; exact this
    have old : E.old = E'.old := by have := congrArg Env.old rest; exact this
    have result : E.result = E'.result := by have := congrArg Env.result rest; exact this
    have names : E.names = E'.names := by have := congrArg Env.names rest; exact this
    intro v h
    cases e <;> simp only [Expr.at] at h
    case var j =>
      split at h
      · rename_i e; subst e
        obtain ⟨l, i, ha, hi, e⟩ := Has.index_inv ⟨n + 1, h⟩
        simpa only [Accord.eval] using M.elem ha hi.var_inv e
      · rename_i e; simp only [Accord.eval] at h ⊢; rw [← M.same j e]; exact h
    all_goals
      unfold Accord.eval at h ⊢
      dsimp only at h ⊢
    case num | truth | nil => exact h
    case param => rw [← params]; exact h
    case old => rw [← old]; exact h
    case result => rw [← result]; exact h
    case here j => rw [params, old, result, names] at h; exact h
    case not b | neg b | len b | part b _ | list b | record _ b =>
      first
        | exact ih _ _ h
        | (split at h
           · rename_i hx; rw [ih _ _ hx]; exact h
           · cases h)
    case op o a b =>
      cases o <;> dsimp only at h ⊢
      case and => exact both_le (ih a) (ih b) v h
      case or => exact either_le (ih a) (ih b) v h
      all_goals
        split at h
        · rename_i hx hy; rw [ih _ _ hx, ih _ _ hy]; exact h
        · cases h
    case ite c a b =>
      split at h
      · rename_i hc; rw [ih _ _ hc]; exact ih _ _ h
      · rename_i hc; rw [ih _ _ hc]; exact ih _ _ h
      · cases h
    case through w l body =>
      split at h
      · rename_i hl; rw [ih _ _ hl]; exact through_le (fun x => Moved.eval fa n (M.more fa x) body) w _ v h
      · cases h
    case index a i | cons a i =>
      split at h
      · rename_i hx hy; rw [ih _ _ hx, ih _ _ hy]; exact h
      · cases h
    case use j args =>
      split at h
      · rename_i d vs hd hv; rw [hd, ih _ _ hv]; exact h
      · cases h

theorem through_on {w : Through} {l : List Val} {f g : Val → Option Val} (h : ∀ x ∈ l, Le (f x) (g x)) : Le (w.apply (l.map f)) (w.apply (l.map g)) := by
  have e : l.map g = l.map fun x => if x ∈ l then g x else f x := List.map_congr_left fun x m => by rw [ite_eq_left m]
  rw [e]
  refine through_le (fun x => ?_) w l
  split
  · exact h x (by assumption)
  · exact Le.refl _

/-- **What is so of each place of an array is so of each element.** -/
theorem at_right {a body : Expr} {w : Through} {v : Val} (fa : a.fixed 0 = true) (h : Has defs E (.through w (.op .range (.num 0) (.len a)) (body.at E.vars.length a)) v) : Has defs E (.through w a body) v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i l hl
    obtain ⟨u, m, hu, hm, e⟩ := (show Has defs E _ _ from ⟨n, hl⟩).op_inv (by decide) (by decide)
    obtain ⟨xs, ha, rfl⟩ := hm.len_inv
    cases hu.unique (Has.num 0)
    obtain ⟨m, hm⟩ := ha
    refine ⟨max n m + 1, ?_⟩
    simp only [eval, eval_mono (Nat.le_max_right n m) hm]
    let g : Val → Option Val := fun i => (element xs i).bind fun x => eval defs (max n m) { E with vars := E.vars ++ [x] } body
    have places : l = (List.range xs.length).map fun (k : Nat) => Val.int k := by
      simp only [Op.apply, Option.some.injEq, Val.list.injEq] at e
      rw [← e]; simp
    have same : (xs.map fun x => eval defs (max n m) { E with vars := E.vars ++ [x] } body) = l.map g := by
      rw [places]
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map]
      by_cases lt : i < xs.length
      · simp [lt, g, element]
      · simp [lt]
    rw [same]
    refine through_on (fun i hi => ?_) _ hn
    intro y hy
    have hy := eval_mono (Nat.le_max_left n m) hy
    rw [places] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have lt := List.mem_range.mp hj
    have el : element xs (.int j) = some xs[j] := by simp [element, lt]
    show (element xs (.int j)).bind _ = some y
    rw [el]
    have M : Moved defs E.vars.length a { E with vars := E.vars ++ [.int j] } { E with vars := E.vars ++ [xs[j]] } := by
      refine ⟨rfl, by simp, by simp, fun i h => ?_, fun {l i v} ha hi he => ?_⟩
      · by_cases lt : i < E.vars.length
        · simp [List.getElem?_append_left lt]
        · have : E.vars.length < i := by omega
          simp [List.getElem?_append_right (Nat.le_of_lt this), show i - E.vars.length ≠ 0 by omega]
      · have hi : Val.int j = i := by simpa using hi
        subst hi
        have ha : Has defs E a (.list l) := (Alike.mk (n := 0) (E := { E with vars := E.vars ++ [.int j] }) (E' := E) rfl rfl rfl rfl (fun k h => by omega)).to fa _ ha
        cases ha.unique ⟨m, hm⟩
        cases el.symm.trans he
        simp
    exact Moved.eval fa _ M body y hy
  · cases hn

/-! ## Two arrays that are equal -/

theorem Has.and_false_inv {a b : Expr} (h : Has defs E (.op .and a b) (.bool false)) : Has defs E a (.bool false) ∨ Has defs E b (.bool false) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  unfold both at hn
  split at hn
  · exact .inl ⟨n, by assumption⟩
  · exact .inr ⟨n, by assumption⟩
  · cases hn
  · cases hn

/-- From an `every` that is false, one case that is. -/
theorem Has.all_false_inv {l body : Expr} (h : Has defs E (.through .all l body) (.bool false)) :
    ∃ xs x, Has defs E l (.list xs) ∧ x ∈ xs ∧ Has defs { E with vars := E.vars ++ [x] } body (.bool false) := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i xs hl
    refine ⟨xs, ?_⟩
    have : ∃ x ∈ xs, eval defs n { E with vars := E.vars ++ [x] } body = some (.bool false) := by
      clear hl
      simp only [Through.apply] at hn
      induction xs with
      | nil => cases hn
      | cons x xs ih =>
        simp only [List.map_cons, List.foldr_cons] at hn
        unfold both at hn
        split at hn
        · exact ⟨x, by simp, by assumption⟩
        · rename_i e _; obtain ⟨y, m, hy⟩ := ih e; exact ⟨y, by simp [m], hy⟩
        · cases hn
        · cases hn
    obtain ⟨x, m, hx⟩ := this
    exact ⟨x, ⟨n, hl⟩, m, ⟨n, hx⟩⟩
  · cases hn

/-- **Two arrays are equal where they have the same length and the same elements**, and where they are not, they are not. -/
theorem arrays_right (R : Related K defs E env) {a b : Expr} {n m : Option Nat} {yes : Bool} (hn : K.array a = some n) (hm : K.array b = some m)
    (h : Has defs E (let all := .through .all (.op .range (.num 0) (.len a)) (.op .eq (.index a (.var K.vars)) (.index b (.var K.vars)))
      if n.isSome && n == m then all else .op .and (.op .eq (.len a) (.len b)) all) (.bool yes)) : Has defs E (.op .eq a b) (.bool yes) := by
  have closed {e : Expr} {n : Option Nat} (h : K.array e = some n) : e.fixed K.vars = true := by unfold Known.array at h; split at h <;> first | rfl | cases h
  obtain ⟨xs, ha, la⟩ := R.array hn
  obtain ⟨ys, hb, lb⟩ := R.array hm
  generalize hx : xs.map Val.int = xs' at ha
  generalize hy : ys.map Val.int = ys' at hb
  have lx : xs'.length = xs.length := by rw [← hx]; simp
  have ly : ys'.length = ys.length := by rw [← hy]; simp
  -- what the two say of one place
  have one {i : Nat} {t : Bool} (h : Has defs { E with vars := E.vars ++ [.int i] } (.op .eq (.index a (.var K.vars)) (.index b (.var K.vars))) (.bool t)) :
      ∃ u v, xs'[i]? = some u ∧ ys'[i]? = some v ∧ decide (u = v) = t := by
    have A := Alike.more E (.int i)
    rw [R.vars] at A
    have at_ {c : Expr} {l : List Val} {u : Val} (fc : c.fixed K.vars = true) (hc : Has defs E c (.list l)) (h : Has defs { E with vars := E.vars ++ [.int i] } (.index c (.var K.vars)) u) : l[i]? = some u := by
      obtain ⟨l', k, hl, hk, e⟩ := h.index_inv
      cases hl.unique (A.to fc _ hc)
      have hk := hk.var_inv
      rw [← R.vars] at hk
      have hk : Val.int i = k := by simpa using hk
      subst hk
      simpa [element] using e
    obtain ⟨u, v, hu, hv, e⟩ := h.op_inv (by decide) (by decide)
    exact ⟨u, v, at_ (closed hn) ha hu, at_ (closed hm) hb hv, by simpa [Op.apply] using e⟩
  have range := (Has.num 0).op ha.len (o := .range) rfl
  have yes_ (h : Has defs E (.through .all (.op .range (.num 0) (.len a)) (.op .eq (.index a (.var K.vars)) (.index b (.var K.vars)))) (.bool true)) (len : xs'.length = ys'.length) : xs' = ys' := by
    obtain ⟨l, hl, all⟩ := h.all_inv
    cases hl.unique range
    apply List.ext_getElem? 
    intro i
    by_cases lt : i < xs'.length
    · obtain ⟨u, v, hu, hv, e⟩ := one (i := i) (by simpa using all (.int (0 + i)) (List.mem_map.mpr ⟨i, List.mem_range.mpr (by simpa using lt), rfl⟩))
      rw [hu, hv, of_decide_eq_true e]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have no_ (h : Has defs E (.through .all (.op .range (.num 0) (.len a)) (.op .eq (.index a (.var K.vars)) (.index b (.var K.vars)))) (.bool false)) : xs' ≠ ys' := by
    obtain ⟨l, x, hl, hx, hb⟩ := h.all_false_inv
    cases hl.unique range
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, v, hu, hv, e⟩ := one (i := i) (by simpa using hb)
    rintro rfl
    rw [hu] at hv
    cases hv
    simp at e
  have eq := ha.op hb (o := .eq) rfl
  suffices s : decide (Val.list xs' = Val.list ys') = yes by rw [s] at eq; exact eq
  have len {t : Bool} (h : Has defs E (.op .eq (.len a) (.len b)) (.bool t)) : decide (xs'.length = ys'.length) = t := by
    have := h.unique (ha.len.op hb.len (o := .eq) rfl)
    cases this
    rw [Bool.eq_iff_iff]; simp; omega
  dsimp only at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp c.1
    have same : xs'.length = ys'.length := by rw [lx, ly, la l rfl, lb l c.2.symm]
    cases yes
    · simpa using no_ h
    · simpa using yes_ h same
  · cases yes
    · rcases h.and_false_inv with h | h
      · have := of_decide_eq_false (len h)
        simp only [Val.list.injEq, decide_eq_false_iff_not]
        rintro rfl; exact this rfl
      · simpa using no_ h
    · obtain ⟨h1, h2⟩ := h.and_inv
      simpa using yes_ h2 (of_decide_eq_true (len h1))

/-! ## The two together -/

/-- What a fact says of a definition and a number that is written out: what it comes to passes the test. -/
theorem Told.call {o f : String} {as : SExpr} {n : Int} {t : Bool} (i : Told olds env (.bin o (.call f as) (.num n), t)) :
    ∃ u, Is olds env (.call f as) u ∧ ∀ v : Int, u = .int v → told.may o t v n = true := by
  have no := i.plain (by simp [Ode.Asserts]) (by simp [Ode.Asserts])
  obtain ⟨u, v, hu, hv, _⟩ := i.sides no
  cases hv.num.1
  exact ⟨u, hu, fun v e => may_of (i.says no (e ▸ hu) hv)⟩

theorem array_closed {a : Expr} (h : (K.array a).isSome = true) : a.fixed 0 = true := by
  unfold Known.array at h
  split at h <;> first | rfl | cases h

theorem orElse_some {α : Type} {a b : Option α} {c : α} (h : (a <|> b) = some c) : a = some c ∨ b = some c := by
  cases a with
  | none => exact .inr h
  | some x => exact .inl h

/-- The rules that ask for nothing but the parts. -/
theorem alike_right (R : Related K defs E env) {fuel : Nat} {off : Expr → SExpr → Option Int} (O : Shift defs E olds env off) : Shift defs E olds env (alike defs fuel K off) := by
  intro e s c v h i
  have W : ∀ {e : Expr} {n : Int}, fits defs 4 fuel K e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < 4294967296 := fun h x => by simpa using fits_right R h x
  unfold alike at h
  rcases orElse_some h with h | h
  · exact low_right R h i
  rcases orElse_some h with h | h
  · exact operation_right O h i
  rcases orElse_some h with h | h
  · exact place_right R O.same h i
  split at h
  · rename_i h'
    cases h
    suffices ∃ n : Int, v = .int n ∧ Has defs E e (.int n) by simpa using this
    simp only [Bool.or_eq_true] at h'
    rcases h' with h | h
    · exact turned_right O.same W h i
    · exact unfolded_right R O.same W h i
  · cases h

theorem agreed_all {l : List (Option Int)} {n : Int} (h : agreed l = some n) : ∀ o ∈ l, o = some n := by
  unfold agreed at h
  split at h
  · split at h <;> cases h
    rename_i m l c
    intro o m
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · exact eq_of_beq (List.all_eq_true.mp c o m)
  · cases h

/-- **What `offset` says is how much more the one number is, and what `shows` says is so.** -/
theorem offset_shows : ∀ (fuel : Nat),
    (∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Shift defs E olds env (offset defs olds fuel K)) ∧
    (∀ {K : Known} {E : Env} {env : List (String × Ode.Val)}, Related K defs E env → Showing defs E olds env (shows defs olds fuel K)) := by
  intro fuel
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ _ h => by simp [offset] at h, fun _ _ _ _ h => by simp [shows] at h⟩
  | succ fuel ih =>
    obtain ⟨O, S⟩ := ih
    constructor
    · intro K E env R e s c v h i
      unfold offset at h
      dsimp only at h
      rcases orElse_some h with h | h
      · exact leWord_right R (Shift.same (O R)) h i
      -- of a sum, by its parts
      obtain ⟨vs, hvs, out⟩ := R.sumThere i
      suffices part : Shift defs E olds env _ by
        obtain ⟨ms, e, comes⟩ := over_right part h hvs
        exact ⟨_, out ms e, R.sum.mp comes⟩
      clear h hvs out i
      intro e s d v hd i
      rcases orElse_some hd with h | h
      · exact alike_right R (O R) h i
      clear hd
      split at h
      · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨n, rfl, hn⟩ := O R.closed h i
        exact ⟨n, rfl, Has.here (by rw [R.here]; exact hx) hn⟩
      · -- of a choice, by each side of it that may be
        rename_i t a b _
        split at h
        · have all := agreed_all h
          have side {v : Bool} {l : SExpr} (m : (v, l) ∈ [(true, a), (false, b)]) (ht : Is olds env t (.bool v)) {u : Ode.Val} (hl : Is olds env l u) : ∃ n : Int, u = .int n ∧ Has defs E e (.int (n - d)) := by
            obtain ⟨A, mA, hA⟩ := cases_right v t (.of_value ht)
            have may : A ∈ (cases v t).filter fun A => !K.given.any (shows defs olds fuel K A false) := List.mem_filter.mpr ⟨mA, by
              simp only [Bool.not_eq_true', List.any_eq_false]
              intro g mg out
              cases (S R out hA).unique (R.given mg).2⟩
            have h := all _ (List.mem_filterMap.mpr ⟨_, m, if_neg fun none => by rw [List.isEmpty_iff.mp none] at may; cases may⟩)
            obtain ⟨n, rfl, hn⟩ := O R h hl
            refine ⟨n, rfl, ?_⟩
            split at hn
            · split at hn
              · rename_i h1; exact (S R (List.all_eq_true.mp h1 _ may) hA).ite (by simpa using hn)
              · split at hn
                · rename_i h1; exact (S R (List.all_eq_true.mp h1 _ may) hA).ite (by simpa using hn)
                · exact hn
            · exact hn
          rcases i.ifx with ⟨ht, i⟩ | ⟨ht, i⟩
          · exact side (by simp) ht i
          · exact side (by simp) ht i
        · cases h
      · obtain ⟨⟨K', e', s'⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨E', env', R', i', out⟩ := inner_right R (O R) (S R) hi i
        obtain ⟨n, rfl, hn⟩ := O R' h i'
        exact ⟨n, rfl, out _ hn⟩
      · split at h
        · rename_i d ss hd has
          obtain ⟨c, h⟩ := Option.ite_none_right_eq_some.mp h
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
          obtain ⟨vs, hs, _, i'⟩ := i.call c.1 hd has
          cases findDef_name hd
          obtain ⟨n, rfl, hn⟩ := added_right R O S c.2 c.1 hd hs i'
          exact ⟨n, rfl, by simpa using hn⟩
        · cases h
      · rename_i a body _
        split at h
        · rename_i c
          obtain ⟨n, rfl, hn⟩ := O R h i
          exact ⟨n, rfl, at_right (array_closed c) (by rw [R.vars]; exact hn)⟩
        · cases h
      · cases h
    · intro K E env R A yes e h hA
      have S' {yes e} (h : shows defs olds fuel K A yes e = true) : Has defs E e (.bool yes) := S R h hA
      unfold shows at h
      simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · obtain ⟨f, mf, h⟩ := List.any_eq_true.mp h
        exact told_right R (level_right R (O R)) h (hA f mf)
      · obtain ⟨rfl, h⟩ := Bool.and_eq_true_iff.mp h
        exact (R.given (List.contains_iff_mem.mp h)).2
      · split at h
        · cases eq_of_beq h; exact Has.truth _
        · simpa using (S' h).not
        · rename_i a b
          cases yes
          · simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true] at h
            exact .and_false (h.imp S' S')
          · simp only [ite_true, Bool.and_eq_true] at h
            exact (S' h.1).and_ fun _ => S' h.2
        · rename_i a b
          cases yes
          · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
            exact (S' h.1).or_ fun _ => S' h.2
          · simp only [ite_true, Bool.or_eq_true] at h
            exact .or_true (h.imp S' S')
        · rename_i c a b
          simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩
          · exact (S' h1).ite (by simpa using S' h2)
          · exact (S' h1).ite (by simpa using S' h2)
          · obtain ⟨t, ht⟩ := sure_right R (eq_of_beq h1)
            have when : Related (K.and (c.known t)) defs E env := R.and fun g m _ => known_right ht g m
            cases t
            · exact ht.ite (by simpa using S when h3 hA)
            · exact ht.ite (by simpa using S when h2 hA)
        · rename_i a b
          obtain ⟨u, v, hu, hv, e⟩ := (S' h).op_inv (by decide) (by decide)
          refine hu.op hv ?_
          simp only [Op.apply, Option.some.injEq, Val.bool.injEq] at e ⊢
          cases yes <;> simpa using e
        · rename_i a b
          split at h
          · rename_i n m hn hm
            exact arrays_right R hn hm (S' h)
          · obtain ⟨t, ht, h⟩ := (S' h).ite_inv
            cases t
            · obtain ⟨u, e, hb⟩ := (show Has defs E (.not b) (.bool yes) by simpa using h).not_inv
              cases e
              exact ht.op hb (by cases u <;> simp [Op.apply])
            · exact ht.op (show Has defs E b (.bool yes) by simpa using h) (by cases yes <;> simp [Op.apply])
        · obtain ⟨x, hx, h⟩ := Option.any_eq_true _ _ |>.mp h
          exact Has.here (by rw [R.here]; exact hx) (S R.closed h hA)
        · rename_i w lo hi body
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
          rcases h with ⟨rfl, h⟩ | ⟨hw, h⟩
          · split at h
            · obtain ⟨xs, x, hl, hx, hb⟩ := (S' h).any_inv
              obtain ⟨b, e, hb⟩ := hb.not_inv
              cases b <;> cases e
              exact .all_false hl hx hb
            · obtain ⟨xs, hl, all⟩ := (S' h).all_inv
              refine .any_false hl fun x hx => ?_
              obtain ⟨b, e, hb⟩ := (all x hx).not_inv
              cases b <;> cases e
              exact hb
            · cases h
          · rcases h with ⟨hy, h⟩ | h
            · -- of none it is so
              obtain ⟨u, v, hu, hv, e⟩ := (S' h).op_inv (by decide) (by decide)
              cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq] at e
              rename_i b a
              have le : b ≤ a := by simpa using e
              have range := hv.op hu (o := .range) (defs := defs) rfl
              rw [Int.toNat_eq_zero.mpr (show b - a ≤ 0 by omega)] at range
              rcases hw with hw | hw <;> cases eq_of_beq hw <;> cases yes <;> simp at hy
              · exact Has.all range fun x hx => by simp at hx
              · exact Has.any_false range fun x hx => by simp at hx
            · obtain ⟨⟨s, t⟩, mf, h⟩ := List.any_eq_true.mp h
              have hf := hA _ mf
              dsimp only at h
              split at h
              · rename_i o f as n
                obtain ⟨wrong, h⟩ := Bool.and_eq_true_iff.mp h
                split at h
                · rename_i d as' hd has
                  have native : Ode.native f = false := by simpa using (Bool.and_eq_true_iff.mp h).1
                  have hr := (Bool.and_eq_true_iff.mp h).2
                  obtain ⟨u, hu, may⟩ := hf.call
                  cases findDef_name hd
                  obtain ⟨vs, hvs, _, i⟩ := hu.call native hd has
                  obtain ⟨v01, out⟩ := ranged_right R O S hr native hd hvs i
                  have right : u = .int (if yes then 1 else 0) := by
                    rcases v01 with rfl | rfl <;> cases yes <;> first | rfl | (have := may _ rfl; simp [this] at wrong)
                  have out := out right
                  rcases hw with hw | hw <;> cases eq_of_beq hw <;> simpa using out
                · cases h
              · cases h
        · rename_i w a body _
          obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
          exact at_right (array_closed h1) (by rw [R.vars]; exact S' h)
        · rename_i k as
          obtain ⟨⟨s, t⟩, mf, h⟩ := List.any_eq_true.mp h
          have hf := hA _ mf
          dsimp only at h
          split at h
          · rename_i o f ss n
            obtain ⟨⟨K', e', s'⟩, hi, h⟩ := Option.any_eq_true _ _ |>.mp h
            obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨u, hu, may⟩ := hf.call
            obtain ⟨E', env', R', i', out⟩ := inner_right R (O R) (S R) hi hu
            obtain ⟨⟨B, l⟩, mB, hB, hl⟩ := branches_right s' u i'
            have h := List.all_eq_true.mp h _ mB
            dsimp only at h
            split at h
            · rename_i v
              have := may v hl.num.1
              simp only [this, Bool.not_true, Bool.false_or] at h
              exact out _ (S R' h hB)
            · cases h
          · cases h
        · cases h

theorem offset_right (R : Related K defs E env) (fuel : Nat) : Shift defs E olds env (offset defs olds fuel K) := (offset_shows fuel).1 R
theorem number_right (R : Related K defs E env) (fuel : Nat) : Right defs E olds env (number defs olds fuel K) := Shift.same (offset_right R fuel)
theorem shows_right (R : Related K defs E env) (fuel : Nat) : Showing defs E olds env (shows defs olds fuel K) := (offset_shows fuel).2 R

/-! ## Promises -/

/-- What `together` lists is so where all the assertions hold. -/
theorem together_right {facts : List SExpr} (h : ∀ s ∈ facts, Ode.Asserts olds env s) : ∀ f ∈ together facts, Told olds env f := by
  intro f m
  obtain ⟨s, ms, m⟩ := List.mem_flatMap.mp m
  split at m
  · split at m
    · rename_i A e
      obtain ⟨B, mB, hB⟩ := cases_right true s (.inl (h s ms))
      rw [e] at mB; cases List.mem_singleton.mp mB
      exact hB f m
    · simp at m
  · simp at m

/-- **Where `promised` says yes, the clause of Accord 1 is true wherever the assertions hold.** -/
theorem promised_right (R : Related K defs E env) {fuel : Nat} {facts : List SExpr} {e : Expr} (h : promised defs olds fuel K facts e = true) (i : ∀ s ∈ facts, Ode.Asserts olds env s) :
    True' defs E e := by
  obtain ⟨s, ms, h⟩ := List.any_eq_true.mp h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨A, mA, hA⟩ := cases_right true s (.inl (i s ms))
  exact shows_right R fuel (List.all_eq_true.mp h _ mA) (told_append hA (together_right i))

/-- What a definition of the restated contract comes to. -/
theorem gives_right (R : Related K defs E env) {fuel : Nat} : Right defs E olds env (gives defs olds fuel K) := by
  intro e s v h i
  unfold gives at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact number_right R fuel h i
  · split at h
    · split at h
      · rename_i d as hd has
        obtain ⟨native, h⟩ := Bool.and_eq_true_iff.mp h
        split at h
        · rename_i ns hb
          obtain ⟨vs, hs, _, i⟩ := i.call (by simpa using native) hd has
          obtain ⟨_, _, all⟩ := bindings_right R (offset_right R fuel) (shows_right R fuel) hb hs
          exact number_right (R.rename fun h => by obtain ⟨_, _, v, there, st⟩ := all h; exact ⟨v, there, st⟩) fuel h i
        · cases h
      · cases h
    · cases h

end
end Accord
