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

theorem Is.of_name {x : String} {v : Ode.Val} (h : env.lookup x = some v) : Is olds env (.name x) v := ⟨1, by simp [Ode.evalSpec, h]⟩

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

theorem isKind_eq {there : Option Kind} {k : Kind} (h : Same.isKind there k = true) : there = some k := by
  unfold Same.isKind at h
  split at h
  · rw [Kind.same_eq h]
  · cases h

/-! ## What the names have to do with each other -/

open Same in
/-- The names of the restated contract (`env`) and those of Accord 1 (`E`) stand for the same things. -/
structure Related (K : Known) (defs : List Definition) (E : Env) (env : List (String × Ode.Val)) : Prop where
  /-- An array: the one side has its bytes, the other its elements. -/
  array : ∀ {e x w}, K.array e x = some w → ∃ (bs : List Ode.Val) (vs : List Nat), env.lookup x = some (.list bs) ∧
    Has defs E e (.list (vs.map fun (n : Nat) => .int n)) ∧ bs.length = w * vs.length ∧ ∀ i (h : i < vs.length), Ode.digits bs w (w * i) = some (vs[i] : Int)
  var : ∀ {x v}, K.vars.lookup x = some v → ∃ n : Int, env.lookup x = some (.int n) ∧ E.vars[v]? = some (.int n)
  lets : ∀ {x d}, K.vars.lookup x = none → K.lets.lookup x = some d → ∃ n : Int, env.lookup x = some (.int n) ∧ ∀ vs, Has defs { E with vars := vs } d (.int n)
  result : ∀ {x}, K.vars.lookup x = none → K.lets.lookup x = none → K.result = some x → ∃ n : Int, env.lookup x = some (.int n) ∧ E.result = some (.int n)
  len : ∀ {x k}, K.vars.lookup x = none → K.lets.lookup x = none → K.result ≠ some x → K.lens.lookup x = some k → ∃ n : Int, env.lookup x = some (.int n) ∧
    Has defs E (.len (.param k)) (.int n) ∧ Has defs E (.len (.old k)) (.int n)
  /-- A number: the whole register on the one side, and its lowest bytes on the other. -/
  register : ∀ {x k w}, K.register x k = true → K.takes[k]? = some (.unsigned w) → ∃ n : Nat, env.lookup x = some (.int n) ∧ n < 2 ^ 64 ∧
    E.params[k]? = some (.int (n % 256 ^ w : Nat)) ∧ E.old[k]? = some (.int (n % 256 ^ w : Nat))
  /-- A flag: 0 or 1 in the lowest byte of the register. -/
  flag : ∀ {x k}, K.register x k = true → K.takes[k]? = some .bool → ∃ n : Nat, env.lookup x = some (.int n) ∧
    E.params[k]? = some (.bool (decide (n % 256 = 1))) ∧ E.old[k]? = some (.bool (decide (n % 256 = 1)))
  last : ∀ {x v}, K.last = some (x, v) → ∃ n : Int, env.lookup x = some (.int n) ∧ (1 ≤ n → E.vars[v]? = some (.int (n - 1)))
  here : E.names = K.here
  /-- An element of an array is a number of its kind. -/
  small : ∀ {k : Nat} {l : Option Nat} {w : Nat}, K.takes[k]? = some (Kind.list l (.unsigned w)) → ∀ v : Val, E.params[k]? = some v ∨ E.old[k]? = some v →
    ∃ vs : List Nat, v = .list (vs.map fun (n : Nat) => .int n) ∧ (∀ x ∈ vs, x < 256 ^ w) ∧ ∀ m, l = some m → vs.length = m

open Same
section
variable {defs : List Definition} {K : Known} {E : Env} {olds : List Def} {env : List (String × Ode.Val)}

/-- What a rule has to do: the value on the one side is a number, and the other side has it too. -/
def Right (defs : List Definition) (E : Env) (olds : List Def) (env : List (String × Ode.Val)) (same : Expr → SExpr → Bool) : Prop :=
  ∀ {e s v}, same e s = true → Is olds env s v → ∃ n : Int, v = .int n ∧ Has defs E e (.int n)

theorem constant_right : Right defs E olds env constant := by
  intro e s v h i
  unfold constant at h
  split at h
  · cases hm : e.const with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.any_some, beq_iff_eq] at h
      subst h
      exact ⟨m, i.num.1, Expr.const_has hm⟩
  · cases h

theorem named_right (R : Related K defs E env) : Right defs E olds env (named K) := by
  intro e s v h i
  unfold named at h
  split at h
  · rename_i x
    have look := i.name
    split at h
    · rename_i v' _ hv
      obtain ⟨n, a, b⟩ := R.var hv
      cases eq_of_beq h
      exact ⟨n, Option.some.inj (look.symm.trans a), Has.var b⟩
    · rename_i d hv hd
      obtain ⟨n, a, b⟩ := R.lets hv hd
      cases eq_of_beq h
      exact ⟨n, Option.some.inj (look.symm.trans a), b E.vars⟩
    · rename_i hv hd
      split at h
      · rename_i hr
        obtain ⟨n, a, b⟩ := R.result hv hd (by simpa using hr)
        cases eq_of_beq h
        exact ⟨n, Option.some.inj (look.symm.trans a), Has.result b⟩
      · rename_i hr
        have hr : K.result ≠ some x := by simpa using hr
        have num {k : Nat} (h : (K.names.lookup x == some k && isKind K.takes[k]? (.unsigned 8)) = true) :
            ∃ n : Nat, v = .int n ∧ E.params[k]? = some (.int n) ∧ E.old[k]? = some (.int n) := by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨n, a, lt, b, c⟩ := R.register (x := x) (k := k) (w := 8) (by simp [Known.register, h.1, hv, hd, hr]) (isKind_eq h.2)
          rw [Nat.mod_eq_of_lt (by simpa using lt)] at b c
          exact ⟨n, Option.some.inj (look.symm.trans a), b, c⟩
        split at h
        · rename_i k j hl
          obtain ⟨n, a, b, c⟩ := R.len hv hd hr hl
          cases eq_of_beq h
          exact ⟨n, Option.some.inj (look.symm.trans a), b⟩
        · rename_i k j hl
          obtain ⟨n, a, b, c⟩ := R.len hv hd hr hl
          cases eq_of_beq h
          exact ⟨n, Option.some.inj (look.symm.trans a), c⟩
        · obtain ⟨n, a, b, _⟩ := num h; exact ⟨n, a, Has.param b⟩
        · obtain ⟨n, a, _, c⟩ := num h; exact ⟨n, a, Has.old c⟩
        · cases h
  · cases h

theorem narrow_right (R : Related K defs E env) : Right defs E olds env (narrow K) := by
  intro e s v h i
  have main {o : String} {x : String} {m : Int} {k : Nat} (h : (o == "%" && K.register x k && (match K.takes[k]? with | some (.unsigned w) => m == ((256 ^ w : Nat) : Int) | _ => false)) = true)
      (i : Is olds env (.bin o (.name x) (.num m)) v) : ∃ n : Nat, v = .int n ∧ E.params[k]? = some (.int n) ∧ E.old[k]? = some (.int n) := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hr⟩, hm⟩ := h
    split at hm
    · rename_i w hw
      have hm := eq_of_beq hm
      obtain ⟨n, a, _, b, c⟩ := R.register hr hw
      obtain ⟨y, z, hy, hz, hv⟩ := i.bin
      cases hy.name.symm.trans a
      cases hz.num.1
      subst hm
      refine ⟨n % 256 ^ w, ?_, b, c⟩
      have pos : (0 : Int) < ((256 ^ w : Nat) : Int) := by exact_mod_cast Nat.pos_of_ne_zero (by simp)
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, pos] at hv
      rw [← Option.some.inj hv]; norm_cast
    · cases hm
  unfold narrow at h
  split at h
  · obtain ⟨n, a, b, _⟩ := main h i; exact ⟨n, a, Has.param b⟩
  · obtain ⟨n, a, _, c⟩ := main h i; exact ⟨n, a, Has.old c⟩
  · cases h

theorem lastOne_right (R : Related K defs E env) : Right defs E olds env (lastOne K) := by
  intro e s v h i
  unfold lastOne at h
  split at h
  · rename_i o x m n u hl
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    obtain ⟨n, a, b⟩ := R.last hl
    obtain ⟨y, z, hy, hz, hv⟩ := i.bin
    cases hy.name.symm.trans a
    cases hz.num.1
    simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at hv
    split at hv <;> cases hv
    exact ⟨n - 1, rfl, Has.var (b (by assumption))⟩
  · cases h

theorem operation_right {same : Expr → SExpr → Bool} (S : Right defs E olds env same) : Right defs E olds env (operation same) := by
  intro e s v h i
  unfold operation at h
  split at h
  · rename_i p x y o a b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ho, hx⟩, hy⟩ := h
    obtain ⟨u, w, hu, hw, hv⟩ := i.bin
    obtain ⟨n, rfl, hn⟩ := S hx hu
    obtain ⟨m, rfl, hm⟩ := S hy hw
    cases p <;> simp only [operation.sign, Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
      simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at hv
    case add | mul => cases hv; exact ⟨_, rfl, hn.op hm rfl⟩
    case sub => split at hv <;> cases hv; exact ⟨_, rfl, hn.op hm rfl⟩
    case mod =>
      split at hv <;> cases hv
      rename_i pos
      exact ⟨_, rfl, hn.op hm (by simp only [Op.apply, pos, ite_true]; rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt pos)])⟩
    all_goals
      split at hv <;> cases hv
      rename_i pos
      exact ⟨_, rfl, hn.op hm (by simp only [Op.apply, pos, and_self, ite_true])⟩
  · cases h

/-! ### Words -/

theorem apply_mod {a b : Nat} (h : 0 < b) : Op.mod.apply (.int a) (.int b) = some (.int ((a % b : Nat) : Int)) := by
  have p : (0 : Int) < (b : Int) := by exact_mod_cast h
  simp only [Op.apply, p, ite_true]; rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt p)]; rfl

theorem apply_div {a b : Nat} (h : 0 < b) : Op.div.apply (.int a) (.int b) = some (.int ((a / b : Nat) : Int)) := by
  have p : (0 : Int) < (b : Int) := by exact_mod_cast h
  simp only [Op.apply, p, ite_true]; rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt p)]; rfl

theorem apply_mul {a b : Nat} : Op.mul.apply (.int a) (.int b) = some (.int ((a * b : Nat) : Int)) := rfl
theorem apply_add {a b : Nat} : Op.add.apply (.int a) (.int b) = some (.int ((a + b : Nat) : Int)) := rfl

theorem binop_mod {a b : Int} {v : Ode.Val} (h : Ode.binop "%" (.int a) (.int b) = some v) : 0 < b ∧ v = .int (a % b) := by
  simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at h
  split at h <;> cases h
  exact ⟨by assumption, rfl⟩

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

theorem Has.index_inv {a i : Expr} {v : Val} (h : Has defs E (.index a i) v) : ∃ l k, Has defs E a (.list l) ∧ Has defs E i k ∧ element l k = some v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n =>
  simp only [eval] at hn
  split at hn
  · rename_i l k hl hk; exact ⟨l, k, ⟨n, hl⟩, ⟨n, hk⟩, hn⟩
  · cases hn

theorem xor_small {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) : a ^^^ b < 4294967296 := Nat.xor_lt_two_pow (n := 32) ha hb


theorem word_right (R : Related K defs E env) : ∀ {fuel : Nat} {E' : Env} {e : Expr} {n : Int}, E'.params = E.params → E'.old = E.old → E'.names = E.names →
    word defs K fuel e = true → Has defs E' e (.int n) → 0 ≤ n ∧ n < 4294967296 := by
  intro fuel
  induction fuel with
  | zero => intro E' e n _ _ _ h; simp [word] at h
  | succ fuel ih =>
    intro E' e n hp ho hn h x
    unfold word at h
    split at h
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
      simp only [Bool.and_eq_true] at h
      obtain ⟨u, v, hu, hv, e⟩ := x.op_inv (by decide) (by decide)
      cases u <;> cases v <;> simp only [Op.apply, reduceCtorEq] at e
      split at e <;> cases e
      rename_i u v c
      have a1 := (ih hp ho hn h.1 hu).2; have b1 := (ih hp ho hn h.2 hv).2
      have := xor_small (a := u.toNat) (b := v.toNat) (by omega) (by omega)
      omega
    all_goals try (
      rename_i k i
      split at h
      · rename_i l w hk
        obtain ⟨a, j, ha, _, e⟩ := x.index_inv
        have there : E.params[k]? = some (.list a) ∨ E.old[k]? = some (.list a) := by
          obtain ⟨m, hm⟩ := ha
          cases m with | zero => simp [eval] at hm | succ m => simp only [eval] at hm; first | exact .inl (hp ▸ hm) | exact .inr (ho ▸ hm)
        obtain ⟨vs, same, lt, _⟩ := R.small hk _ there
        cases same
        cases j with
        | int j =>
          simp only [element] at e
          split at e
          · obtain ⟨y, hy, ey⟩ := List.mem_map.mp (List.mem_of_getElem? e)
            cases ey
            have le : 256 ^ w ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) (of_decide_eq_true h)
            have := lt y hy
            omega
          · cases e
        | list js =>
          simp only [element, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at e
        | _ => simp [element] at e
      · cases h)
    · rename_i k
      split at h
      · rename_i x' hk
        obtain ⟨e, he, hv⟩ := x.here_inv
        rw [hn, R.here, hk] at he; cases he
        exact ih (E' := { E' with vars := [] }) hp ho hn h hv
      · cases h
    · rename_i k args
      split at h
      · rename_i d as hd has
        split at h
        · rename_i a p q b r hb
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, hw⟩, hc⟩ := h
          split at hc
          · rename_i p' q' r' hp' hq' hr'
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨d', vs, hd', hargs, hbody⟩ := x.use_inv
            cases hd.symm.trans hd'
            exact turned_small hp' hq' hr' hc.1 hc.2 (fun m hm => ih hp ho hn hw hm) ((Expr.put_iff (Expr.toList_inv has hargs) hb).2 _ hbody)
          · cases hc
        · cases h
      · cases h
    · cases h

theorem turned_right {same : Expr → SExpr → Bool} (S : Right defs E olds env same) {word : Expr → Bool} (W : ∀ {e : Expr} {n : Int}, word e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < 4294967296) :
    Right defs E olds env (turned word same) := by
  intro e s v h i
  unfold turned at h
  split at h
  · rename_i x p q y r o o' a m k
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ho, ho'⟩, hm⟩, hxy⟩, hw⟩, hs⟩, k0⟩, k1⟩, hq⟩, hp⟩, hr⟩ := h
    cases eq_of_beq ho; cases eq_of_beq ho'; cases eq_of_beq hm; cases eq_of_beq hxy
    have k0 := of_decide_eq_true k0; have k1 := of_decide_eq_true k1
    have hq := eq_of_beq hq; have hp := eq_of_beq hp; have hr := eq_of_beq hr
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
    have wd : words = 4294967296 := rfl
    rw [show ((n : Int) % (words : Int)) = (n : Int) from Int.emod_eq_of_lt (by omega) (by rw [wd]; omega)] at hv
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


theorem place_right (R : Related K defs E env) {same : Expr → SExpr → Bool} (S : Right defs E olds env same) : Right defs E olds env (place K same) := by
  intro e s v h i
  unfold place at h
  split at h
  · rename_i a j x i'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨bs, vs, there, ha, len, dig⟩ := R.array h.1
    obtain ⟨l, k, hl, hk, k0, e⟩ := i.index
    cases hl.name.symm.trans there
    obtain ⟨n, same, hn⟩ := S h.2 hk
    cases same
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have lt : k.toNat < vs.length := by omega
    have d := dig k.toNat lt
    simp only [Ode.digits, Nat.one_mul, e] at d
    split at d
    · rename_i y more hy hm
      cases hy; cases hm
      have : y = (vs[k.toNat] : Int) := by have := Option.some.inj d; omega
      exact ⟨_, rfl, ha.index hn (by simp [element, k0, this, lt])⟩
    · cases d
  · rename_i a j f x i'
    split at h
    · rename_i w hw
      simp only [Bool.and_eq_true] at h
      obtain ⟨hf, at_⟩ := h
      have view : Ode.own.contains f = true ∧ Ode.viewWidth f = w ∧ 0 < w := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> decide
      obtain ⟨own, width, pos⟩ := view
      obtain ⟨bs, vs, there, ha, len, dig⟩ := R.array hw
      obtain ⟨l, k, d, hl, hk, k0, e, rfl⟩ := i.view own (by omega)
      cases hl.name.symm.trans there
      rw [width] at e
      -- the element that is read, and that its number has the value on the other side
      obtain ⟨m, km, hm⟩ : ∃ m : Nat, k = ((w * m : Nat) : Int) ∧ Has defs E j (.int m) := by
        unfold place.at_ at at_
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
      have lt : m < vs.length := by
        rcases Nat.lt_or_ge m vs.length with h | h
        · exact h
        · have := Nat.mul_le_mul_left w h; omega
      cases (dig m lt).symm.trans e
      exact ⟨_, rfl, ha.index hm (by simp [element, lt])⟩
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

theorem unfolded_right {same : Expr → SExpr → Bool} (S : Right defs E olds env same) {word : Expr → Bool} (W : ∀ {e : Expr} {n : Int}, word e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < 4294967296) :
    Right defs E olds env (unfolded defs word same) := by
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

/-- **Where `number` says yes, the two are one number.** -/
theorem number_right (R : Related K defs E env) (fuel : Nat) : Right defs E olds env (number defs K fuel) := by
  induction fuel with
  | zero => intro e s v h; simp [number] at h
  | succ fuel S =>
    intro e s v h i
    have W : ∀ {e : Expr} {n : Int}, word defs K fuel e = true → Has defs E e (.int n) → 0 ≤ n ∧ n < 4294967296 := fun h x => word_right R rfl rfl rfl h x
    unfold number at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact constant_right h i
    · exact named_right R h i
    · exact narrow_right R h i
    · exact lastOne_right R h i
    · exact operation_right S h i
    · exact turned_right S W h i
    · exact place_right R S h i
    · exact unfolded_right S W h i


/-! ## Conditions -/

/-- A test of the restated contract is true: as an assertion, or as the condition of an `if`. -/
def Holds (olds : List Def) (env : List (String × Ode.Val)) (s : SExpr) : Prop := Ode.Asserts olds env s ∨ Is olds env s (.bool true)

/-- A comparison that is true compares two numbers, which the other side has too. -/
theorem Holds.two {same : Expr → SExpr → Bool} (S : Right defs E olds env same) {o : String} {a b : SExpr} (h1 : o ≠ "&&") (h2 : o ≠ "||")
    (h : Holds olds env (.bin o a b)) {x y : Expr} (hx : same x a = true) (hy : same y b = true) :
    ∃ n m : Int, Has defs E x (.int n) ∧ Has defs E y (.int m) ∧ Ode.binop o (.int n) (.int m) = some (.bool true) := by
  rcases h with h | h
  · unfold Ode.Asserts at h
    simp only [beq_iff_eq, h1, h2, ite_false] at h
    split at h
    · rename_i eq; subst eq
      obtain ⟨v, ha, hb⟩ := h
      obtain ⟨n, rfl, hn⟩ := S hx ha
      obtain ⟨m, e, hm⟩ := S hy hb
      cases e
      exact ⟨n, n, hn, hm, by simp [Ode.binop]⟩
    · obtain ⟨n, m, ha, hb, e⟩ := h
      obtain ⟨_, e1, hn⟩ := S hx ha; obtain ⟨_, e2, hm⟩ := S hy hb
      cases e1; cases e2
      exact ⟨n, m, hn, hm, e⟩
  · obtain ⟨u, v, ha, hb, e⟩ := h.bin
    obtain ⟨n, rfl, hn⟩ := S hx ha; obtain ⟨m, rfl, hm⟩ := S hy hb
    exact ⟨n, m, hn, hm, e⟩

theorem condition_right (R : Related K defs E env) {fuel : Nat} {yes : Bool} {e : Expr} {s : SExpr} (h : condition defs K fuel yes e s = true) (i : Holds olds env s) :
    Has defs E e (.bool yes) := by
  have S : Right defs E olds env (number defs K fuel) := @number_right _ _ _ _ _ R fuel
  unfold condition at h
  split at h <;> first | (cases h; done) | skip
  all_goals
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hy, h1⟩, h2⟩ := h
    first | subst hy | skip
    first
      | (obtain ⟨n, m, hn, hm, e⟩ := i.two S (by decide) (by decide) h1 h2
         simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Ode.Val.bool.injEq, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at e
         exact hn.op hm (by simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Val.int.injEq, ne_eq]; omega))
      | (obtain ⟨n, m, hn, hm, e⟩ := i.two S (by decide) (by decide) h2 h1
         simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Ode.Val.bool.injEq, decide_eq_true_eq] at e
         exact hm.op hn (by simp only [Op.apply, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq, decide_eq_false_iff_not]; omega))

/-! ## `every` -/

theorem Is.ifx {c a b : SExpr} {v : Ode.Val} (h : Is olds env (.ifx c a b) v) : (Is olds env c (.bool true) ∧ Is olds env a v) ∨ (Is olds env c (.bool false) ∧ Is olds env b v) := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf
  · rename_i hc; exact .inl ⟨⟨f, hc⟩, ⟨f, hf⟩⟩
  · rename_i hc; exact .inr ⟨⟨f, hc⟩, ⟨f, hf⟩⟩
  · cases hf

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
    simp only [hvs, own.1, own.2, hd, Bool.false_eq_true, if_false] at hg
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


theorem Has.old_inv {k : Nat} {v : Val} (h : Has defs E (.old k) v) : E.old[k]? = some v := by
  obtain ⟨n, hn⟩ := h
  cases n with | zero => simp [eval] at hn | succ n => simpa only [eval] using hn

theorem lookup_zip_none {α : Type} {p : String} : ∀ {ps : List String} {vs : List α}, ps.contains p = false → (ps.zip vs).lookup p = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | q :: ps, v :: vs, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    simp only [List.zip_cons_cons, List.lookup_cons, h.1]
    exact lookup_zip_none h.2

theorem binding_inv {fuel : Nat} {s : SExpr} {k : Nat} {array : Bool} (h : binding defs K fuel s = some (k, array)) :
    (array = true ∧ ∃ x, s = .name x ∧ (K.array (.old k) x).isSome = true) ∨ (array = false ∧ number defs K fuel (.old k) s = true) := by
  unfold binding at h
  split at h
  · rename_i j hf
    cases h
    refine .inl ⟨rfl, ?_⟩
    unfold arrayNamed at hf
    split at hf
    · rename_i x; exact ⟨x, rfl, by simpa using List.find?_some hf⟩
    · cases hf
  · obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact .inr ⟨rfl, by simpa using List.find?_some hj⟩

/-- What `bindings` gives: each name stands for what its argument was. -/
theorem bindings_right (R : Related K defs E env) {fuel : Nat} : ∀ {ps : List String} {ss : List SExpr} {ws : List Ode.Val} {arrays : List (String × Nat)} {numbers : List (String × Expr)},
    bindings defs K fuel ps ss = some (arrays, numbers) → Each (fun s v => Is olds env s v) ss ws →
    ps.length = ws.length ∧
    (∀ {p k}, arrays.lookup p = some k → numbers.lookup p = none ∧ ps.contains p = true ∧ ∃ x bs, (K.array (.old k) x).isSome = true ∧ env.lookup x = some (.list bs) ∧ (ps.zip ws).lookup p = some (.list bs)) ∧
    (∀ {p d}, numbers.lookup p = some d → ps.contains p = true ∧ ∃ (k : Nat) (n : Int), d = .old k ∧ E.old[k]? = some (.int n) ∧ (ps.zip ws).lookup p = some (.int n)) := by
  intro ps
  induction ps with
  | nil =>
    intro ss ws arrays numbers h f
    cases ss with
    | nil => cases h; cases f; exact ⟨rfl, by simp, by simp⟩
    | cons _ _ => simp [bindings] at h
  | cons p ps ih =>
    intro ss ws arrays numbers h f
    cases f with
    | nil => simp [bindings] at h
    | @cons s w ss ws hs f =>
      simp only [bindings] at h
      split at h
      · rename_i arr num k array hb hk
        obtain ⟨len, A, B⟩ := ih hb f
        split at h
        · cases h
        · rename_i new
          have new : ps.contains p = false := by simpa using new
          -- the names behind `p` mean what they meant
          have behind {q : String} (h : ps.contains q = true) : (q == p) = false := by
            cases e : q == p with
            | false => rfl
            | true => rw [eq_of_beq e, new] at h; cases h
          have fresh : arr.lookup p = none ∧ num.lookup p = none := by
            constructor
            · cases e : arr.lookup p with | none => rfl | some _ => have := (A e).2.1; rw [new] at this; cases this
            · cases e : num.lookup p with | none => rfl | some _ => have := (B e).1; rw [new] at this; cases this
          have A' {q k} (h : arr.lookup q = some k) : num.lookup q = none ∧ (p :: ps).contains q = true ∧ ∃ x bs, (K.array (.old k) x).isSome = true ∧ env.lookup x = some (.list bs) ∧
              ((p :: ps).zip (w :: ws)).lookup q = some (.list bs) := by
            obtain ⟨a, b, x, bs, c, d, e⟩ := A h
            exact ⟨a, by rw [List.contains_cons, b, Bool.or_true], x, bs, c, d, by simp only [List.zip_cons_cons, List.lookup_cons, behind b]; exact e⟩
          have B' {q d} (h : num.lookup q = some d) : (p :: ps).contains q = true ∧ ∃ (k : Nat) (n : Int), d = .old k ∧ E.old[k]? = some (.int n) ∧ ((p :: ps).zip (w :: ws)).lookup q = some (.int n) := by
            obtain ⟨a, k, n, b, c, e⟩ := B h
            exact ⟨by rw [List.contains_cons, a, Bool.or_true], k, n, b, c, by simp only [List.zip_cons_cons, List.lookup_cons, behind a]; exact e⟩
          have hk := binding_inv hk
          cases array with
          | true =>
            cases h
            refine ⟨by simp [len], fun {q k'} h => ?_, B'⟩
            simp only [List.lookup_cons] at h
            split at h
            · rename_i e; cases eq_of_beq e; cases h
              refine ⟨fresh.2, by simp, ?_⟩
              rcases hk with ⟨_, x, rfl, is⟩ | ⟨e, _⟩
              · obtain ⟨wd, hwd⟩ := Option.isSome_iff_exists.mp is
                obtain ⟨bs, _, there, _⟩ := R.array hwd
                refine ⟨x, bs, is, there, ?_⟩
                simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true]
                rw [← there, hs.name]
              · cases e
            · exact A' h
          | false =>
            cases h
            refine ⟨by simp [len], fun h => ⟨by simp only [List.lookup_cons, behind (A h).2.1]; exact (A' h).1, (A' h).2⟩, fun {q d} h => ?_⟩
            simp only [List.lookup_cons] at h
            split at h
            · rename_i e; cases eq_of_beq e; cases h
              refine ⟨by simp, ?_⟩
              rcases hk with ⟨e, _⟩ | ⟨_, hf⟩
              · cases e
              · obtain ⟨n, rfl, hn⟩ := number_right R fuel hf hs
                exact ⟨k, n, rfl, hn.old_inv, by simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true]⟩
            · exact B' h
      · cases h


theorem _root_.Accord.Same.Known.array_iff {e : Expr} {x : String} {w : Nat} : K.array e x = some w ↔
    ∃ k l, (e = .param k ∧ K.old = false ∨ e = .old k ∧ K.old = true) ∧ K.names.lookup x = some k ∧ K.vars.lookup x = none ∧ K.lets.lookup x = none ∧
      K.takes[k]? = some (Kind.list l (.unsigned w)) ∧ w ≠ 0 := by
  constructor
  · intro h
    unfold Known.array at h
    split at h
    · rename_i k hk
      split at h
      · rename_i c
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at c
        have e : e = .param k ∧ K.old = false ∨ e = .old k ∧ K.old = true := by
          cases e <;> simp only [Known.named?, reduceCtorEq] at hk <;> split at hk <;> cases hk <;> simp_all
        unfold elementBytes at h
        split at h
        · rename_i l w' ht
          split at h <;> cases h
          exact ⟨k, l, e, c.1.1, c.1.2, c.2, ht, by assumption⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨k, l, c, hx, hv, hd, ht, w0⟩
    have hk : K.named? e = some k := by rcases c with ⟨rfl, o⟩ | ⟨rfl, o⟩ <;> simp [Known.named?, o]
    simp [Known.array, hk, hx, hv, hd, ht, elementBytes, w0]

/-- The names inside the definition that stands for an `every`, where the number of elements that are left is `m`. -/
theorem inside_related (R : Related K defs E env) (names : E.names = []) {fuel : Nat} {ps : List String} {ss : List SExpr} {ws : List Ode.Val} {arrays : List (String × Nat)}
    {numbers : List (String × Expr)} (hb : bindings defs K fuel ps ss = some (arrays, numbers)) (f : Each (fun s v => Is olds env s v) ss ws) (old : K.old = true)
    {n : String} (hn : ps.contains n = false) {m : Int} {E' : Env} (hp : E'.params = E.params) (ho : E'.old = E.old) (hnames : E'.names = E.names)
    {last : Option (String × Nat)} (hl : last = none ∨ last = some (n, 0) ∧ E'.vars = [.int (m - 1)]) :
    Related { takes := K.takes, names := arrays, old := true, lets := numbers, last := last } defs E' ((ps ++ [n]).zip (ws ++ [.int m])) := by
  obtain ⟨len, A, B⟩ := bindings_right R hb f
  have zip : (ps ++ [n]).zip (ws ++ [.int m]) = ps.zip ws ++ [(n, .int m)] := by rw [List.zip_append len]; rfl
  have look {p : String} {v : Ode.Val} (h : (ps.zip ws).lookup p = some v) : ((ps ++ [n]).zip (ws ++ [.int m])).lookup p = some v := by
    rw [zip, List.lookup_append, h]; rfl
  have array_inv {e : Expr} {x : String} {w : Nat} {K : Known} (old : K.old = true) (h : K.array e x = some w) :
      ∃ k l, e = .old k ∧ K.names.lookup x = some k ∧ K.takes[k]? = some (Kind.list l (.unsigned w)) := by
    obtain ⟨k, l, ⟨_, o⟩ | ⟨e, _⟩, hx, _, _, ht, _⟩ := Known.array_iff.mp h
    · rw [old] at o; cases o
    · exact ⟨k, l, e, hx, ht⟩
  refine { array := ?_, var := ?_, lets := ?_, result := ?_, len := ?_, register := ?_, flag := ?_, last := ?_, here := ?_, small := ?_ }
  · intro e x w h
    obtain ⟨k, l, rfl, hx, ht⟩ := array_inv rfl h
    obtain ⟨_, _, y, bs, is, there, here⟩ := A hx
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨k', l', e, _, ht'⟩ := array_inv old hw'
    cases e
    cases ht.symm.trans ht'
    obtain ⟨bs', vs, there', has, rest⟩ := R.array hw'
    cases there.symm.trans there'
    exact ⟨bs, vs, look here, Has.old (by rw [ho]; exact has.old_inv), rest⟩
  · intro x v h; simp at h
  · intro x d _ h
    obtain ⟨_, k, i, rfl, hk, here⟩ := B h
    exact ⟨i, look here, fun _ => Has.old (by rw [show ({ E' with vars := _ } : Env).old = E'.old from rfl, ho]; exact hk)⟩
  · intro x _ _ h; cases h
  · intro x k _ _ _ h; simp at h
  · intro x k w h ht
    simp only [Known.register, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨_, _, y, bs, is, _, _⟩ := A h.1.1.1
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨k', l', e, _, ht'⟩ := array_inv old hw'
    cases e
    cases ht.symm.trans ht'
  · intro x k h ht
    simp only [Known.register, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨_, _, y, bs, is, _, _⟩ := A h.1.1.1
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨k', l', e, _, ht'⟩ := array_inv old hw'
    cases e
    cases ht.symm.trans ht'
  · intro x v h
    rcases hl with e | ⟨e, hv⟩
    · rw [e] at h; cases h
    · rw [e] at h; cases h
      refine ⟨m, ?_, fun _ => by rw [hv]; rfl⟩
      rw [zip, List.lookup_append, lookup_zip_none hn]; simp
  · rw [hnames, names]
  · intro k l w ht v h
    rw [hp, ho] at h
    exact R.small ht v h


theorem Each.append_inv {α β : Type} {R : α → β → Prop} {a : α} : ∀ {as : List α} {vs : List β}, Each R (as ++ [a]) vs → ∃ ws w, vs = ws ++ [w] ∧ Each R as ws ∧ R a w
  | [], _, h => by cases h with | cons h t => cases t; exact ⟨[], _, rfl, .nil, h⟩
  | _ :: as, _, h => by
    cases h with | cons h t =>
    obtain ⟨ws, w, rfl, f, r⟩ := Each.append_inv t
    exact ⟨_ :: ws, w, rfl, .cons h f, r⟩

theorem Each.length {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {vs : List β}, Each R as vs → as.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [t.length]

theorem args_applied : ∀ l : List SExpr, args (everyLast.applied l) = some l
  | [] => rfl
  | a :: l => by simp [everyLast.applied, args, args_applied l]

theorem bindings_nodup {fuel : Nat} : ∀ {ps : List String} {ss : List SExpr} {r : List (String × Nat) × List (String × Expr)}, bindings defs K fuel ps ss = some r → ps.Nodup
  | [], _, _, _ => List.nodup_nil
  | p :: ps, [], _, h => by simp [bindings] at h
  | p :: ps, s :: ss, _, h => by
    simp only [bindings] at h
    split at h
    · rename_i hb _
      split at h
      · cases h
      · rename_i c
        exact List.nodup_cons.mpr ⟨by simpa using c, bindings_nodup hb⟩
    · cases h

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

theorem steps_right {inside : Known} {E' : Env} {env' : List (String × Ode.Val)} (R : Related inside defs E' env') {fuel : Nat} {again : SExpr} {body : Expr} :
    ∀ {k : Nat} {rest : SExpr}, steps defs fuel inside again body k rest = true → Is olds env' rest (.int 1) → Has defs E' body (.bool true) ∧ Is olds env' again (.int 1)
  | 0, _, h, _ => by simp [steps] at h
  | k + 1, rest, h, i => by
    unfold steps at h
    split at h
    · cases h
    · rename_i t a b eq
      cases eq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, h⟩ | ⟨⟨rfl, rfl⟩, h⟩
      · rcases i.ifx with ⟨_, i⟩ | ⟨_, i⟩
        · cases i.num.1
        · exact steps_right R h i
      · rcases i.ifx with ⟨c, i⟩ | ⟨_, i⟩
        · exact ⟨condition_right R h (.inr c), i⟩
        · cases i.num.1
    · cases h

/-- **Where the definition that stands for an `every` gives 1, the `every` is true.** -/
theorem everyLast_right (R : Related K defs E env) (names : E.names = []) (vars : E.vars = []) {fuel : Nat} {lo hi body : Expr} {f : Def} {ss : List SExpr} {vs : List Ode.Val}
    (h : everyLast defs K fuel lo hi body f ss = true) (native : Ode.native f.name = false) (hd : Ode.findDef olds f.name = some f)
    (hs : Each (fun s v => Is olds env s v) ss vs) (i : Is olds (f.params.zip vs) f.body (.int 1)) : Has defs E (.through .all (.op .range lo hi) body) (.bool true) := by
  unfold everyLast at h
  split at h
  · rename_i n ps top rs hparams hargs
    have hparams : f.params = ps.reverse ++ [n] := by rw [← List.reverse_reverse f.params, hparams]; simp
    have hargs : ss = rs.reverse ++ [top] := by rw [← List.reverse_reverse ss, hargs]; simp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨htop, hn⟩, _⟩, hold⟩, _⟩, h⟩ := h
    split at h
    · rename_i arrays numbers o m low rest hb hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hlow⟩, hsteps⟩ := h
      have hn : ps.reverse.contains m = false := by simpa using hn
      rw [hargs] at hs
      obtain ⟨ws, wt, rfl, hws, hwt⟩ := hs.append_inv
      obtain ⟨b, rfl, hhi⟩ := number_right R fuel htop hwt
      have len := (bindings_right R hb hws).1
      have nd := bindings_nodup hb
      have zip (x : Ode.Val) : (ps.reverse ++ [m]).zip (ws ++ [x]) = ps.reverse.zip ws ++ [(m, x)] := by rw [List.zip_append len]; rfl
      -- what the definition says where `b` numbers are left
      have key : ∀ (N : Nat) (b : Int), Is olds ((ps.reverse ++ [m]).zip (ws ++ [.int b])) f.body (.int 1) →
          ∃ a : Int, Has defs E lo (.int a) ∧ ((b - a).toNat = N → ∀ i, a ≤ i → i < b → Has defs { E with vars := [.int i] } body (.bool true)) := by
        intro N
        induction N with
        | zero =>
          intro b i
          rw [hbody] at i
          have low : ∃ a : Int, Has defs E lo (.int a) := by
            have inside := inside_related R names hb hws hold hn (m := b) (E' := E) rfl rfl rfl (.inl rfl)
            have : ∃ t, Is olds ((ps.reverse ++ [m]).zip (ws ++ [.int b])) (.bin "<=" (.name m) low) t := by
              rcases i.ifx with ⟨c, _⟩ | ⟨c, _⟩ <;> exact ⟨_, c⟩
            obtain ⟨_, c⟩ := this
            obtain ⟨_, y, _, hy, _⟩ := c.bin
            obtain ⟨a, _, ha⟩ := number_right inside fuel hlow hy
            exact ⟨a, ha⟩
          obtain ⟨a, ha⟩ := low
          exact ⟨a, ha, fun e i h1 h2 => by omega⟩
        | succ N ih =>
          intro b i
          rw [hbody] at i
          have inside := inside_related R names hb hws hold hn (m := b) (E' := E) rfl rfl rfl (.inl rfl)
          have top : Is olds ((ps.reverse ++ [m]).zip (ws ++ [.int b])) (.name m) (.int b) :=
            .of_name (by rw [zip, List.lookup_append, lookup_zip_none hn]; simp)
          rcases i.ifx with ⟨c, _⟩ | ⟨c, i⟩
          · obtain ⟨x, y, hx, hy, e⟩ := c.bin
            obtain ⟨a, rfl, ha⟩ := number_right inside fuel hlow hy
            cases hx.unique top
            have le : b ≤ a := by simpa [Ode.binop] using e
            exact ⟨a, ha, fun e i h1 h2 => by omega⟩
          · obtain ⟨x, y, hx, hy, e⟩ := c.bin
            obtain ⟨a, rfl, ha⟩ := number_right inside fuel hlow hy
            cases hx.unique top
            have gt : a < b := by simpa [Ode.binop] using e
            -- the last one, and those before it
            obtain ⟨last, again⟩ := steps_right (inside_related R names hb hws hold hn (m := b) (E' := { E with vars := [.int (b - 1)] }) rfl rfl rfl (.inr ⟨rfl, rfl⟩)) hsteps i
            obtain ⟨us, hus, _, before⟩ := again.call native hd (args_applied _)
            obtain ⟨us, u, rfl, hus, hu⟩ := hus.append_inv
            rw [zip] at hus
            cases own_names (front := []) nd (by simp) len hus
            obtain ⟨x, y, hx, hy, e⟩ := hu.bin
            cases hx.unique top; cases hy.num.1
            have less : u = .int (b - 1) := by
              simp only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true] at e
              split at e <;> cases e
              rfl
            subst less
            rw [hparams] at before
            obtain ⟨a', ha', rest⟩ := ih (b - 1) before
            cases ha.unique ha'
            refine ⟨a, ha, fun e i h1 h2 => ?_⟩
            rcases Int.lt_or_le i (b - 1) with lt | ge
            · exact rest (by omega) i h1 lt
            · rw [show i = b - 1 by omega]; exact last
      rw [hparams] at i
      obtain ⟨a, ha, _⟩ := key 0 b i
      obtain ⟨a', ha', all⟩ := key (b - a).toNat b i
      cases ha.unique ha'
      refine Has.all (ha.op hhi rfl) fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [vars]
      exact all rfl _ (by omega) (by have := List.mem_range.mp hj; omega)
    · cases h
  · cases h


/-! ## Promises -/

/-- The numbers that `Expr.always` speaks of are there. -/
structure There (takes : List Kind) (returned : Bool) (E : Env) : Prop where
  number : ∀ {k w : Nat}, takes[k]? = some (Kind.unsigned w) → (∃ n : Int, E.params[k]? = some (Val.int n)) ∧ ∃ n : Int, E.old[k]? = some (Val.int n)
  list : ∀ {k : Nat} {l : Option Nat} {e : Kind}, takes[k]? = some (Kind.list l e) → (∃ v, E.params[k]? = some (Val.list v)) ∧ ∃ v, E.old[k]? = some (Val.list v)
  result : returned = true → ∃ n : Int, E.result = some (Val.int n)

theorem always_right {takes : List Kind} {returned : Bool} (T : There takes returned E) {e : Expr} (h : e.always takes returned = true) : ∃ n : Int, Has defs E e (.int n) := by
  unfold Expr.always at h
  split at h
  · exact ⟨_, Has.num _⟩
  · split at h
    · obtain ⟨⟨n, hn⟩, _⟩ := T.number (by assumption); exact ⟨n, Has.param hn⟩
    · cases h
  · split at h
    · obtain ⟨_, ⟨n, hn⟩⟩ := T.number (by assumption); exact ⟨n, Has.old hn⟩
    · cases h
  · obtain ⟨n, hn⟩ := T.result h; exact ⟨n, Has.result hn⟩
  · split at h
    · obtain ⟨⟨v, hv⟩, _⟩ := T.list (by assumption); exact ⟨_, (Has.param hv).len⟩
    · cases h
  · split at h
    · obtain ⟨_, ⟨v, hv⟩⟩ := T.list (by assumption); exact ⟨_, (Has.old hv).len⟩
    · cases h
  · cases h

theorem findDef_name {f : String} {d : Def} (h : Ode.findDef olds f = some d) : d.name = f := by
  simpa using List.find?_some h

/-- **Where `promise` says yes, the clause of Accord 1 is true wherever the assertion holds.** -/
theorem promise_right (R : Related K defs E env) (names : E.names = []) (vars : E.vars = []) {returned : Bool} (T : There K.takes returned E) {fuel : Nat} :
    ∀ {depth : Nat} {e : Expr} {s : SExpr}, promise defs olds K returned fuel depth e s = true → Ode.Asserts olds env s → True' defs E e
  | 0, _, _, h, _ => by simp [promise] at h
  | depth + 1, e, s, h, i => by
    unfold promise at h
    replace h := Bool.or_eq_true_iff.mp h
    rcases h with h | h
    · exact condition_right R h (.inl i)
    · split at h
      · rename_i a b c x
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hc, hf⟩, hx⟩ := h
        split at hc
        · rename_i o l r
          simp only [Bool.and_eq_true] at hc
          have i : Ode.Asserts olds env a ∨ Ode.Asserts olds env b := by simpa [Ode.Asserts] using i
          rcases i with i | i
          · exact (condition_right R hf (.inl i)).ite (by simpa using Has.truth true)
          · obtain ⟨n, hn⟩ := always_right (defs := defs) T hc.1
            obtain ⟨m, hm⟩ := always_right (defs := defs) T hc.2
            have : ∃ t, Has defs E (.op o l r) (.bool t) := by
              unfold condition at hf
              split at hf <;> first | (cases hf; done) | skip
              all_goals rename_i e; cases e
              all_goals exact ⟨_, hn.op hm rfl⟩
            obtain ⟨t, ht⟩ := this
            refine ht.ite ?_
            cases t
            · simpa using Has.truth true
            · have : Has defs E x (.bool true) := promise_right R names vars T hx i
              simpa using this
        · cases hc
      · rename_i a b x y
        simp only [Bool.and_eq_true] at h
        have i : Ode.Asserts olds env a ∨ Ode.Asserts olds env b := by simpa [Ode.Asserts] using i
        rcases i with i | i
        · obtain ⟨n, hn⟩ := promise_right R names vars T h.1 i; exact ⟨n + 1, by simp only [eval, hn, either]⟩
        · obtain ⟨n, hn⟩ := promise_right R names vars T h.2 i; exact ⟨n + 1, by simp only [eval, hn]; unfold either; split <;> simp_all⟩
      · rename_i a b x y
        simp only [Bool.and_eq_true] at h
        have i : Ode.Asserts olds env a ∧ Ode.Asserts olds env b := by simpa [Ode.Asserts] using i
        obtain ⟨n, h1, h2⟩ := Has.together (promise_right R names vars T h.1 i.1) (promise_right R names vars T h.2 i.2)
        exact ⟨n + 1, by simp only [eval, h1, h2, both]⟩
      · rename_i f as lo hi body
        split at h
        · rename_i d as' hd has
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          have i : ∃ v, Is olds env (.call f as) v ∧ Is olds env (.num 1) v := by simpa [Ode.Asserts] using i
          obtain ⟨v, hc, h1⟩ := i
          cases h1.num.1
          cases findDef_name hd
          obtain ⟨vs, hs, _, i⟩ := hc.call h.1 hd has
          exact everyLast_right R names vars h.2 h.1 hd hs i
        · cases h
      · cases h

/-! ## Arrays -/

theorem flag_right (R : Related K defs E env) {e : Expr} {s : SExpr} (h : flag K e s = true) :
    ∃ b, (∀ vs, Has defs { E with vars := vs } e (.bool b)) ∧ ∀ v, Is olds env s v → v = .bool b := by
  have main {o o' x : String} {m n : Int} {k : Nat} (h : (o == "==" && o' == "%" && m == 256 && n == 1 && K.register x k && isKind K.takes[k]? .bool) = true) :
      ∃ b, E.params[k]? = some (.bool b) ∧ E.old[k]? = some (.bool b) ∧ ∀ v, Is olds env (.bin o (.bin o' (.name x) (.num m)) (.num n)) v → v = .bool b := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hr⟩, hk⟩ := h
    obtain ⟨n, look, hp, ho⟩ := R.flag hr (isKind_eq hk)
    refine ⟨_, hp, ho, fun v i => ?_⟩
    obtain ⟨y, z, hy, hz, e⟩ := i.bin
    cases hz.num.1
    obtain ⟨y1, y2, h1, h2, e1⟩ := hy.bin
    cases h1.name.symm.trans look
    cases h2.num.1
    obtain ⟨_, rfl⟩ := binop_mod e1
    have : ((n : Int) % 256 == 1) = decide (n % 256 = 1) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; omega
    simpa only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, this, Option.some.injEq, eq_comm] using e
  unfold flag at h
  split at h
  · obtain ⟨b, hp, _, all⟩ := main h; exact ⟨b, fun _ => Has.param hp, all⟩
  · obtain ⟨b, _, ho, all⟩ := main h; exact ⟨b, fun _ => Has.old ho, all⟩
  · cases h

end
end Accord
