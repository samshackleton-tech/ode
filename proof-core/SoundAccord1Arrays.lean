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

/-- Numbers that are written out. -/
theorem listed_right (R : Related K defs E env) {fuel : Nat} : ∀ {e : Expr} {s : SExpr} {vs : List Ode.Val}, listed defs olds fuel K e s = true → Ode.Values olds env s vs →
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

theorem ints_inj : ∀ {ds : List Int} {ns : List Nat}, ds.map Ode.Val.int = ns.map (fun (n : Nat) => Ode.Val.int n) → ds.map Val.int = ns.map fun (n : Nat) => Val.int n
  | [], [], _ => rfl
  | d :: ds, n :: ns, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    cases h1
    rw [List.map_cons, List.map_cons, ints_inj h2]

end

theorem digits_of_get {bs : List Ode.Val} : ∀ (w o x : Nat),
    (∀ b < w, bs[o + b]? = some (.int ((x / 256 ^ b) % 256 : Nat))) →
    Ode.digits bs w o = some ((x % 256 ^ w : Nat) : Int)
  | 0, _, _, _ => by simp [Ode.digits]
  | w + 1, o, x, h => by
    have h0 := h 0 (Nat.zero_lt_succ w)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    have ih := digits_of_get w (o + 1) (x / 256) fun b hb => by
      have hb' := h (b + 1) (Nat.succ_lt_succ hb)
      rw [show o + (b + 1) = (o + 1) + b by omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hb'
      exact hb'
    simp only [Ode.digits, h0, ih, Option.some.injEq]
    have hmod : x % 256 + 256 * ((x / 256) % 256 ^ w) = x % 256 ^ (w + 1) := by
      rw [Nat.pow_succ']
      have h1 : x % (256 * 256 ^ w) / 256 = x / 256 % 256 ^ w := Nat.mod_mul_right_div_self x 256 (256 ^ w)
      have h2 : x % (256 * 256 ^ w) % 256 = x % 256 := Nat.mod_mul_right_mod x 256 (256 ^ w)
      have h3 := Nat.div_add_mod (x % (256 * 256 ^ w)) 256
      omega
    have h256 : (256 : Int) = ((256 : Nat) : Int) := rfl
    rw [h256, ← Int.natCast_mul, ← Int.natCast_add, hmod]

theorem ofIntsLE_digits {w : Nat} {xs bs : List Ode.Val} (h : Ode.ofIntsLE w xs = some bs) :
    ∃ ds : List Nat, xs = ds.map (fun (n : Nat) => .int n) ∧ (∀ d ∈ ds, d < 256 ^ w) ∧ bs.length = w * ds.length ∧
      ∀ i (hi : i < ds.length), Ode.digits bs w (w * i) = some (ds[i] : Int) := by
  obtain ⟨ns, rfl, small, len, get⟩ := Ode.ofIntsLE_spec w h
  refine ⟨ns, rfl, small, by simpa [Nat.mul_comm] using len, fun i hi => ?_⟩
  have hd := digits_of_get w (w * i) ns[i] fun b hb => by rw [Nat.mul_comm w i]; exact get i hi b hb
  rwa [Nat.mod_eq_of_lt (small _ (List.getElem_mem hi))] at hd

theorem list_elem_has {defs : List Definition} {E : Env} : ∀ {elts : Expr} {es : List Expr} {ds : List Int},
    elts.toList = some es → Has defs E elts (.list (ds.map .int)) →
    ∀ j (hj : j < ds.length), ∃ ej, es[j]? = some ej ∧ Has defs E ej (.int ds[j]) := by
  intro elts
  induction elts with
  | nil =>
    intro es ds hto hhas j hj
    cases hto
    obtain ⟨n, hn⟩ := hhas
    cases n with | zero => simp [Accord.eval] at hn | succ n =>
    simp only [Accord.eval, Option.some.injEq, Val.list.injEq] at hn
    cases ds with | nil => simp at hj | cons => simp at hn
  | cons a r _ ih =>
    intro es ds hto hhas j hj
    simp only [Expr.toList] at hto
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp hto
    obtain ⟨n, hn⟩ := hhas
    cases n with | zero => simp [Accord.eval] at hn | succ n =>
    simp only [Accord.eval] at hn
    cases ha : Accord.eval defs n E a with
    | none => simp [ha] at hn
    | some va =>
      cases hr : Accord.eval defs n E r with
      | none => simp [ha, hr] at hn
      | some vr =>
        cases vr with
        | list vrs =>
          simp only [ha, hr, Option.some.injEq, Val.list.injEq] at hn
          cases ds with
          | nil => simp at hn
          | cons d ds' =>
            simp only [List.map_cons, List.cons.injEq] at hn
            obtain ⟨rfl, rfl⟩ := hn
            cases j with
            | zero => exact ⟨a, rfl, ⟨n, ha⟩⟩
            | succ j' => exact ih hrs ⟨n, hr⟩ j' (by simpa using hj)
        | _ => simp [ha, hr] at hn
  | _ => intro es ds hto; simp [Expr.toList] at hto

theorem list_fits_nats {defs : List Definition} {K : Known} {E : Env} {env : List (String × Ode.Val)} {fuel u : Nat}
    (R : Related K defs E env) {elts : Expr} {es : List Expr} {ds : List Int}
    (hto : elts.toList = some es) (hhas : Has defs E (.list elts) (.list (ds.map .int)))
    (hfit : es.all (fits defs u fuel K) = true) :
    ∃ ns : List Nat, ds = ns.map (fun (d : Nat) => (d : Int)) ∧ ∀ d ∈ ns, d < 256 ^ u := by
  have hhas' : Has defs E elts (.list (ds.map .int)) := by
    obtain ⟨n, hn⟩ := hhas
    cases n with | zero => simp [Accord.eval] at hn | succ n => exact ⟨n, by simpa [Accord.eval] using hn⟩
  have hall : ∀ j (hj : j < ds.length), 0 ≤ ds[j] ∧ ds[j] < ((256 ^ u : Nat) : Int) := by
    intro j hj
    obtain ⟨ej, hej, heval⟩ := list_elem_has hto hhas' j hj
    exact fits_right R (List.all_eq_true.mp hfit ej (List.mem_of_getElem? hej)) heval
  refine ⟨ds.map Int.toNat, ?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map]
    exact (Int.toNat_of_nonneg (hall j h1).1).symm
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have h := hall j hj
    omega

theorem mapM_id_get {α : Type} : ∀ {os : List (Option α)} {ys : List α},
    os.mapM id = some ys → os.length = ys.length ∧ ∀ j (hj : j < ys.length), os[j]? = some (some ys[j])
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _ :: _, h => by simp [List.mapM, List.mapM.loop] at h
  | o :: os, ys, h => by
    simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, rfl, rest, hrest, rfl⟩ := h
    obtain ⟨hlen, hget⟩ := mapM_id_get hrest
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j' => exact hget j' (by simpa using hj)

theorem each_fits_nats {defs : List Definition} {K : Known} {E : Env} {env : List (String × Ode.Val)} {fuel u m : Nat}
    (R : Related K.closed defs { E with vars := [] } env) {hi body : Expr} {ds : List Int}
    (hhi : hi.const = some m)
    (hhas : Has defs { E with vars := [] } (.through .list (.op .range (.num 0) hi) body) (.list (ds.map .int)))
    (hfit : fits defs u fuel { K.closed with vars := 1 } body = true) :
    ∃ ns : List Nat, ds = ns.map (fun (d : Nat) => (d : Int)) ∧ ∀ d ∈ ns, d < 256 ^ u := by
  have hrange : Has defs { E with vars := [] } (.op .range (.num 0) hi) (.list ((List.range m).map fun (k : Nat) => .int k)) :=
    (Has.num 0).op (Expr.const_has hhi) (by simp [Op.apply])
  have hall : ∀ j (hj : j < ds.length), 0 ≤ ds[j] ∧ ds[j] < ((256 ^ u : Nat) : Int) := by
    intro j hj
    obtain ⟨n, hn⟩ := hhas
    cases n with | zero => simp [Accord.eval] at hn | succ n =>
    simp only [Accord.eval] at hn
    cases hl : Accord.eval defs n { E with vars := [] } (.op .range (.num 0) hi) with
    | none => simp [hl] at hn
    | some vl =>
      cases hrange.unique ⟨n, hl⟩
      simp only [hl, Through.apply, Option.map_eq_some_iff, Val.list.injEq] at hn
      obtain ⟨ys, hys, heys⟩ := hn
      obtain ⟨hlen, hget⟩ := mapM_id_get hys
      have hmlen : m = ds.length := by
        have h1 : ys.length = ds.length := by simpa using congrArg List.length heys
        simp at hlen; omega
      have hgetj := hget j (by have := congrArg List.length heys; simp at this; omega)
      simp only [List.getElem?_map, List.getElem?_range (show j < m by omega), Option.map_some, List.nil_append, Option.some.injEq] at hgetj
      have hyj : ys[j]'(by have := congrArg List.length heys; simp at this; omega) = Val.int ds[j] := by
        have := congrArg (·[j]?) heys
        simp only [List.getElem?_eq_getElem (show j < ys.length by have := congrArg List.length heys; simp at this; omega),
          List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
        exact this
      rw [hyj] at hgetj
      have R1 : Related { K.closed with vars := 1 } defs { E with vars := [.int j] } env := by
        have := R.var (.int j) (ns := K.closed.names) (env' := env) fun {y m'} hl => by
          obtain ⟨v, hv, st⟩ := R.names hl
          have hfx : m'.fixed 0 = true := by
            have h' : (K.names.map fun (x, m) => (x, if m.fixed 0 then m else .other)).lookup y = some m' := hl
            rw [lookup_map (f := fun m : Means => if m.fixed 0 then m else .other)] at h'
            obtain ⟨m0, _, rfl⟩ := Option.map_eq_some_iff.mp h'
            split <;> simp_all [Means.fixed]
          exact ⟨v, hv, (Alike.none { E with vars := [] } [.int j]).stands hfx st⟩
        have hv0 : K.closed.vars = 0 := rfl
        rw [hv0] at this
        simpa using this
      exact fits_right R1 hfit ⟨n, hgetj⟩
  refine ⟨ds.map Int.toNat, ?_, ?_⟩
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map]
    exact (Int.toNat_of_nonneg (hall j h1).1).symm
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have h := hall j hj
    omega

theorem digits_length_lt {bs : List Ode.Val} : ∀ {w o : Nat} {d : Int}, 0 < w → Ode.digits bs w o = some d → o + w ≤ bs.length
  | 0, _, _, hw, _ => by omega
  | 1, o, d, _, h => by
    simp only [Ode.digits] at h
    cases ho : bs[o]? with
    | none => simp [ho] at h
    | some v =>
      have := (List.getElem?_eq_some_iff.mp ho).1
      omega
  | w + 2, o, d, _, h => by
    conv at h => lhs; unfold Ode.digits
    cases ho : bs[o]? with
    | none => simp [ho] at h
    | some v =>
      cases v with
      | int x =>
        cases hr : Ode.digits bs (w + 1) (o + 1) with
        | none => simp [ho, hr] at h
        | some r =>
          have := digits_length_lt (w := w + 1) (o := o + 1) (by omega) hr
          omega
      | _ => simp [ho] at h

/-- `s` evaluates to `v` within at most `F` steps of `Ode.evalSpec`. -/
def IsLe (olds : List Def) (F : Nat) (env : List (String × Ode.Val)) (s : SExpr) (v : Ode.Val) : Prop :=
  ∃ F' ≤ F, Ode.evalSpec olds F' env s = some v

theorem IsLe.is {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} {s : SExpr} {v : Ode.Val} (h : IsLe olds F env s v) : Is olds env s v :=
  let ⟨F', _, hF⟩ := h; ⟨F', hF⟩

theorem IsLe.ifx {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} {c a b : SExpr} {v : Ode.Val} (h : IsLe olds F env (.ifx c a b) v) :
    (Is olds env c (.bool true) ∧ IsLe olds F env a v) ∨ (Is olds env c (.bool false) ∧ IsLe olds F env b v) := by
  obtain ⟨F', hF', hev⟩ := h
  cases F' with | zero => simp [Ode.evalSpec] at hev | succ F' =>
  simp only [Ode.evalSpec] at hev
  cases hc : Ode.evalSpec olds F' env c with
  | none => simp [hc] at hev
  | some vc =>
    cases vc with
    | bool t =>
      cases t
      · exact .inr ⟨⟨F', hc⟩, F', by omega, by simpa [hc] using hev⟩
      · exact .inl ⟨⟨F', hc⟩, F', by omega, by simpa [hc] using hev⟩
    | _ => simp [hc] at hev

theorem IsLe.letx {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} {x : String} {e rest : SExpr} {v : Ode.Val} (h : IsLe olds F env (.letx x e rest) v) :
    ∃ u, IsLe olds F env e u ∧ IsLe olds F ((x, u) :: env) rest v := by
  obtain ⟨F', hF', hev⟩ := h
  cases F' with | zero => simp [Ode.evalSpec] at hev | succ F' =>
  simp only [Ode.evalSpec] at hev
  cases he : Ode.evalSpec olds F' env e with
  | none => simp [he] at hev
  | some u =>
    simp only [he] at hev
    exact ⟨u, ⟨F', by omega, he⟩, ⟨F', by omega, hev⟩⟩

theorem IsLe.view {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} {f : String} {a i : SExpr} {v : Ode.Val}
    (own : Ode.own.contains f = true) (w : Ode.viewWidth f ≠ 0) (h : IsLe olds F env (.call f (.cons a (.cons i .nil))) v) :
    ∃ bs k d, IsLe olds F env a (.list bs) ∧ Is olds env i (.int k) ∧ 0 ≤ k ∧ Ode.digits bs (Ode.viewWidth f) k.toNat = some d ∧ v = .int d := by
  obtain ⟨F', hF', hev⟩ := h
  cases F' with | zero => simp [Ode.evalSpec] at hev | succ F' =>
  have hnotlen : (f == "len") = false := by cases hfe : f == "len" with | false => rfl | true => exfalso; have := eq_of_beq hfe; subst this; simp [Ode.viewWidth] at w
  simp only [Ode.evalSpec, Ode.evalList] at hev
  cases ha : Ode.evalSpec olds F' env a with
  | none => simp [ha] at hev
  | some va =>
  cases hi : Ode.evalSpec olds F' env i with
  | none => simp [ha, hi] at hev
  | some vi =>
  simp only [ha, hi, hnotlen, Bool.false_eq_true, ite_false, own, ite_true] at hev
  cases va with
  | list bs =>
    cases vi with
    | int k =>
      simp only [Ode.builtin, w, false_or] at hev
      by_cases hk : k < 0
      · simp [hk] at hev
      · simp only [hk, ite_false] at hev
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hev
        exact ⟨bs, k, d, ⟨F', by omega, ha⟩, ⟨F', hi⟩, by omega, hd, rfl⟩
    | _ => simp [Ode.builtin] at hev
  | int _ =>
    cases vi with
    | list _ =>
      have hne : (f == "le_bytes") = false := by cases hfe : f == "le_bytes" with | false => rfl | true => exfalso; have := eq_of_beq hfe; subst this; simp [Ode.viewWidth] at w
      simp [Ode.builtin, hne] at hev
    | _ => simp [Ode.builtin] at hev
  | bool _ => simp [Ode.builtin] at hev

theorem IsLe.leBytes {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} {m : Int} {l : SExpr} {v : Ode.Val}
    (h : IsLe olds F env (.call "le_bytes" (.cons (.num m) (.cons l .nil))) v) :
    ∃ xs bs, IsLe olds F env l (.list xs) ∧ 0 ≤ m ∧ Ode.ofIntsLE m.toNat xs = some bs ∧ v = .list bs := by
  obtain ⟨F', hF', hev⟩ := h
  cases F' with | zero => simp [Ode.evalSpec] at hev | succ F' =>
  conv at hev => lhs; unfold Ode.evalSpec
  simp only [Ode.evalList] at hev
  cases hm_ev : Ode.evalSpec olds F' env (.num m) with
  | none => simp [hm_ev] at hev
  | some vm =>
    obtain ⟨rfl, hm⟩ := Is.num ⟨F', hm_ev⟩
    cases hl : Ode.evalSpec olds F' env l with
    | none => simp [hm_ev, hl] at hev
    | some vl =>
      simp only [hm_ev, hl, String.reduceBEq, Bool.false_eq_true, ite_false, show Ode.own.contains "le_bytes" = true by decide, ite_true, Ode.builtin] at hev
      cases vl with
      | list xs =>
        by_cases hvalid : (m == 1 || m == 2 || m == 4 || m == 8) = true
        · simp only [hvalid, ite_true] at hev
          obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hev
          exact ⟨xs, bs, ⟨F', by omega, hl⟩, hm, hbs, rfl⟩
        · simp [hvalid] at hev
      | _ => simp at hev

private theorem evalEach_get {f : Int → Option Ode.Val} :
    ∀ {n : Nat} {lo : Int} {xs : List Ode.Val}, Ode.evalEach f n lo = some xs →
      xs.length = n ∧ ∀ i (hi : i < xs.length), f (lo + i) = some xs[i]
  | 0, _, xs, h => by simp only [Ode.evalEach, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ hi => by cases hi⟩
  | n + 1, lo, xs, h => by
    simp only [Ode.evalEach] at h
    cases h0 : f lo with
    | none => simp [h0] at h
    | some x =>
    cases hr : Ode.evalEach f n (lo + 1) with
    | none => simp [h0, hr] at h
    | some rest =>
      simp only [h0, hr, Option.some.injEq] at h; subst h
      obtain ⟨rlen, rget⟩ := evalEach_get hr
      refine ⟨by simp [rlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := rget i (by simpa using hi)
        have heq : lo + 1 + (i : Int) = lo + ((i + 1 : Nat) : Int) := by omega
        rw [heq] at this; exact this

theorem IsLe.each {olds : List Def} {F : Nat} {env : List (String × Ode.Val)} {x : String} {b : SExpr} {n : Nat} {xs : List Ode.Val}
    (h : IsLe olds F env (.each b x (.num 0) (.num n)) (.list xs)) :
    xs.length = n ∧ ∀ j (hj : j < xs.length), IsLe olds F ((x, .int (j : Int)) :: env) b xs[j] := by
  obtain ⟨F', hF', hev⟩ := h
  cases F' with | zero => simp [Ode.evalSpec] at hev | succ F' =>
  conv at hev => lhs; unfold Ode.evalSpec
  cases h0 : Ode.evalSpec olds F' env (.num 0) with
  | none => simp [h0] at hev
  | some v0 =>
    cases (Is.num ⟨F', h0⟩).1
    cases hn : Ode.evalSpec olds F' env (.num n) with
    | none => simp [h0, hn] at hev
    | some vn =>
      cases (Is.num ⟨F', hn⟩).1
      simp only [h0, hn, Int.sub_zero, Int.toNat_natCast] at hev
      obtain ⟨ys, hys, heq⟩ := Option.map_eq_some_iff.mp hev
      injection heq with heq; subst heq
      obtain ⟨ylen, yget⟩ := evalEach_get hys
      exact ⟨ylen, fun j hj => ⟨F', by omega, by simpa using yget j hj⟩⟩

/-- Strong-induction invariant for the active recursive definition stored in `K.self`. -/
def SelfOk (defs : List Definition) (olds : List Def) (F : Nat) (self : Option (Nat × String × Nat × Nat × List (String × Means))) : Prop :=
  match self with
  | none => True
  | some (k, f, n, w, names0) =>
    ∀ F' < F, ∀ d o, defs[k]? = some d → Ode.findDef olds f = some o →
      ∀ E' env' v,
        Related { takes := d.params, names := names0, here := d.names, given := d.requires.filter (·.fixed 0), old := false, self := some (k, f, n, w, names0) } defs E' env' →
        0 < n → 0 < w → (w = 1 → ∃ l : List Nat, v = .list (l.map fun (b : Nat) => .int b)) →
        Ode.evalSpec olds F' env' o.body = some v →
        ∃ (bs : List Ode.Val) (ds : List Nat), v = .list bs ∧ Has defs E' d.body (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = n ∧
          (1 < w → ∀ d ∈ ds, d < 256 ^ w) ∧ bs.length = w * n ∧ ∀ i (hi : i < ds.length), Ode.digits bs w (w * i) = some (ds[i] : Int)

/-- **Mutual soundness of `elem`, `items`, and `bytes` by strong induction on `Ode.evalSpec` fuel `F`, then `depth`.** -/
theorem arrays_bytes_right_at {defs : List Definition} {olds : List Def} {fuel : Nat} : ∀ (F : Nat) (depth : Nat),
    (∀ {K : Known} {E : Env} {env : Nat → List (String × Ode.Val)} {n w : Nat} {e : Expr} {xs : List Ode.Val},
      (∀ i, i < n → Related K defs { E with vars := [.int (i : Int)] } (env i)) → SelfOk defs olds F K.self → E.vars = [] → 0 < n → xs.length = n →
      (∀ i (h : i < xs.length), ∃ s, elem defs olds fuel depth K n w e s = true ∧ IsLe olds F (env i) s xs[i]) →
        ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ xs = ds.map .int) ∧
    (∀ {K : Known} {E : Env} {env : List (String × Ode.Val)} {n w : Nat} {e : Expr} {s : SExpr} {xs : List Ode.Val},
      Related K defs E env → SelfOk defs olds F K.self → 0 < n → items defs olds fuel depth K n w e s = true → IsLe olds F env s (.list xs) →
        ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ xs = ds.map .int ∧ ds.length = n) ∧
    (∀ {K : Known} {E : Env} {env : List (String × Ode.Val)} {n w : Nat} {e : Expr} {s : SExpr} {v : Ode.Val},
      bytes defs olds fuel depth K n w e s = true → Related K defs E env → SelfOk defs olds F K.self → 0 < n → 0 < w →
      (w = 1 → ∃ l : List Nat, v = .list (l.map fun (b : Nat) => .int b)) → IsLe olds F env s v →
        ∃ (bs : List Ode.Val) (ds : List Nat), v = .list bs ∧ Has defs E e (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = n ∧
          (1 < w → ∀ d ∈ ds, d < 256 ^ w) ∧ bs.length = w * n ∧ ∀ i (hi : i < ds.length), Ode.digits bs w (w * i) = some (ds[i] : Int)) := by
  intro F
  refine Nat.strongRecOn F fun F ihF => ?_
  intro depth
  induction depth with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ pos len all; obtain ⟨_, h, _⟩ := all 0 (by omega); unfold elem at h; cases h
    · intro _ _ _ _ _ _ _ _ _ _ _ h; unfold items at h; cases h
    · intro _ _ _ _ _ _ _ _ h; unfold bytes at h; cases h
  | succ depth ih =>
    obtain ⟨ihE, ihI, ihB⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · -- `elem`
      intro K E env n w e xs R hself vars pos len all
      have out {i : Nat} {e : Expr} (h : e.fixed 0 = true) : To defs { E with vars := [.int (i : Int)] } E e e := (Alike.none E _).back.to h
      have whole {e : Expr} (he : ∃ k, e = .param k ∨ e = .old k)
          (h : ∀ i (h : i < xs.length), ∃ s, (K.array e == some (some n) && (K.element e).any (·.same (.unsigned w)) && number defs olds fuel K (.index e (.var 0)) s) = true ∧ IsLe olds F (env i) s xs[i]) :
          ∃ ds : List Int, Has defs E e (.list (ds.map .int)) ∧ xs = ds.map .int := by
        have fe : e.fixed 0 = true := by obtain ⟨k, rfl | rfl⟩ := he <;> rfl
        obtain ⟨_, h0, _⟩ := h 0 (by omega)
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨vs, hl, hlen⟩ := (R 0 pos).array h0.1.1
        have hl := out fe _ hl
        have hlen := hlen n rfl
        refine ⟨vs, hl, List.ext_getElem (by simp [len, hlen]) fun i h1 h2 => ?_⟩
        obtain ⟨s, hs, is⟩ := h i h1
        simp only [Bool.and_eq_true] at hs
        obtain ⟨d, e1, hd⟩ := number_right (R i (by omega)) fuel hs.2 is.is
        obtain ⟨l, j, hl', hj, el⟩ := hd.index_inv
        cases hj.unique (Has.var (v := .int (i : Int)) rfl)
        cases hl.unique (out fe _ hl')
        have el : (vs.map Val.int)[i]? = some (.int d) := by simpa [element] using el
        rw [e1]
        simp only [List.getElem?_map, Option.map_eq_some_iff, Val.int.injEq] at el
        obtain ⟨x, hx, rfl⟩ := el
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hx
        simp
      cases e
      case ite c a b =>
        have one (i : Nat) (hi : i < xs.length) : ∃ t s, Has defs E c (.bool t) ∧ elem defs olds fuel depth K n w (if t then a else b) s = true ∧ IsLe olds F (env i) s xs[i] := by
          obtain ⟨s, h, is⟩ := all i hi
          unfold elem at h
          split at h
          · rename_i c' a' b' t x y e
            cases e
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨fc, _⟩, h⟩ := h
            have side {v : Bool} {l : SExpr} (m : (v, l) ∈ [(true, x), (false, y)]) (ht : Is olds (env i) t (.bool v)) (hl : IsLe olds F (env i) l xs[i]) :
                ∃ t s, Has defs E c (.bool t) ∧ elem defs olds fuel depth K n w (if t then a else b) s = true ∧ IsLe olds F (env i) s xs[i] := by
              obtain ⟨A, mA, hA⟩ := cases_right v t (.of_value ht)
              have h := List.all_eq_true.mp (List.all_eq_true.mp h _ m) _ mA
              simp only [Bool.or_eq_true, Bool.and_eq_true] at h
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨true, l, out fc _ (shows_right (R i (by omega)) fuel h1 hA), by simpa using h2, hl⟩
              · exact ⟨false, l, out fc _ (shows_right (R i (by omega)) fuel h1 hA), by simpa using h2, hl⟩
            rcases is.ifx with ⟨ht, is⟩ | ⟨ht, is⟩
            · exact side (by simp) ht is
            · exact side (by simp) ht is
          all_goals simp_all
        obtain ⟨t, _, hc, _, _⟩ := one 0 (by omega)
        obtain ⟨ds, hd, e⟩ := ihE R hself vars pos len fun i hi => by
          obtain ⟨t', s, hc', h, is⟩ := one i hi
          cases hc.unique hc'
          exact ⟨s, h, is⟩
        exact ⟨ds, hc.ite hd, e⟩
      case param k => exact whole ⟨k, .inl rfl⟩ fun i hi => by simpa only [elem] using all i hi
      case old k => exact whole ⟨k, .inr rfl⟩ fun i hi => by simpa only [elem] using all i hi
      case through t r body =>
        have one (i : Nat) (hi : i < xs.length) : t = .list ∧ (∃ hi, r = .op .range (.num 0) hi ∧ hi.const = some n) ∧ ∃ d : Int, xs[i] = .int d ∧ Has defs { E with vars := [.int (i : Int)] } body (.int d) := by
          obtain ⟨s, h, is⟩ := all i hi
          unfold elem at h
          split at h
          · rename_i e; cases e
          · rename_i e; cases e
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, hn⟩, hbody⟩ := h
            refine ⟨rfl, ⟨_, rfl, hn⟩, ?_⟩
            rcases Bool.or_eq_true_iff.mp hbody with hnum | hidx
            · exact number_right (R i (by omega)) fuel hnum is.is
            · split at hidx
              · rename_i a j v arrS idx
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hidx
                obtain ⟨⟨⟨hu1, hw_eq⟩, hat⟩, hsh⟩ := hidx
                rw [hw_eq] at hu1 hat hsh
                cases hshape : shapeOf olds 32 arrS with
                | none => simp [hshape] at hsh
                | some mu =>
                  obtain ⟨m, u'⟩ := mu
                  simp only [hshape, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh
                  obtain ⟨⟨hm0, hu'eq⟩, hbytes⟩ := hsh
                  have view : Ode.own.contains v = true ∧ Ode.viewWidth v = w := by
                    by_cases h1 : v = ".u16"
                    · subst h1; simp at hw_eq; subst hw_eq; decide
                    · by_cases h2 : v = ".u32"
                      · subst h2; simp at hw_eq; subst hw_eq; decide
                      · by_cases h3 : v = ".u64"
                        · subst h3; simp at hw_eq; subst hw_eq; decide
                        · exfalso; simp [h1, h2, h3] at hw_eq; omega
                  obtain ⟨bs, k, d, harr, hki, k0, hdig, hexs⟩ := is.view view.1 (by rw [view.2]; omega)
                  rw [view.2] at hdig
                  obtain ⟨bs', ds, hebs, has, hlen, _, hblen, hdigs⟩ :=
                    ihB hbytes (R i (by omega)) hself hm0 (by omega) (fun h1 => by omega) harr
                  cases hebs
                  obtain ⟨idxN, hki_eq, hj_has⟩ : ∃ idxN : Nat, k = ((w * idxN : Nat) : Int) ∧ Has defs { E with vars := [.int (i : Int)] } j (.int idxN) := by
                    unfold placed.at_ at hat
                    rcases Bool.or_eq_true_iff.mp hat with hc | hm
                    · split at hc
                      · cases hjc : j.const with
                        | none => simp [hjc] at hc
                        | some c =>
                          simp only [hjc, Option.any_some, beq_iff_eq] at hc
                          cases (Is.num hki).1
                          exact ⟨c, hc, Expr.const_has hjc⟩
                      · cases hc
                    · split at hm
                      · rename_i op_s n_s i_s
                        simp only [Bool.and_eq_true, beq_iff_eq] at hm
                        obtain ⟨⟨rfl, rfl⟩, hs⟩ := hm
                        obtain ⟨u1, u2, hu1', hu2', hbin⟩ := hki.bin
                        cases (Is.num hu1').1
                        obtain ⟨jv, rfl, hjv⟩ := number_right (R i (by omega)) fuel hs hu2'
                        have hv : (w : Int) * jv = k := by
                          simpa only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Ode.Val.int.injEq] using hbin
                        have j0 : 0 ≤ jv := by
                          rcases Int.lt_or_le jv 0 with neg | ok
                          · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < w by omega) neg; omega
                          · exact ok
                        obtain ⟨jv, rfl⟩ := Int.eq_ofNat_of_zero_le j0
                        exact ⟨jv, by rw [← hv]; rfl, hjv⟩
                      · cases hm
                  subst hki_eq
                  rw [Int.toNat_natCast] at hdig
                  have hbound := digits_length_lt (by omega) hdig
                  have hlt : idxN < m := by
                    have hmul : w * (idxN + 1) ≤ w * m := by rw [Nat.mul_succ]; omega
                    have := Nat.le_of_mul_le_mul_left hmul (by omega)
                    omega
                  have hdig_eq := hdigs idxN (by omega)
                  have hd_eq : d = (ds[idxN]'(by omega) : Int) := Option.some.inj (hdig.symm.trans hdig_eq)
                  refine ⟨d, hexs, ?_⟩
                  rw [hd_eq]
                  exact has.index hj_has (by simp [element, hlen, hlt])
              · cases hidx
          all_goals simp_all
        obtain ⟨rfl, ⟨hi, rfl, hn⟩, _⟩ := one 0 (by omega)
        obtain ⟨ds, rfl⟩ := ints_of fun i hi => let ⟨_, _, d, e, _⟩ := one i hi; ⟨d, e⟩
        have len : ds.length = n := by simpa using len
        refine ⟨ds, Has.each (xs := (List.range n).map fun (k : Nat) => .int (k : Int)) ((Has.num 0).op (Expr.const_has hn) (by simp [Op.apply])) (Each.of_get (by simp [len]) fun i h1 h2 => ?_), rfl⟩
        obtain ⟨_, _, d, e, hd⟩ := one i (by simpa using h2)
        simp only [List.getElem_map, Ode.Val.int.injEq] at e
        simp only [List.getElem_map, List.getElem_range, e, vars, List.nil_append]
        exact hd
      all_goals obtain ⟨_, h, _⟩ := all 0 (by omega); simp [elem] at h
    · -- `items`
      intro K E env n w e s xs R hself pos h i
      unfold items at h
      split at h
      · rename_i x
        obtain ⟨_, there, ds, he, has, len, _⟩ := R.names (eq_of_beq h)
        cases i.is.name.symm.trans there
        cases he
        exact ⟨ds.map fun (d : Nat) => (d : Int), by simpa [Function.comp_def] using has, by simp [Function.comp_def], by simpa using len⟩
      · rename_i x v lo m
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, none⟩, fx⟩, h⟩ := h
        have vars : E.vars = [] := List.eq_nil_of_length_eq_zero (R.vars.trans none)
        obtain ⟨len, all⟩ := IsLe.each i
        have inner (j : Nat) (hj : j < n) : Related ({ K with names := (v, .value (.var 0) 0) :: K.names, vars := 1 }.and [.op .le (.num 0) (.var 0), .op .lt (.var 0) (.num n)])
            defs { E with vars := [.int (j : Int)] } ((v, .int (j : Int)) :: env) := by
          have R1 : Related { K with names := (v, .value (.var 0) 0) :: K.names, vars := 1 } defs { E with vars := [.int (j : Int)] } ((v, .int (j : Int)) :: env) := by
            have := R.var (.int (j : Int)) (ns := (v, .value (.var 0) 0) :: K.names) (env' := (v, .int (j : Int)) :: env) fun {y m'} hl => by
              simp only [List.lookup_cons] at hl ⊢
              split at hl
              · cases hl; exact ⟨_, rfl, j, rfl, Has.var (by simp [vars])⟩
              · obtain ⟨u, there, st⟩ := R.names hl
                exact ⟨u, there, (Alike.none E _).stands (fx _ (lookup_mem hl)) st⟩
            rw [vars, none] at this
            exact this
          refine R1.and fun g mg _ => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
          rcases mg with rfl | rfl
          · exact (Has.num 0).op (Has.var (v := .int (j : Int)) rfl) (by simp [Op.apply, Int.natCast_nonneg])
          · exact (Has.var (v := .int (j : Int)) rfl).op (Has.num n) (by simp [Op.apply, Int.ofNat_lt.mpr hj])
        obtain ⟨ds, hd, rfl⟩ := ihE (env := fun j => (v, .int (j : Int)) :: env) inner hself vars pos len fun j hj => ⟨x, h, all j hj⟩
        exact ⟨ds, hd, rfl, by simpa using len⟩
      · rename_i es xs'
        simp only [Bool.and_eq_true] at h
        obtain ⟨g, _, hg⟩ := i
        cases g with | zero => simp [Ode.evalSpec] at hg | succ g =>
        simp only [Ode.evalSpec] at hg
        obtain ⟨vs, hvs, e⟩ := Option.map_eq_some_iff.mp hg
        cases e
        obtain ⟨ds, hd, rfl, len⟩ := listed_right R h.2 ⟨g, hvs⟩
        obtain ⟨it, hit, hlen⟩ := any_some h.1
        exact ⟨ds, hd.list, rfl, by rw [← len it hit]; simpa using hlen⟩
      · cases h
    · -- `bytes`
      intro K E env n w e s v h R hself pos wpos case1 i
      unfold bytes at h
      rcases Bool.or_eq_true_iff.mp h with hdir | hrest
      · unfold bytesDirect at hdir
        split at hdir
        · rename_i x
          simp only [Bool.and_eq_true, beq_iff_eq] at hdir
          obtain ⟨_, there, bs, xs, rfl, _, has, len, dig⟩ := R.names hdir.1.1
          cases i.is.name.symm.trans there
          obtain ⟨_, hel, same⟩ := any_some hdir.2
          cases Kind.same_eq same
          obtain ⟨vs, he, small, hlen⟩ := Kind.numbers (R.width hdir.1.2 hel has)
          have exs : xs = vs.map fun (d : Nat) => (d : Int) := (List.map_inj_right fun a b h => Val.int.inj h).mp (by simpa [Function.comp_def] using Val.list.inj he)
          subst exs
          have hvlen : vs.length = n := hlen n rfl
          refine ⟨bs, vs, rfl, by simpa [Function.comp_def] using has, hvlen, fun _ d hd => small d hd, by simpa [hvlen] using len, fun idx hidx => ?_⟩
          have hd := dig idx (by simpa [hvlen] using hidx)
          rw [List.getElem_map, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (small _ (List.getElem_mem hidx)))] at hd
          exact hd
        · rename_i f m x
          simp only [Bool.and_eq_true, beq_iff_eq] at hdir
          obtain ⟨⟨rfl, rfl⟩, hx⟩ := hdir
          obtain ⟨vs, hvs, hb⟩ := (Ode.Value.own_iff (by decide) (by decide)).mp i.is
          obtain ⟨a, _, rfl, ha, hr⟩ := hvs.cons_inv
          obtain ⟨y, _, rfl, hy, hr⟩ := hr.cons_inv
          cases hr.nil_inv
          cases (Is.num ha).1
          obtain ⟨_, there, ds, rfl, has, hlen, hsmall⟩ := R.names hx
          cases (Is.name hy).symm.trans there
          simp only [Ode.builtin, Int.toNat_natCast] at hb
          split at hb
          · obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hb
            obtain ⟨ds', hds', small', blen, dig⟩ := ofIntsLE_digits hbs
            have eqds : ds = ds' := (List.map_inj_right fun a b h => Int.ofNat.inj (Ode.Val.int.inj h)).mp hds'
            subst eqds
            exact ⟨bs, ds, rfl, has, hlen, fun _ d hd => small' d hd, by simpa [hlen] using blen, fun idx hidx => dig idx hidx⟩
          · cases hb
        · cases hdir
      · split at hrest
        · obtain ⟨e', he, h⟩ := any_some hrest
          obtain ⟨bs, ds, rfl, hds, rest⟩ := ihB h R.closed hself pos wpos case1 i
          exact ⟨bs, ds, rfl, Has.here (by rw [R.here]; exact he) hds, rest⟩
        · rename_i x d rest _
          obtain ⟨u, hu, hr⟩ := i.letx
          cases hsc : (List.range K.here.length).find? (fun k => K.here[k]?.any fun e => number defs olds fuel K.closed e d) with
          | some k =>
            rw [hsc] at hrest
            have there := List.find?_some hsc
            obtain ⟨e', he', hs⟩ := any_some there
            obtain ⟨m, rfl, hm⟩ := number_right R.closed fuel hs hu.is
            have named : Has defs E (.here k) (.int (m - 0)) := by rw [Int.sub_zero]; exact Has.here (e := e') (by rw [R.here]; exact he') hm
            exact ihB hrest (R.name (by simp) ⟨m, rfl, named⟩ fun y u ne h => by simp only [List.lookup_cons, ne]; exact h) hself pos wpos case1 hr
          | none =>
            rw [hsc] at hrest
            rcases Bool.or_eq_true_iff.mp hrest with hwords | hshape
            · cases hd : d with
              | list xs =>
                rw [hd] at hwords; dsimp only at hwords
                cases hlenS : shapeOf.lenS xs with
                | none => simp [hlenS] at hwords
                | some m =>
                  rw [hlenS] at hwords; dsimp only at hwords
                  split at hwords
                  · cases hwords
                  · rename_i hm0
                    have hmpos : 0 < m := Nat.pos_of_ne_zero (by simpa using hm0)
                    split at hwords
                    · rename_i k u_w hfound
                      obtain ⟨k', _, hfk⟩ := List.exists_of_findSome?_eq_some hfound
                      cases hk : (K.here[k']? : Option Expr) with
                      | none => simp [hk] at hfk
                      | some ek =>
                        cases ek with
                        | list elts =>
                          simp only [hk] at hfk
                          obtain ⟨es, hes, hfk⟩ := Option.bind_eq_some_iff.mp hfk
                          split at hfk
                          · obtain ⟨u', _, hu'⟩ := List.exists_of_findSome?_eq_some hfk
                            split at hu' <;> cases hu'
                            rename_i hcond
                            obtain ⟨hfit, hit⟩ := Bool.and_eq_true_iff.mp hcond
                            rw [hd] at hu
                            obtain ⟨f', hf'le, hf'⟩ := hu
                            cases f' with | zero => simp [Ode.evalSpec] at hf' | succ f' =>
                            simp only [Ode.evalSpec] at hf'
                            obtain ⟨vs, hvs, heu⟩ := Option.map_eq_some_iff.mp hf'
                            subst heu
                            have hli : IsLe olds F env (.list xs) (.list vs) := ⟨f' + 1, hf'le, by simp [Ode.evalSpec, hvs]⟩
                            obtain ⟨ds, hds, hevs, hdlen⟩ := ihI R.closed hself hmpos hit hli
                            subst hevs
                            obtain ⟨ns, rfl, hns⟩ := list_fits_nats R.closed hes hds hfit
                            have hhere : Has defs E (.here k) (.list (ns.map fun (d : Nat) => .int d)) :=
                              Has.here (e := .list elts) (by rw [R.here]; exact hk) (by simpa [Function.comp_def] using hds)
                            have hnslen : ns.length = m := by simpa using hdlen
                            have R' := R.hereName (x := x) (m := .words (.here k) m u_w) (v := .list (ns.map fun (d : Nat) => .int d))
                              (env' := (x, .list (ns.map fun (d : Nat) => .int d)) :: env) (k := k) (n := m) (w := u_w)
                              (by simp) ⟨ns, rfl, hhere, hnslen, hns⟩ ⟨ns, hhere, hnslen, hns⟩
                              (fun y u' ne h => by simp [List.lookup_cons, ne, h])
                            have hr' : IsLe olds F ((x, .list (ns.map fun (d : Nat) => .int d)) :: env) rest v := by
                              simpa [List.map_map, Function.comp_def] using hr
                            exact ihB hwords R' hself pos wpos case1 hr'
                          · cases hfk
                        | _ => simp [hk] at hfk
                    · cases hwords
              | each eb ev elo ehi =>
                rw [hd] at hwords
                split at hwords
                · rename_i h_not_list
                  cases h_not_list
                · rename_i _ _ hiN heach_eq
                  cases heach_eq
                  split at hwords
                  · cases hwords
                  · rename_i hmpos_h
                    have hmpos : 0 < hiN.toNat := by omega
                    dsimp only at hwords
                    split at hwords
                    · rename_i k u_w hfound
                      obtain ⟨k', _, hfk⟩ := List.exists_of_findSome?_eq_some hfound
                      cases hk : (K.here[k']? : Option Expr) with
                      | none => simp [hk] at hfk
                      | some ek =>
                        cases ek with
                        | through wt wr wbody =>
                          cases wt with
                          | list =>
                            cases wr with
                            | op ro rlo rhi =>
                              cases ro with
                              | range =>
                                cases rlo with
                                | num rn =>
                                  cases rn with
                                  | zero =>
                                    simp only [hk] at hfk
                                    split at hfk
                                    · rename_i hhiconst
                                      obtain ⟨u', _, hu'⟩ := List.exists_of_findSome?_eq_some hfk
                                      split at hu' <;> cases hu'
                                      rename_i hcond
                                      obtain ⟨hfit, hit⟩ := Bool.and_eq_true_iff.mp hcond
                                      rw [hd] at hu
                                      have ⟨vs, heu⟩ : ∃ vs, u = .list vs := by
                                        obtain ⟨f', _, hf'⟩ := hu
                                        cases f' with | zero => simp [Ode.evalSpec] at hf' | succ f' =>
                                        simp only [Ode.evalSpec] at hf'
                                        split at hf'
                                        · obtain ⟨vs, _, heu⟩ := Option.map_eq_some_iff.mp hf'; exact ⟨vs, heu.symm⟩
                                        · cases hf'
                                      subst heu
                                      obtain ⟨ds, hds, hevs, hdlen⟩ := ihI R.closed hself hmpos hit hu
                                      subst hevs
                                      obtain ⟨ns, rfl, hns⟩ := each_fits_nats R.closed (eq_of_beq hhiconst) hds hfit
                                      have hhere : Has defs E (.here k) (.list (ns.map fun (d : Nat) => .int d)) :=
                                        Has.here (e := .through .list (.op .range (.num 0) rhi) wbody) (by rw [R.here]; exact hk) (by simpa [Function.comp_def] using hds)
                                      have hnslen : ns.length = hiN.toNat := by simpa using hdlen
                                      have R' := R.hereName (x := x) (m := .words (.here k) hiN.toNat u_w) (v := .list (ns.map fun (d : Nat) => .int d))
                                        (env' := (x, .list (ns.map fun (d : Nat) => .int d)) :: env) (k := k) (n := hiN.toNat) (w := u_w)
                                        (by simp) ⟨ns, rfl, hhere, hnslen, hns⟩ ⟨ns, hhere, hnslen, hns⟩
                                        (fun y u' ne h => by simp [List.lookup_cons, ne, h])
                                      have hr' : IsLe olds F ((x, .list (ns.map fun (d : Nat) => .int d)) :: env) rest v := by
                                        simpa [List.map_map, Function.comp_def] using hr
                                      exact ihB hwords R' hself pos wpos case1 hr'
                                    · cases hfk
                                  | succ _ => simp [hk] at hfk
                                | _ => simp [hk] at hfk
                              | _ => simp [hk] at hfk
                            | _ => simp [hk] at hfk
                          | _ => simp [hk] at hfk
                        | _ => simp [hk] at hfk
                    · cases hwords
                · cases hwords
              | _ => simp [hd] at hwords
            · cases hsh : shapeOf olds 32 d with
              | none => simp [hsh] at hshape
              | some mu =>
                obtain ⟨m, u_w⟩ := mu
                rw [hsh] at hshape; dsimp only at hshape
                split at hshape
                · cases hshape
                · rename_i hok
                  have hmpos : 0 < m := by by_cases hm : m = 0; exact absurd (by simp [hm]) hok; omega
                  have hu1 : 1 < u_w := by by_cases hle : u_w ≤ 1; exact absurd (by simp [hle]) hok; omega
                  cases hfk : (List.range K.here.length).find? (fun k => K.here[k]?.any fun e_k => bytes defs olds fuel depth K.closed m u_w e_k d) with
                  | none => simp [hfk] at hshape
                  | some k =>
                    rw [hfk] at hshape; dsimp only at hshape
                    have hthere := List.find?_some hfk
                    obtain ⟨e_k, hek, hbytes⟩ := any_some hthere
                    obtain ⟨bs, ds, rfl, hds, hlen, hsmall, hblen, hdig⟩ :=
                      ihB hbytes R.closed hself hmpos (by omega) (fun h1 => by omega) hu
                    have hsm : ∀ d ∈ ds, d < 256 ^ u_w := hsmall hu1
                    have hhere : Has defs E (.here k) (.list (ds.map fun (d : Nat) => .int d)) :=
                      Has.here (e := e_k) (by rw [R.here]; exact hek) hds
                    have hst : (Means.array (.here k) u_w).Stands defs E (.list bs) := by
                      refine ⟨bs, ds.map fun (d : Nat) => (d : Int), rfl, by omega, by simpa [Function.comp_def] using hhere, by simpa [hlen] using hblen, fun idx hidx => ?_⟩
                      have hlt : idx < ds.length := by simpa using hidx
                      rw [List.getElem_map, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (hsm _ (List.getElem_mem hlt)))]
                      exact hdig idx hlt
                    have R' := R.hereName (x := x) (m := .array (.here k) u_w) (v := .list bs) (env' := (x, .list bs) :: env) (k := k) (n := m) (w := u_w)
                      (by simp) hst ⟨ds, hhere, hlen, hsm⟩
                      (fun y u' ne h => by simp [List.lookup_cons, ne, h])
                    exact ihB hshape R' hself pos wpos case1 hr
        · rename_i c a b t x y
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨⟨_, _⟩, hall⟩ := hrest
          have side {bv : Bool} {l : SExpr} (m : (bv, l) ∈ [(true, x), (false, y)]) (ht : Is olds env t (.bool bv)) (hl : IsLe olds F env l v) :
              ∃ (bs : List Ode.Val) (ds : List Nat), v = .list bs ∧ Has defs E (.ite c a b) (.list (ds.map fun (d : Nat) => .int d)) ∧ ds.length = n ∧
                (1 < w → ∀ d ∈ ds, d < 256 ^ w) ∧ bs.length = w * n ∧ ∀ i (hi : i < ds.length), Ode.digits bs w (w * i) = some (ds[i] : Int) := by
            obtain ⟨A, mA, hA⟩ := cases_right bv t (.of_value ht)
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall _ m) _ mA
            simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
            rcases h1 with ⟨hs, hb⟩ | ⟨hs, hb⟩
            · have hc := shows_right R fuel hs hA
              have R' := R.and fun g mg _ => known_right hc g mg
              obtain ⟨bs, ds, hv, hds, rest⟩ := ihB hb R' hself pos wpos case1 hl
              exact ⟨bs, ds, hv, hc.ite (by simpa using hds), rest⟩
            · have hc := shows_right R fuel hs hA
              have R' := R.and fun g mg _ => known_right hc g mg
              obtain ⟨bs, ds, hv, hds, rest⟩ := ihB hb R' hself pos wpos case1 hl
              exact ⟨bs, ds, hv, hc.ite (by simpa using hds), rest⟩
          rcases i.ifx with ⟨ht, hl⟩ | ⟨ht, hl⟩
          · exact side (by simp) ht hl
          · exact side (by simp) ht hl
        · rename_i k as f ss
          cases hia : innerArr defs olds fuel (offset defs olds fuel K) (shows defs olds fuel K) (bytes defs olds fuel depth K) K k as f ss with
          | none => simp [hia] at hrest
          | some triple =>
            obtain ⟨K', e', s'⟩ := triple
            simp only [hia] at hrest
            obtain ⟨F0, hF0_le, hev⟩ := i
            cases F0 with | zero => simp [Ode.evalSpec] at hev | succ F' =>
            have A : ArrRightAt defs E olds F' env (bytes defs olds fuel depth K) := fun hm hw ha hi => by
              obtain ⟨bs, ds, rfl, has, hlen, hsm, hblen, hdig⟩ := ihB ha R hself hm (by omega) (fun h1 => by omega) ⟨F', by omega, hi⟩
              exact ⟨bs, ds, rfl, has, hlen, hsm hw, hblen, hdig⟩
            obtain ⟨E', env', d, o, hd, hf, rfl, rfl, hK', R', hev_body, out⟩ :=
              innerArr_right_at R (offset_right R fuel) (shows_right R fuel) A hia hev
            split at hrest
            · rename_i heq_self
              have hself_eq := eq_of_beq heq_self
              rw [hself_eq] at hself
              have R_self : Related { takes := d.params, names := K'.names, here := d.names, given := d.requires.filter (·.fixed 0), old := false, self := some (k, f, n, w, K'.names) } defs E' env' := by
                rw [hK'] at R'
                rcases R' with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
              obtain ⟨bs, ds, rfl, hds, rest⟩ := hself F' (by omega) d o hd hf E' env' v R_self pos wpos case1 hev_body
              exact ⟨bs, ds, rfl, out _ hds, rest⟩
            · have hbytes2 : bytes defs olds fuel depth { takes := d.params, names := K'.names, here := d.names, given := d.requires.filter (·.fixed 0), old := false, self := some (k, f, n, w, K'.names) } n w d.body o.body = true := by
                rw [hK'] at hrest; exact hrest
              have hrec : ∀ G, G ≤ F' → SelfOk defs olds (G + 1) (some (k, f, n, w, K'.names)) := fun G =>
                Nat.strongRecOn G fun G ihG hGF => by
                  intro G' hG' d2 o2 hd2 hf2 E2 env2 v2 R2 pos2 wpos2 case12 hev2
                  cases hd.symm.trans hd2
                  cases hf.symm.trans hf2
                  have hselfG' : SelfOk defs olds G' (some (k, f, n, w, K'.names)) := by
                    cases G' with
                    | zero => intro F'' hlt; omega
                    | succ G0 => exact ihG G0 (by omega) (by omega)
                  exact (ihF G' (by omega) depth).2.2 hbytes2 R2 hselfG' pos2 wpos2 case12 ⟨G', Nat.le_refl _, hev2⟩
              have R_self : Related { takes := d.params, names := K'.names, here := d.names, given := d.requires.filter (·.fixed 0), old := false, self := some (k, f, n, w, K'.names) } defs E' env' := by
                rw [hK'] at R'
                rcases R' with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
              obtain ⟨bs, ds, rfl, hds, rest⟩ := hrec F' (Nat.le_refl _) F' (by omega) d o hd hf E' env' v R_self pos wpos case1 hev_body
              exact ⟨bs, ds, rfl, out _ hds, rest⟩
        · split at hrest
          · rename_i one; cases eq_of_beq one
            obtain ⟨l, rfl⟩ := case1 rfl
            obtain ⟨ds, hd, same, len⟩ := ihI R hself pos hrest i
            have hllen : l.length = n := by have := congrArg List.length same; simpa [len] using this
            refine ⟨l.map fun (b : Nat) => .int b, l, rfl, by rw [← ints_inj same.symm]; exact hd, hllen, fun h1 => by omega, by simp [hllen], fun idx hidx => ?_⟩
            have := (Stands.one l).2 idx hidx
            simpa using this
          · split at hrest
            · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
              obtain ⟨⟨rfl, rfl⟩, hit⟩ := hrest
              obtain ⟨xs, bs, hy, _, hbs, rfl⟩ := i.leBytes
              obtain ⟨ds, rfl, small, blen, dig⟩ := ofIntsLE_digits hbs
              obtain ⟨ds', hd, same, len⟩ := ihI R hself pos hit hy
              have hdlen : ds.length = n := by have := congrArg List.length same; simpa [len] using this
              exact ⟨bs, ds, rfl, by rw [← ints_inj same.symm]; exact hd, hdlen, fun _ d hd => small d hd, by simpa [hdlen] using blen, fun idx hidx => dig idx hidx⟩
            · cases hrest

/-- **Where `bytes` says yes (with no open recursive self-assumption), the bytes are those of the list that the other side has.** -/
theorem bytes_right {defs : List Definition} {olds : List Def} {fuel : Nat} {depth : Nat} {K : Known} {E : Env} {env : List (String × Ode.Val)} {n w : Nat} {e : Expr} {s : SExpr} {l : List Nat}
    (hself : K.self = none) (h : bytes defs olds fuel depth K n w e s = true) (R : Related K defs E env) (pos : 0 < n) (wpos : 0 < w) (i : Is olds env s (.list (l.map fun (b : Nat) => .int b))) :
      ∃ ds : List Nat, Has defs E e (.list (ds.map fun (n : Nat) => .int n)) ∧ ds.length = n ∧ Stands l w ds := by
  obtain ⟨F, hF⟩ := i
  obtain ⟨bs, ds, he, hds, hlen, _, hblen, hdig⟩ := (arrays_bytes_right_at F depth).2.2 h R (by rw [hself]; trivial) pos wpos (fun _ => ⟨l, rfl⟩) ⟨F, Nat.le_refl _, hF⟩
  cases he
  exact ⟨ds, hds, hlen, by simpa [hlen] using hblen, fun idx hidx => hdig idx hidx⟩

/-- **What `givesWord` gives is the element `y`, either directly (`gives`) or via a `w`-byte little-endian read of `bytes`.** -/
theorem givesWord_right {defs : List Definition} {olds : List Def} {fuel depth : Nat} {K : Known} {E : Env} {env : List (String × Ode.Val)} {w : Nat} {y : Expr} {b : SExpr} {u : Ode.Val}
    (hself : K.self = none) (R : Related K defs E env) (h : givesWord defs olds fuel depth K w y b = true) (is : Is olds env b u) :
    ∃ n : Int, u = .int n ∧ Has defs E y (.int n) := by
  unfold givesWord at h
  rcases Bool.or_eq_true_iff.mp h with hg | hidx
  · exact gives_right R hg is
  · split at hidx
    · rename_i a j v arrS idx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hidx
      obtain ⟨⟨⟨hu1, hw_eq⟩, hat⟩, hsh⟩ := hidx
      rw [hw_eq] at hu1 hat hsh
      cases hshape : shapeOf olds 32 arrS with
      | none => simp [hshape] at hsh
      | some mu =>
        obtain ⟨m, u'⟩ := mu
        simp only [hshape, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh
        obtain ⟨⟨hm0, hu'eq⟩, hbytes⟩ := hsh
        have view : Ode.own.contains v = true ∧ Ode.viewWidth v = w := by
          by_cases h1 : v = ".u16"
          · subst h1; simp at hw_eq; subst hw_eq; decide
          · by_cases h2 : v = ".u32"
            · subst h2; simp at hw_eq; subst hw_eq; decide
            · by_cases h3 : v = ".u64"
              · subst h3; simp at hw_eq; subst hw_eq; decide
              · exfalso; simp [h1, h2, h3] at hw_eq; omega
        obtain ⟨bs, k, d, harr, hki, k0, hdig, hexs⟩ := is.view view.1 (by rw [view.2]; omega)
        rw [view.2] at hdig
        obtain ⟨F, hF⟩ := harr
        obtain ⟨bs', ds, hebs, has, hlen, _, hblen, hdigs⟩ :=
          (arrays_bytes_right_at F depth).2.2 hbytes R (by rw [hself]; trivial) hm0 (by omega) (fun h1 => by omega) ⟨F, Nat.le_refl _, hF⟩
        cases hebs
        obtain ⟨idxN, hki_eq, hj_has⟩ : ∃ idxN : Nat, k = ((w * idxN : Nat) : Int) ∧ Has defs E j (.int idxN) := by
          unfold placed.at_ at hat
          rcases Bool.or_eq_true_iff.mp hat with hc | hm
          · split at hc
            · cases hjc : j.const with
              | none => simp [hjc] at hc
              | some c =>
                simp only [hjc, Option.any_some, beq_iff_eq] at hc
                cases (Is.num hki).1
                exact ⟨c, hc, Expr.const_has hjc⟩
            · cases hc
          · split at hm
            · rename_i op_s n_s i_s
              simp only [Bool.and_eq_true, beq_iff_eq] at hm
              obtain ⟨⟨rfl, rfl⟩, hs⟩ := hm
              obtain ⟨u1, u2, hu1', hu2', hbin⟩ := hki.bin
              cases (Is.num hu1').1
              obtain ⟨jv, rfl, hjv⟩ := number_right R fuel hs hu2'
              have hv : (w : Int) * jv = k := by
                simpa only [Ode.binop, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Ode.Val.int.injEq] using hbin
              have j0 : 0 ≤ jv := by
                rcases Int.lt_or_le jv 0 with neg | ok
                · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < w by omega) neg; omega
                · exact ok
              obtain ⟨jv, rfl⟩ := Int.eq_ofNat_of_zero_le j0
              exact ⟨jv, by rw [← hv]; rfl, hjv⟩
            · cases hm
        subst hki_eq
        rw [Int.toNat_natCast] at hdig
        have hbound := digits_length_lt (by omega) hdig
        have hlt : idxN < m := by
          have hmul : w * (idxN + 1) ≤ w * m := by rw [Nat.mul_succ]; omega
          have := Nat.le_of_mul_le_mul_left hmul (by omega)
          omega
        have hdig_eq := hdigs idxN (by omega)
        have hd_eq : d = (ds[idxN]'(by omega) : Int) := Option.some.inj (hdig.symm.trans hdig_eq)
        refine ⟨d, hexs, ?_⟩
        rw [hd_eq]
        exact has.index hj_has (by simp [element, hlen, hlt])
    · cases hidx

/-! ## Elements, one by one -/

/-- A list that is made one by one has a thing for each number from its first to before its last. -/
theorem Is.each {olds : List Def} {env : List (String × Ode.Val)} {x : String} {b lo hi : SExpr} {xs : List Ode.Val} (h : Is olds env (.each b x lo hi) (.list xs)) :
    ∃ L H : Int, Is olds env lo (.int L) ∧ Is olds env hi (.int H) ∧ xs.length = (H - L).toNat ∧ ∀ i (hi : i < xs.length), Is olds ((x, .int (L + i)) :: env) b xs[i] := by
  obtain ⟨f, hf⟩ := h
  cases f with | zero => simp [Ode.evalSpec] at hf | succ f =>
  simp only [Ode.evalSpec] at hf
  split at hf
  · rename_i L H hl hh
    obtain ⟨ys, hy, e⟩ := Option.map_eq_some_iff.mp hf
    cases e
    obtain ⟨len, get⟩ := Ode.evalEach_inv _ _ _ hy
    exact ⟨L, H, ⟨f, hl⟩, ⟨f, hh⟩, len, fun i hi => ⟨f, get i (by omega)⟩⟩
  · cases hf

/-- What is written as `w * i` is so many times what `i` is. -/
theorem Is.times {olds : List Def} {env : List (String × Ode.Val)} {w : Nat} {i : SExpr} {a n : Int} (h : Is olds env (.times w i) (.int a)) (hi : Is olds env i (.int n)) : a = w * n := by
  unfold SExpr.times at h
  split at h
  · rename_i e; cases eq_of_beq e; cases Ode.Value.unique h hi; omega
  · split at h
    · cases (Is.num h).1; cases (Is.num hi).1; rfl
    · obtain ⟨x, y, hx, hy, e⟩ := Is.bin h
      cases (Is.num hx).1; cases Ode.Value.unique hy hi
      simpa [Ode.binop] using e.symm

/-- **Where an `ensures` says what each element is, that is what stands in memory.** -/
theorem things_right {olds : List Def} {env : List (String × Ode.Val)} {w : Nat} {s : Ode.Ensure} {v : String} {b lo hi : SExpr} (h : things w s = some (v, b, lo, hi))
    {a : Int} {l : List Nat} (begins : Is olds env s.lo (.int a)) (a0 : 0 ≤ a) (value : Is olds env s.value (.list (l.map fun (n : Nat) => .int n)))
    {mem : Nat → Ode.Byte} {base : Nat} (there : ∀ k (h : k < l.length), (mem (base + a.toNat + k)).val = l[k]) :
    ∃ L H : Int, 0 ≤ L ∧ Is olds env lo (.int L) ∧ Is olds env hi (.int H) ∧
      ∀ j : Nat, L ≤ j → (j : Int) < H → (j + 1) * w ≤ a.toNat + l.length ∧ Is olds ((v, .int (j : Int)) :: env) b (.int (Ode.load mem (base + j * w) w : Nat)) := by
  unfold things at h
  obtain ⟨h, e⟩ := Option.filter_eq_some_iff.mp h
  have from_ {L : Int} (hl : Is olds env lo (.int L)) : a = w * L := Is.times (by rw [← eq_of_beq e]; exact begins) hl
  split at h
  · rename_i hv
    split at h <;> cases h
    rename_i one
    cases eq_of_beq one
    rw [hv] at value
    obtain ⟨L, H, hl, hh, len, all⟩ := Is.each value
    obtain rfl : L = a := by have := from_ hl; omega
    refine ⟨L, H, a0, hl, hh, fun j h1 h2 => ?_⟩
    have lt : j - L.toNat < l.length := by rw [List.length_map] at len; omega
    refine ⟨by omega, ?_⟩
    have := all (j - L.toNat) (by simpa using lt)
    rw [show L + ((j - L.toNat : Nat) : Int) = (j : Int) by omega, List.getElem_map, ← there _ lt, show base + L.toNat + (j - L.toNat) = base + j * 1 by omega] at this
    simpa [Ode.load] using this
  · rename_i hv
    split at h <;> cases h
    rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨rfl, rfl⟩ := c
    rw [hv] at value
    obtain ⟨vs, hvs, hb⟩ := (Ode.Value.own_iff (by decide) (by decide)).mp value
    obtain ⟨x, _, rfl, hx, hr⟩ := hvs.cons_inv
    obtain ⟨y, _, rfl, hy, hr⟩ := hr.cons_inv
    cases hr.nil_inv
    cases (Is.num hx).1
    cases y with
    | list xs =>
      simp only [Ode.builtin, Int.toNat_natCast] at hb
      split at hb
      · rename_i wide
        obtain ⟨bs, hbs, e1⟩ := Option.map_eq_some_iff.mp hb
        cases e1
        obtain ⟨ds, rfl, stands⟩ := Stands.of_ints hbs
        obtain ⟨L, H, hl, hh, len, all⟩ := Is.each hy
        have ea := from_ hl
        have pos : 0 < w := by simp [Ode.validWidth] at wide; omega
        have L0 : 0 ≤ L := by
          by_cases g : L < 0
          · have := Int.mul_neg_of_pos_of_neg (show (0 : Int) < w by omega) g; omega
          · omega
        obtain ⟨k, rfl⟩ : ∃ k : Nat, L = k := ⟨L.toNat, by omega⟩
        obtain rfl : a = ((w * k : Nat) : Int) := by rw [ea, Int.natCast_mul]
        refine ⟨k, H, L0, hl, hh, fun j h1 h2 => ?_⟩
        obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
        have lt : i < ds.length := by rw [List.length_map] at len; omega
        refine ⟨?_, ?_⟩
        · rw [stands.1, Int.toNat_natCast, ← Nat.mul_add, Nat.mul_comm]; exact Nat.mul_le_mul_left w (by omega)
        · have := all i (by simpa using lt)
          rw [List.getElem_map] at this
          have m := stands.load (base := base + w * k) (mem := mem) (fun k' h => there k' (by simpa using h)) i lt
          rw [show base + w * k + i * w = base + (k + i) * w by rw [Nat.add_mul, Nat.mul_comm w k, Nat.add_assoc]] at m
          rw [m, show ((k + i : Nat) : Int) = k + i by omega]; exact this
      · cases hb
    | _ => simp [Ode.builtin] at hb
  · cases h

section
variable {defs : List Definition} {K : Known} {E : Env} {olds : List Def} {env : List (String × Ode.Val)}

theorem equals_right (R : Related K defs E env) {fuel : Nat} : Right defs E olds env (equals defs olds fuel K) := by
  intro e s v h i
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact number_right R fuel h i
  · obtain ⟨g, hg, h⟩ := List.any_eq_true.mp h
    have hg := (R.given hg).2
    split at h
    · obtain ⟨u, w, hu, hw, e'⟩ := hg.op_inv (by decide) (by decide)
      have same : u = w := by simpa [Op.apply] using e'
      subst same
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨e1, h⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨n, rfl, hn⟩ := number_right R fuel h i
        cases hw.unique hn
        exact ⟨n, rfl, eq_of_beq e1 ▸ hu⟩
      · obtain ⟨e1, h⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨n, rfl, hn⟩ := number_right R fuel h i
        cases hu.unique hn
        exact ⟨n, rfl, eq_of_beq e1 ▸ hw⟩
    · cases h

theorem between_right (R : Related K defs E env) {fuel : Nat} {t : Expr} {lo hi : SExpr} {L H : Int} (h : between defs olds fuel K t lo hi = true) (hl : Is olds env lo (.int L)) (hh : Is olds env hi (.int H)) :
    ∃ j : Int, Has defs E t (.int j) ∧ L ≤ j ∧ j < H := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨g, hg, h2⟩ := List.any_eq_true.mp h2
  have hg := (R.given hg).2
  split at h2
  · obtain ⟨e, below⟩ := Bool.and_eq_true_iff.mp h2
    cases eq_of_beq e
    obtain ⟨n, e, hn⟩ := equals_right R below hh
    cases e
    obtain ⟨u, w, hu, hw, e⟩ := hg.op_inv (by decide) (by decide)
    cases hw.unique hn
    cases u with
    | int j =>
      have lt : j < H := by simpa [Op.apply] using e
      refine ⟨j, hu, ?_, lt⟩
      rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
      · obtain ⟨e, h1⟩ := Bool.and_eq_true_iff.mp h1
        cases eq_of_beq e
        cases (Is.num hl).1
        exact natural_right R h1 hu
      · obtain ⟨g, hg, h1⟩ := List.any_eq_true.mp h1
        have hg := (R.given hg).2
        split at h1
        · obtain ⟨e, above⟩ := Bool.and_eq_true_iff.mp h1
          cases eq_of_beq e
          obtain ⟨n, e, hn⟩ := equals_right R above hl
          cases e
          obtain ⟨u, w, hu', hw, e⟩ := hg.op_inv (by decide) (by decide)
          cases hu'.unique hn; cases hw.unique hu
          simpa [Op.apply] using e
        · cases h1
    | _ => simp [Op.apply] at e
  · cases h2

end

end Accord
