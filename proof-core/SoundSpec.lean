import SoundEvalW
/-!
# Why the verifier's yes is right, 5: the specification on symbols and the specification's values
-/
namespace Ode
open Arithmetic

/-! ## The value of an expression from the values of its parts -/

section
variable {defs : List Def} {env : List (String × Val)}

theorem Value.name {x : String} {v : Val} (h : env.lookup x = some v) : Value defs env (.name x) v := ⟨1, by simp [evalSpec, h]⟩

theorem Value.bin {op : String} {a b : SExpr} {x y z : Val} (ha : Value defs env a x) (hb : Value defs env b y)
    (hz : binop op x y = some z) : Value defs env (.bin op a b) z := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨f', hf'⟩ := hb
  refine ⟨max f f' + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono defs f hf _ (Nat.le_max_left _ _), evalSpec_mono defs f' hf' _ (Nat.le_max_right _ _)]
  exact hz

theorem Value.slice {a lo hi : SExpr} {l : List Nat} {i j : Int}
    (ha : Value defs env a (.bytes l)) (hlo : Value defs env lo (.int i)) (hhi : Value defs env hi (.int j))
    (h1 : 0 ≤ i) (h2 : i ≤ j) (h3 : j ≤ l.length) :
    Value defs env (.slice a lo hi) (.bytes ((l.drop i.toNat).take (j - i).toNat)) := by
  obtain ⟨f1, h1'⟩ := ha
  obtain ⟨f2, h2'⟩ := hlo
  obtain ⟨f3, h3'⟩ := hhi
  refine ⟨max f1 (max f2 f3) + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono defs f1 h1' _ (Nat.le_max_left ..),
      evalSpec_mono defs f2 h2' _ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)),
      evalSpec_mono defs f3 h3' _ (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))]
  simp [Val.bytes, h1, h2, h3, List.map_take, List.map_drop]

theorem Value.withx {a puts : SExpr} {l ps l' : List Val}
    (ha : Value defs env a (.list l)) (hp : Values defs env puts ps)
    (hput : putAll l ps = some l') : Value defs env (.withx a puts) (.list l') := by
  obtain ⟨f1, h1⟩ := ha
  obtain ⟨f2, h2⟩ := hp
  refine ⟨max f1 f2 + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono defs f1 h1 _ (Nat.le_max_left _ _), Values.at_least h2 (Nat.le_max_right _ _)]
  simp [hput]

theorem Value.item {a i : SExpr} {l : List Val} {k : Int} {x : Val} (ha : Value defs env a (.list l)) (hi : Value defs env i (.int k))
    (h0 : 0 ≤ k) (hx : l[k.toNat]? = some x) : Value defs env (.index a i) x := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨f', hf'⟩ := hi
  refine ⟨max f f' + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono defs f hf _ (Nat.le_max_left _ _), evalSpec_mono defs f' hf' _ (Nat.le_max_right _ _)]
  simp [h0, hx]

theorem Value.index {a i : SExpr} {l : List Nat} {k : Int} {b : Nat} (ha : Value defs env a (.bytes l)) (hi : Value defs env i (.int k))
    (h0 : 0 ≤ k) (hb : l[k.toNat]? = some b) : Value defs env (.index a i) (.int b) :=
  Value.item ha hi h0 (by simp [hb])

/-- Where the condition is true or false, an `if` has the values of the branch taken, and no others. -/
theorem Value.ifx {c a b : SExpr} {t : Bool} (hc : Value defs env c (.bool t)) (x : Val) :
    Value defs env (.ifx c a b) x ↔ Value defs env (if t then a else b) x := by
  obtain ⟨f, hf⟩ := hc
  constructor
  · rintro ⟨g, hg⟩
    cases g with
    | zero => simp [evalSpec] at hg
    | succ g =>
      simp only [evalSpec] at hg
      cases hcv : evalSpec defs g env c with
      | none => simp [hcv] at hg
      | some cv =>
        have : cv = .bool t := Value.unique ⟨g, hcv⟩ ⟨f, hf⟩
        subst this
        simp only [hcv] at hg
        cases t with
        | true => exact ⟨g, hg⟩
        | false => exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨max f g + 1, ?_⟩
    simp only [evalSpec]
    rw [evalSpec_mono defs f hf _ (Nat.le_max_left _ _)]
    cases t with
    | true => exact evalSpec_mono defs g hg _ (Nat.le_max_right _ _)
    | false => exact evalSpec_mono defs g hg _ (Nat.le_max_right _ _)

/-- A `let` has the values of its body with the bound name holding the value of the right-hand side, and no others. -/
theorem Value.letx_iff {x : String} {e rest : SExpr} {v : Val}
    (he : Value defs env e v) (z : Val) :
    Value defs env (.letx x e rest) z ↔ Value defs ((x, v) :: env) rest z := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalSpec] at hf
    | succ f =>
      simp only [evalSpec] at hf
      cases he' : evalSpec defs f env e with
      | none => simp [he'] at hf
      | some v' =>
        simp only [he'] at hf
        have hvv : v' = v := Value.unique ⟨f, he'⟩ he
        subst hvv
        exact ⟨f, hf⟩
  · rintro ⟨f2, hf2⟩
    obtain ⟨f1, hf1⟩ := he
    refine ⟨max f1 f2 + 1, ?_⟩
    simp only [evalSpec]
    rw [evalSpec_mono defs f1 hf1 _ (Nat.le_max_left _ _)]
    exact evalSpec_mono defs f2 hf2 _ (Nat.le_max_right _ _)

theorem Value.len_of {args : SExpr} {l : List Val} (h : Values defs env args [.list l]) : Value defs env (.call "len" args) (.int l.length) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp [evalSpec, hf]⟩

theorem Value.len {args : SExpr} {l : List Nat} (h : Values defs env args [.bytes l]) :
    Value defs env (.call "len" args) (.int l.length) := by
  have := Value.len_of h; rwa [List.length_map] at this

/-- A list written out has the values of its things. -/
theorem Value.items {items : SExpr} {vals : List Val} (h : Values defs env items vals) : Value defs env (.list items) (.list vals) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp [evalSpec, hf]⟩

/-- A use of a definition (not `len`) has the values of the definition's body, with the definition's names
standing for the values of the things it is used with, and no others. -/
theorem Value.call {f : String} {args : SExpr} {vs : List Val} {d : Def} (hf : (f == "len") = false) (ho : own.contains f = false)
    (hd : findDef defs f = some d) (hp : (d.params.length == vs.length) = true) (h : Values defs env args vs) (x : Val) :
    Value defs env (.call f args) x ↔ Value defs (d.params.zip vs) d.body x := by
  constructor
  · rintro ⟨g, hg⟩
    cases g with
    | zero => simp [evalSpec] at hg
    | succ g =>
      simp only [evalSpec] at hg
      cases hl : evalList (evalSpec defs g env) args with
      | none => simp [hl] at hg
      | some vs' =>
        have : vs' = vs := Values.unique ⟨g, hl⟩ h
        subst this
        simp only [hl, hf, ho, hd, hp, if_true] at hg
        exact ⟨g, by simpa using hg⟩
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h
    refine ⟨max k g + 1, ?_⟩
    simp only [evalSpec]
    rw [Values.at_least hk (Nat.le_max_left _ _)]
    simp only [hf, ho, hd, hp, if_true]
    simpa using evalSpec_mono defs g hg _ (Nat.le_max_right _ _)

end

/-! ## The specification on symbols -/

theorem lookup_semEnv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (x : String) : ∀ (env : List (String × SVal)),
    (semEnv ctx s0 ρ env).lookup x = (env.lookup x).map (semv ctx s0 ρ)
  | [] => rfl
  | (n, v) :: rest => by
    have ih := lookup_semEnv ctx s0 ρ x rest
    simp only [semEnv, List.map, List.lookup] at ih ⊢
    cases h : x == n with
    | true => rfl
    | false => exact ih

/-- What a result on symbols says of the expression it is the result of. -/
def SRes.sem (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (env : List (String × Val)) (e : SExpr) : SRes → Prop
  | .val v => Value ctx.defs env e (semv ctx s0 ρ v)
  | .tail c hi => (∀ x, Value ctx.defs env e x ↔ CallValue ctx s0 ρ c x) ∧
                  (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ c (.int n))
  | .list vs => Values ctx.defs env e (vs.map (semv ctx s0 ρ))
  | .bit r => 0 ≤ ev ρ r ∧ ev ρ r ≤ 1 ∧ Value ctx.defs env e (.bool (decide (ev ρ r = 1)))

def SRes.bounded (n : Nat) : SRes → Prop
  | .val v => v.bounded n
  | .tail c _ => c.bounded n
  | .list vs => ∀ v ∈ vs, v.bounded n
  | .bit r => Ode.bounded n r

def SRes.valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SRes → Prop
  | .val v => v.valid ctx s0 ρ
  | .tail c _ => c.valid ctx s0 ρ
  | .list vs => ∀ v ∈ vs, v.valid ctx s0 ρ
  | .bit _ => True

def SFact.valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SFact → Prop
  | .same a b => a.valid ctx s0 ρ ∧ b.valid ctx s0 ρ
  | .value c _ => c.valid ctx s0 ρ
  | .neq _ => True
  | .definedNat c _ => c.valid ctx s0 ρ
  | .word c _ => c.valid ctx s0 ρ

theorem SRes.valid_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {res : SRes}
    (hb : res.bounded n) (a : Agree n ρ ρ') (hv : res.valid ctx s0 ρ) : res.valid ctx s0 ρ' := by
  cases res with
  | val v => exact (SVal.valid_agree hb a).mp hv
  | tail c _ => exact (SCall.valid_agree hb a).mp hv
  | list vs => exact fun v m => (SVal.valid_agree (hb v m) a).mp (hv v m)
  | bit _ => trivial

theorem SFact.valid_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {f : SFact}
    (hb : f.bounded n) (a : Agree n ρ ρ') (hv : f.valid ctx s0 ρ) : f.valid ctx s0 ρ' := by
  cases f with
  | same ca cb => exact ⟨(SCall.valid_agree hb.1 a).mp hv.1, (SCall.valid_agree hb.2 a).mp hv.2⟩
  | value c _ | word c _ => exact (SCall.valid_agree hb.1 a).mp hv
  | neq _ => trivial
  | definedNat c _ => exact (SCall.valid_agree hb a).mp hv

theorem SRes.bounded_mono {n m : Nat} {res : SRes} (h : n ≤ m) (hb : res.bounded n) : res.bounded m := by
  cases res with
  | val v => exact SVal.bounded_mono h hb
  | tail c _ => exact SCall.bounded_mono h hb
  | list vs => exact fun v mem => SVal.bounded_mono h (hb v mem)
  | bit r => exact Ode.bounded_mono h hb

theorem SRes.sem_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {env : List (String × SVal)} {e : SExpr} {res : SRes}
    (h : res.sem ctx s0 ρ (semEnv ctx s0 ρ env) e) (hb : res.bounded n) (he : EnvB n env) (a : Agree n ρ ρ') :
    res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e := by
  rw [← semEnv_agree he a]
  cases res with
  | val v => simp only [SRes.sem] at h ⊢; rw [← semv_agree hb a]; exact h
  | tail c hi =>
    refine ⟨fun x => by rw [← CallValue_agree hb a x]; exact h.1 x, fun b hb' => ?_⟩
    obtain ⟨m, hmlt, hcv⟩ := h.2 b hb'
    exact ⟨m, hmlt, (CallValue_agree hb a _).mp hcv⟩
  | list vs =>
    simp only [SRes.sem] at h ⊢
    rw [← List.map_congr_left (fun v m => semv_agree (hb v m) a)]; exact h
  | bit r =>
    simp only [SRes.sem] at h ⊢
    rw [← ev_agree hb a]; exact h

def Cmp.isLt : Cmp → Bool | .lt => true | _ => false
def Cmp.isGt : Cmp → Bool | .gt => true | _ => false

theorem cmp_facts {ρ : Nat → Int} {x y : Row} {c : Cmp}
    (cs : (c = .lt → ev ρ x < ev ρ y) ∧ (c = .eq → ev ρ x = ev ρ y) ∧ (c = .gt → ev ρ y < ev ρ x)) :
    (ev ρ x == ev ρ y) = c.isEq ∧ (ev ρ x != ev ρ y) = (!c.isEq) ∧ decide (ev ρ x < ev ρ y) = c.isLt ∧
    decide (ev ρ x ≤ ev ρ y) = (!c.isGt) ∧ decide (ev ρ y < ev ρ x) = c.isGt ∧ decide (ev ρ y ≤ ev ρ x) = (!c.isLt) := by
  obtain ⟨h1, h2, h3⟩ := cs
  cases c with
  | lt => have := h1 rfl; simp [Cmp.isEq, Cmp.isLt, Cmp.isGt]; omega
  | eq => have := h2 rfl; simp [Cmp.isEq, Cmp.isLt, Cmp.isGt]; omega
  | gt => have := h3 rfl; simp [Cmp.isEq, Cmp.isLt, Cmp.isGt]; omega

theorem hasNeq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List SFact} {a b : Row}
    (h : hasNeq facts a b = true) (hf : ∀ f ∈ facts, f.holds ctx s0 ρ) : ev ρ a ≠ ev ρ b := by
  unfold hasNeq at h
  obtain ⟨f, mf, hf'⟩ := List.any_eq_true.mp h
  cases f with
  | same _ _ | value _ _ | definedNat _ _ | word _ _ => simp at hf'
  | neq r =>
    have hne : ev ρ r ≠ 0 := hf _ mf
    simp only [Bool.or_eq_true] at hf'
    rcases hf' with h1 | h2
    · rw [Lin.same_iff.mp h1] at hne
      have hne' : ev ρ (Lin.sub a b) ≠ 0 := fun h0 => hne ((primNeqRow_ev_eq_zero_iff _ ρ).mpr h0)
      rw [ev_sub] at hne'; omega
    · rw [Lin.same_iff.mp h2] at hne
      have hne' : ev ρ (Lin.sub b a) ≠ 0 := fun h0 => hne ((primNeqRow_ev_eq_zero_iff _ ρ).mpr h0)
      rw [ev_sub] at hne'; omega

theorem isBit_sound {facts : List Row} {x : Row} {ρ : Nat → Int}
    (h : isBit facts x = true) (hf : ∀ g ∈ facts, g.holds ρ) : 0 ≤ ev ρ x ∧ ev ρ x ≤ 1 := by
  unfold isBit at h
  simp only [Bool.and_eq_true] at h
  have h1 := plain_sound h.1 ρ hf
  have h2 := plain_sound h.2 ρ hf
  simp only [ev_sub, ev_const] at h2
  omega

theorem bitCmp_sound {facts : List Row} {op : String} {x y r : Row} {ρ : Nat → Int} {n : Nat}
    (h : bitCmp facts op x y = some r) (hf : ∀ g ∈ facts, g.holds ρ)
    (hx : bounded n x) (hy : bounded n y) (hop : op = "==" ∨ op = "!=") :
    bounded n r ∧ 0 ≤ ev ρ r ∧ ev ρ r ≤ 1 ∧
      binop op (.int (ev ρ x)) (.int (ev ρ y)) = some (.bool (decide (ev ρ r = 1))) := by
  have check_sound : ∀ {a b : Row} {k : Int},
      (if (constOf facts a == none && isBit facts a) = true then
        if ((op == "==" && k == 1) || (op == "!=" && k == 0)) = true then some a
        else if ((op == "==" && k == 0) || (op == "!=" && k == 1)) = true then some (Lin.sub (Lin.const 1) a)
        else none
      else none) = some r →
      bounded n a → ev ρ b = k →
      bounded n r ∧ 0 ≤ ev ρ r ∧ ev ρ r ≤ 1 ∧
        binop op (.int (ev ρ a)) (.int (ev ρ b)) = some (.bool (decide (ev ρ r = 1))) := by
    intro a b k hc ba eb
    split at hc
    next hbit =>
      simp only [Bool.and_eq_true] at hbit
      obtain ⟨ha0, ha1⟩ := isBit_sound hbit.2 hf
      split at hc
      next hpos =>
        injection hc with hr; subst hr
        refine ⟨ba, ha0, ha1, ?_⟩
        have ha01 : ev ρ a = 0 ∨ ev ρ a = 1 := by omega
        rcases hop with rfl | rfl <;> simp at hpos <;> subst hpos <;>
          rcases ha01 with ha | ha <;> simp [binop, eb, ha]
      next =>
        split at hc
        next hneg =>
          injection hc with hr; subst hr
          refine ⟨bounded_sub (bounded_const _ _) ba, ?_, ?_, ?_⟩
          · rw [ev_sub, ev_const]; omega
          · rw [ev_sub, ev_const]; omega
          · rw [ev_sub, ev_const]
            have ha01 : ev ρ a = 0 ∨ ev ρ a = 1 := by omega
            rcases hop with rfl | rfl <;> simp at hneg <;> subst hneg <;>
              rcases ha01 with ha | ha <;> simp [binop, eb, ha]
        next => cases hc
    next => cases hc
  unfold bitCmp at h
  cases hcy : Lin.isConst y with
  | some k =>
    simp only [hcy] at h
    exact check_sound h hx (ev_isConst hcy)
  | none =>
    simp only [hcy] at h
    cases hcx : Lin.isConst x with
    | some k =>
      simp only [hcx] at h
      obtain ⟨br, hr0, hr1, hb⟩ := check_sound h hy (ev_isConst hcx)
      refine ⟨br, hr0, hr1, ?_⟩
      have hxy : (ev ρ x == ev ρ y) = (ev ρ y == ev ρ x) := by
        by_cases he : ev ρ x = ev ρ y
        · rw [he]
        · have he' : ev ρ y ≠ ev ρ x := Ne.symm he
          simp [beq_false_of_ne he, beq_false_of_ne he']
      have hne : (ev ρ x != ev ρ y) = (ev ρ y != ev ρ x) := by
        simp only [bne, hxy]
      rcases hop with rfl | rfl <;> simp only [binop, hxy, hne] at hb ⊢ <;> exact hb
    | none => simp only [hcx] at h; cases h

theorem withMeta_ok {ctx : Ctx} {s : Sym} {m : V α} {st : Items} {r : α × Items}
    (h : withMeta ctx s m st = .ok r) : m st = .ok r := by
  unfold withMeta at h
  cases hm : m st with
  | ok v => rw [hm] at h; exact h
  | error e => rw [hm] at h; cases h

theorem sbin_sound (ctx : Ctx) (s0 : State) {op : String} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {n : Nat}
    (h : sbin op s x y items = .ok ((res, s'), rest)) (hf : ∀ g ∈ s.facts, g.holds ρ)
    (hs : ∀ f ∈ s.spec, f.holds ctx s0 ρ) (hx : bounded n x) (hy : bounded n y) :
    s' = s ∧ res.bounded n ∧
      ((∃ v, res = .val v ∧ binop op (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ v)) ∨
       (∃ r, res = .bit r ∧ 0 ≤ ev ρ r ∧ ev ρ r ≤ 1 ∧
         binop op (.int (ev ρ x)) (.int (ev ρ y)) = some (.bool (decide (ev ρ r = 1))))) := by
  unfold sbin at h
  split at h
  next h1 =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with e1 e2
    subst e1 e2
    exact ⟨rfl, bounded_add hx hy, Or.inl ⟨_, rfl, by simp [binop, h1, semv]⟩⟩
  next h1 =>
    split at h
    next h2 =>
      obtain ⟨_, r1, g1, h⟩ := V.bind_ok h
      have g := entail_sound g1 ρ hf
      rw [ev_sub] at g
      have := V.pure_ok h
      injection this with hp _
      injection hp with e1 e2
      subst e1 e2
      refine ⟨rfl, bounded_sub hx hy, Or.inl ⟨_, rfl, ?_⟩⟩
      simp only [binop, h1, h2, semv, Bool.false_eq_true, if_false, if_true, ev_sub]
      rw [if_pos (by omega)]
    next h2 =>
      split at h
      next h3 =>
        cases hcx : Lin.isConst x with
        | some k =>
          simp only [hcx] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with e1 e2
          subst e1 e2
          exact ⟨rfl, bounded_scale _ hy, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, semv, ev_isConst hcx]⟩⟩
        | none =>
          cases hcy : Lin.isConst y with
          | some k =>
            simp only [hcx, hcy] at h
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            subst e1 e2
            exact ⟨rfl, bounded_scale _ hx, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, semv, ev_isConst hcy, Int.mul_comm]⟩⟩
          | none => simp only [hcx, hcy] at h; exact (refuse_ok h).elim
      next h3 =>
        split at h
        next h4 =>
          split at h
          next hneq =>
            have hne := hasNeq_sound hneq hs
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            subst e1 e2
            exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, semv, hne]⟩⟩
          next =>
            cases hbc : bitCmp s.facts "==" x y with
            | some r =>
              simp only [hbc] at h
              have := V.pure_ok h
              injection this with hp _
              injection hp with e1 e2
              subst e1 e2
              have hop : op = "==" := by simpa using h4
              obtain ⟨br, hr0, hr1, hb⟩ := bitCmp_sound hbc hf hx hy (Or.inl rfl)
              exact ⟨rfl, br, Or.inr ⟨r, rfl, hr0, hr1, by rw [hop]; exact hb⟩⟩
            | none =>
              simp only [hbc] at h
              obtain ⟨c, r1, e1, h⟩ := V.bind_ok h
              obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cmp_facts (compare_sound e1 ρ hf)
              have := V.pure_ok h
              injection this with hp _
              injection hp with e1 e2
              subst e1 e2
              exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, semv, ← c1]⟩⟩
        next h4 =>
          split at h
          next h5 =>
            split at h
            next hneq =>
              have hne := hasNeq_sound hneq hs
              have := V.pure_ok h
              injection this with hp _
              injection hp with e1 e2
              subst e1 e2
              exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, h5, semv, hne]⟩⟩
            next =>
              cases hbc : bitCmp s.facts "!=" x y with
              | some r =>
                simp only [hbc] at h
                have := V.pure_ok h
                injection this with hp _
                injection hp with e1 e2
                subst e1 e2
                have hop : op = "!=" := by simpa using h5
                obtain ⟨br, hr0, hr1, hb⟩ := bitCmp_sound hbc hf hx hy (Or.inr rfl)
                exact ⟨rfl, br, Or.inr ⟨r, rfl, hr0, hr1, by rw [hop]; exact hb⟩⟩
              | none =>
                simp only [hbc] at h
                obtain ⟨c, r1, e1, h⟩ := V.bind_ok h
                obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cmp_facts (compare_sound e1 ρ hf)
                have := V.pure_ok h
                injection this with hp _
                injection hp with e1 e2
                subst e1 e2
                exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, h5, semv, ← c2]⟩⟩
          next h5 =>
            split at h
            next h6 =>
              obtain ⟨t, r1, e1, h⟩ := V.bind_ok h
              have ht := isBelow_sound e1 ρ hf
              have := V.pure_ok h
              injection this with hp _
              injection hp with e1 e2
              subst e1 e2
              exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, h5, h6, semv, ht]⟩⟩
            next h6 =>
              split at h
              next h7 =>
                obtain ⟨t, r1, e1, h⟩ := V.bind_ok h
                have ht := isBelow_sound e1 ρ hf
                have := V.pure_ok h
                injection this with hp _
                injection hp with e1 e2
                subst e1 e2
                have hd : decide (ev ρ x ≤ ev ρ y) = !decide (ev ρ y < ev ρ x) := by
                  by_cases hc : ev ρ y < ev ρ x <;> simp [hc] <;> omega
                exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, h5, h6, h7, semv, ht, hd]⟩⟩
              next h7 =>
                split at h
                next h8 =>
                  obtain ⟨t, r1, e1, h⟩ := V.bind_ok h
                  have ht := isBelow_sound e1 ρ hf
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with e1 e2
                  subst e1 e2
                  exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, h5, h6, h7, h8, semv, ht]⟩⟩
                next h8 =>
                  split at h
                  next h9 =>
                    obtain ⟨t, r1, e1, h⟩ := V.bind_ok h
                    have ht := isBelow_sound e1 ρ hf
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with e1 e2
                    subst e1 e2
                    have hd : decide (ev ρ y ≤ ev ρ x) = !decide (ev ρ x < ev ρ y) := by
                      by_cases hc : ev ρ x < ev ρ y <;> simp [hc] <;> omega
                    exact ⟨rfl, trivial, Or.inl ⟨_, rfl, by simp [binop, h1, h2, h3, h4, h5, h6, h7, h8, h9, semv, ht, hd]⟩⟩
                  next => exact (refuse_ok h).elim

theorem range_map_drop_take {α : Type} (f : Nat → α) (n i d : Nat) (h : i + d ≤ n) :
    (((List.range n).map f).drop i).take d = (List.range d).map (fun k => f (i + k)) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < d
  · simp [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_map,
      List.getElem?_range hk, List.getElem?_range (show i + k < n by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem runBytes_slice (s0 : State) (base : Nat) (len : RegionLen) (i d : Nat) (h : i + d ≤ len.val s0) :
    ((runBytes s0 base len).drop i).take d = sliceBytes s0.mem (s0.reg base) i d := by
  unfold runBytes sliceBytes
  rw [range_map_drop_take _ _ _ _ h]
  apply List.map_congr_left
  intro k _; simp only [Nat.add_assoc]

theorem sliceBytes_slice (mem : Nat → Byte) (base off len i d : Nat) (h : i + d ≤ len) :
    ((sliceBytes mem base off len).drop i).take d = sliceBytes mem base (off + i) d := by
  unfold sliceBytes
  rw [range_map_drop_take _ _ _ _ h]
  apply List.map_congr_left
  intro k _; simp only [Nat.add_assoc]

theorem runBytes_eq_sliceBytes (s0 : State) (base : Nat) (len : RegionLen) :
    runBytes s0 base len = sliceBytes s0.mem (s0.reg base) 0 (len.val s0) := by
  unfold runBytes sliceBytes
  apply List.map_congr_left
  intro k _; simp only [Nat.add_zero]

theorem constDefNum_spec {d : Def} {vs : List SVal} {n : Int} (h : constDefNum d vs = some n) :
    d.params = [] ∧ vs = [] ∧ d.body = .num n ∧ 0 ≤ n := by
  cases d with
  | mk nm ps bd =>
    unfold constDefNum at h
    cases ps with
    | cons _ _ => simp at h
    | nil =>
      cases vs with
      | cons _ _ => simp at h
      | nil =>
        cases bd with
        | num m =>
          simp only at h
          split at h
          · injection h with h; subst h; exact ⟨rfl, rfl, rfl, ‹_›⟩
          · cases h
        | name _ | bin _ _ _ | ifx _ _ _ | index _ _ | call _ _ | list _ | nil | cons _ _ | letx _ _ _
        | each _ _ _ _ | slice _ _ _ | withx _ _ =>
          simp at h

theorem leReadExpr_sound {defs : List Def} {b o : String} (hne : b ≠ o) {bs : List Nat} {off w : Nat}
    (k : Nat) (hbs : ∀ j ≤ k, bs[off + j]? = some ((w / 256 ^ j) % 256)) :
    Value defs [(b, .bytes bs), (o, .int off)] (leReadExpr b o k) (.int (w % 256 ^ (k + 1) : Nat)) := by
  have hb : Value defs [(b, .bytes bs), (o, .int off)] (.name b) (.bytes bs) :=
    Value.name (by simp [List.lookup])
  have ho : Value defs [(b, .bytes bs), (o, .int off)] (.name o) (.int off) :=
    Value.name (by simp [List.lookup, beq_false_of_ne hne.symm])
  induction k with
  | zero =>
    exact Value.index hb ho (Int.natCast_nonneg _) (by simpa only [Int.toNat_natCast, Nat.add_zero,
      Nat.pow_zero, Nat.div_one, Nat.pow_one] using hbs 0 (Nat.le_refl _))
  | succ k ih =>
    have hi : Value defs [(b, .bytes bs), (o, .int off)] (.bin "+" (.name o) (.num (k+1 : Nat)))
        (.int (off + (k+1) : Nat)) := Value.bin ho (Value.num (Int.natCast_nonneg _)) (by simp [binop])
    have hj := Value.index hb hi (Int.natCast_nonneg _) (b := w / 256 ^ (k+1) % 256)
      (by rw [Int.toNat_natCast]; exact hbs _ (Nat.le_refl _))
    rw [leReadExpr, Nat.pow_succ 256 (k+1), Nat.mod_mul]
    refine Value.bin (ih (fun j hj => hbs j (Nat.le_succ_of_le hj)))
      (Value.bin (Value.num (Int.natCast_nonneg _)) hj (z := .int (256 ^ (k+1) * (w / 256 ^ (k+1) % 256) : Nat))
        (by simp only [binop, Int.natCast_mul]; rfl)) (by simp only [binop, Int.natCast_add]; rfl)

theorem scall_sound {ctx : Ctx} {s0 : State} {f : String} {vs : List SVal} {s s' : Sym} {res : SRes} {items rest : Items}
    {ρ : Nat → Int} {st : State} (h : scall ctx f vs s items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (ho : own.contains f = false)
    (hb : ∀ v ∈ vs, v.bounded s.nvars) (hv : ∀ v ∈ vs, v.valid ctx s0 ρ) (env : List (String × Val)) (args : SExpr)
    (ha : Values ctx.defs env args (vs.map (semv ctx s0 ρ))) :
    s' = s ∧ res.sem ctx s0 ρ env (.call f args) ∧ res.bounded s.nvars ∧ res.valid ctx s0 ρ := by
  unfold scall at h
  split at h
  next hlen =>
    have fl : f = "len" := by simpa using hlen
    subst fl
    cases vs with
    | nil => exact (refuse_ok h).elim
    | cons v more =>
      cases more with
      | cons _ _ => cases v <;> exact (refuse_ok h).elim
      | nil =>
        cases v with
        | lin _ | bool _ | word _ | counter _ | words _ => exact (refuse_ok h).elim
        | items l =>
          have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; subst e1 e2
          refine ⟨rfl, ?_, bounded_const _ _, trivial⟩
          simp only [List.map, semv] at ha
          have := Value.len_of ha
          rw [semvList_eq, List.length_map] at this
          simpa only [SRes.sem, semv, ev_const] using this
        | made ns as x b n eb =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with e1 e2
          subst e1 e2
          obtain ⟨bs, hblen, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.made ns as x b n eb) = some (n * eb) from rfl) (hv _ (List.mem_cons_self ..))
          refine ⟨rfl, ?_, bounded_const _ _, trivial⟩
          simp only [List.map, hsem] at ha
          have hlenV := Value.len ha
          simp only [SRes.sem, semv, ev_const, hblen] at hlenV ⊢
          exact hlenV
        | region r =>
          simp only at h
          cases hreg : ctx.contract.regions[r]? with
          | none => simp only [hreg] at h; exact (refuse_ok h).elim
          | some bl =>
            obtain ⟨base, len⟩ := bl
            simp only [hreg] at h
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            subst e1 e2
            have hlt := (regions_lt (List.mem_of_getElem? hreg)).2
            have hbd : bounded s'.nvars len.row := by
              cases len with
              | reg lr => exact bounded_var (Nat.lt_of_lt_of_le (hlt lr rfl) wf.regs)
              | const n => exact bounded_const _ _
            refine ⟨rfl, ?_, hbd, trivial⟩
            simp only [List.map, semv, hreg] at ha
            have := Value.len ha
            simp only [SRes.sem, semv, RegionLen.ev_row H.entry len hlt]
            simpa [runBytes] using this
        | slice r off slen =>
          simp only at h
          cases hreg : ctx.contract.regions[r]? with
          | none => simp only [hreg] at h; exact (refuse_ok h).elim
          | some bl =>
            obtain ⟨base, _⟩ := bl
            simp only [hreg] at h
            obtain ⟨_, _, e1, h⟩ := V.bind_ok h
            have := V.pure_ok h
            injection this with hp _
            injection hp with e2 e3
            have hge := entail_sound e1 ρ H.facts
            have hbd : bounded s.nvars slen := (hb (.slice r off slen) (List.mem_cons_self ..)).2
            subst e2 e3
            refine ⟨rfl, ?_, hbd, trivial⟩
            simp only [List.map, semv, hreg] at ha
            have hlenV := Value.len ha
            simp only [SRes.sem, semv, sliceBytes, List.length_map, List.length_range, Int.toNat_of_nonneg hge] at hlenV ⊢
            exact hlenV
        | inRun w =>
          simp only at h
          cases ho : ctx.contract.outs[w]? with
          | none => simp only [ho] at h; exact (refuse_ok h).elim
          | some rn =>
            rcases rn with ⟨nm, base, n⟩
            simp only [ho] at h
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            subst e1 e2
            refine ⟨rfl, ?_, bounded_const _ _, trivial⟩
            simp only [List.map, semv, ho] at ha
            have hlenV := Value.len ha
            simp only [SRes.sem, semv, ev_const, List.length_map, List.length_range] at hlenV ⊢
            exact hlenV
        | put base pv vv =>
          simp only at h
          cases hml : mutValLen ctx base with
          | none => simp only [hml] at h; exact (refuse_ok h).elim
          | some n =>
            simp only [hml] at h
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            subst e1 e2
            have hv0 : SVal.valid ctx s0 ρ (.put base pv vv) := hv (.put base pv vv) (List.mem_cons_self ..)
            obtain ⟨bs, hblen, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.put base pv vv) = some n from hml) hv0
            refine ⟨rfl, ?_, bounded_const _ _, trivial⟩
            simp only [List.map, hsem] at ha
            have hlenV := Value.len ha
            simp only [SRes.sem, semv, ev_const, hblen] at hlenV ⊢
            exact hlenV
        | mutCall len fn args =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with e1 e2
          subst e1 e2
          have hv0 : SVal.valid ctx s0 ρ (.mutCall len fn args) := hv (.mutCall len fn args) (List.mem_cons_self ..)
          obtain ⟨bs, hblen, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.mutCall len fn args) = some len from rfl) hv0
          refine ⟨rfl, ?_, bounded_const _ _, trivial⟩
          simp only [List.map, hsem] at ha
          have hlenV := Value.len ha
          simp only [SRes.sem, semv, ev_const, hblen] at hlenV ⊢
          exact hlenV
  next hlen =>
      cases hd : findDef ctx.defs f with
      | none => simp only [hd] at h; exact (refuse_ok h).elim
      | some d =>
        simp only [hd] at h
        cases hc : constDefNum d vs with
        | some n =>
          simp only [hc] at h
          have := V.pure_ok h
          injection this with hp' _
          injection hp' with e1 e2
          subst e1 e2
          obtain ⟨hdp, hvs, hdb, hn⟩ := constDefNum_spec hc
          subst hvs
          refine ⟨rfl, ?_, bounded_const _ _, trivial⟩
          simp only [SRes.sem, semv, ev_const]
          exact (Value.call (by simpa using hlen) (by simpa using ho) hd (by simp [hdp]) ha (.int n)).mpr
            (by rw [hdb]; exact Value.num hn)
        | none =>
          simp only [hc] at h
          have hplain : ∀ (h0 : (if d.params.length == vs.length then pure (.tail ⟨f, vs⟩ none, s)
              else refuse s!"{f} takes another number of things") items = .ok ((res, s'), rest)),
              s' = s ∧ res.sem ctx s0 ρ env (.call f args) ∧ res.bounded s.nvars ∧ res.valid ctx s0 ρ := by
            intro h0
            split at h0
            next hp =>
              have := V.pure_ok h0
              injection this with hp' _
              injection hp' with e1 e2
              subst e1 e2
              refine ⟨rfl, ?_, hb, hv⟩
              refine ⟨fun x => ?_, fun _ h => by cases h⟩
              simp only [CallValue, hd]
              exact Value.call (by simpa using hlen) (by simpa using ho) hd (by simpa using hp) ha x
            next => exact (refuse_ok h0).elim
          exact hplain h

theorem ifx_finish {r res : SRes} {s2 s' : Sym} {r2 rest : Items}
    (h : (match r with
          | .list _ => refuse "a list of things where a value is expected"
          | _ => pure (r, s2) : V (SRes × Sym)) r2 = .ok ((res, s'), rest)) :
    r = res ∧ s2 = s' ∧ ∀ vs, r ≠ .list vs := by
  cases r with
  | list _ => exact (refuse_ok h).elim
  | val v =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with e1 e2
    exact ⟨e1.symm, e2.symm, fun vs h => by cases h⟩
  | tail c _ =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with e1 e2
    exact ⟨e1.symm, e2.symm, fun vs h => by cases h⟩
  | bit r =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with e1 e2
    exact ⟨e1.symm, e2.symm, fun vs h => by cases h⟩

/-- Two uses of definitions have the same values. -/
def Eqv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (a b : SCall) : Prop := ∀ x, CallValue ctx s0 ρ a x ↔ CallValue ctx s0 ρ b x

theorem mem_insert {c x : SCall} {l : List SCall} (h : c ∈ insert x l) : c ∈ l ∨ c = x := by
  unfold insert at h
  split at h
  · exact Or.inl h
  · simpa using h

theorem reachStep_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (a : SCall) {f : SFact} {seen : List SCall}
    (hf : f.holds ctx s0 ρ) (hs : ∀ c ∈ seen, Eqv ctx s0 ρ a c) : ∀ c ∈ reachStep seen f, Eqv ctx s0 ρ a c := by
  cases f with
  | value _ _ | neq _ | definedNat _ _ | word _ _ => exact hs
  | same x y =>
    intro c m
    simp only [reachStep] at m
    split at m
    next hx =>
      rcases mem_insert m with m | rfl
      · exact hs c m
      · have := hs x (by simpa using hx)
        exact fun v => (this v).trans (hf.2.2 v)
    next =>
      split at m
      next hy =>
        rcases mem_insert m with m | rfl
        · exact hs c m
        · have := hs y (by simpa using hy)
          exact fun v => (this v).trans (hf.2.2 v).symm
      next => exact hs c m

theorem foldl_reach {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (a : SCall) : ∀ (facts : List SFact) (seen : List SCall),
    (∀ f ∈ facts, f.holds ctx s0 ρ) → (∀ c ∈ seen, Eqv ctx s0 ρ a c) → ∀ c ∈ facts.foldl reachStep seen, Eqv ctx s0 ρ a c
  | [], _, _, hs => hs
  | f :: more, seen, hf, hs =>
    foldl_reach a more (reachStep seen f) (fun g m => hf g (List.mem_cons_of_mem _ m))
      (reachStep_sound a (hf f (List.mem_cons_self ..)) hs)

theorem reach_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (a : SCall) (facts : List SFact) (hf : ∀ f ∈ facts, f.holds ctx s0 ρ) :
    ∀ (fuel : Nat) (seen : List SCall), (∀ c ∈ seen, Eqv ctx s0 ρ a c) → ∀ c ∈ reach facts fuel seen, Eqv ctx s0 ρ a c
  | 0, _, hs => hs
  | fuel + 1, seen, hs => fun c hc => by
    simp only [reach] at hc
    split at hc
    · exact hs c hc
    · exact reach_sound a facts hf fuel _ (foldl_reach a facts seen hf hs) c hc

theorem reachStep_inv {P : SCall → Prop} {f : SFact} {seen : List SCall}
    (hf : ∀ a b, f = .same a b → P a ∧ P b) (hs : ∀ c ∈ seen, P c) : ∀ c ∈ reachStep seen f, P c := by
  cases f with
  | value _ _ | neq _ | definedNat _ _ | word _ _ => exact hs
  | same x y =>
    intro c m
    simp only [reachStep] at m
    split at m
    · rcases mem_insert m with m | rfl
      · exact hs c m
      · exact (hf x c rfl).2
    · split at m
      · rcases mem_insert m with m | rfl
        · exact hs c m
        · exact (hf c y rfl).1
      · exact hs c m

theorem foldl_reach_inv {P : SCall → Prop} : ∀ (facts : List SFact) (seen : List SCall),
    (∀ a b, SFact.same a b ∈ facts → P a ∧ P b) → (∀ c ∈ seen, P c) → ∀ c ∈ facts.foldl reachStep seen, P c
  | [], _, _, hs => hs
  | f :: more, seen, hf, hs =>
    foldl_reach_inv more (reachStep seen f) (fun a b m => hf a b (List.mem_cons_of_mem _ m))
      (reachStep_inv (fun a b e => hf a b (e ▸ List.mem_cons_self ..)) hs)

theorem reach_inv {P : SCall → Prop} (facts : List SFact)
    (hf : ∀ a b, SFact.same a b ∈ facts → P a ∧ P b) :
    ∀ (fuel : Nat) (seen : List SCall), (∀ c ∈ seen, P c) → ∀ c ∈ reach facts fuel seen, P c
  | 0, _, hs => hs
  | fuel + 1, seen, hs => fun c hc => by
    simp only [reach] at hc
    split at hc
    · exact hs c hc
    · exact reach_inv facts hf fuel _ (foldl_reach_inv facts seen hf hs) c hc

/-- A remainder: what `Sym.quotRem` gives is the remainder there is. -/
theorem smod_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : smod s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop "%" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  cases hm : Lin.isConst y with
  | none => simp only [smod, sdivMod, hm] at h; exact (refuse_ok h).elim
  | some m =>
    simp only [smod, sdivMod, hm, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next pos =>
      have ym : ev ρ y = m := ev_isConst hm
      cases hxk : Lin.isConst x with
      | some k =>
        simp only [hxk] at h
        split at h
        next hk0 =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have xk : ev ρ x = k := ev_isConst hxk
          refine ⟨ρ, Carried.here H wf, _, rfl, bounded_const .., ?_⟩
          simp [binop, semv, xk, ym, pos, ev_const]
        next =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          obtain ⟨ρ', c, _, nr, _, br⟩ := quotRem_sound (ctx := ctx) (s0 := s0) H wf hx pos
          refine ⟨ρ', c, _, rfl, br, ?_⟩
          simp [binop, semv, nr, ym, pos]
      | none =>
        simp only [hxk] at h
        cases hs : symSplit s.facts s.known x m with
        | some qr =>
          obtain ⟨q, r⟩ := qr
          simp only [hs] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          obtain ⟨_, nr, _, br⟩ := symSplit_sound H.facts H.known hx pos hs
          refine ⟨ρ, Carried.here H wf, _, rfl, br, ?_⟩
          simp [binop, semv, nr, ym, pos]
        | none =>
          simp only [hs] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          obtain ⟨ρ', c, _, nr, _, br⟩ := quotRem_sound (ctx := ctx) (s0 := s0) H wf hx pos
          refine ⟨ρ', c, _, rfl, br, ?_⟩
          simp [binop, semv, nr, ym, pos]
    next => exact (refuse_ok h).elim

/-- A quotient: what `Sym.quotRem` gives is the quotient there is. -/
theorem sdiv_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : sdiv s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop "/" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  cases hm : Lin.isConst y with
  | none => simp only [sdiv, sdivMod, hm] at h; exact (refuse_ok h).elim
  | some m =>
    simp only [sdiv, sdivMod, hm, ↓reduceIte] at h
    split at h
    next pos =>
      have ym : ev ρ y = m := ev_isConst hm
      cases hxk : Lin.isConst x with
      | some k =>
        simp only [hxk] at h
        split at h
        next hk0 =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have xk : ev ρ x = k := ev_isConst hxk
          refine ⟨ρ, Carried.here H wf, _, rfl, bounded_const .., ?_⟩
          simp [binop, semv, xk, ym, pos, ev_const]
        next =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          obtain ⟨ρ', c, nq, _, bq, _⟩ := quotRem_sound (ctx := ctx) (s0 := s0) H wf hx pos
          refine ⟨ρ', c, _, rfl, bq, ?_⟩
          simp [binop, semv, nq, ym, pos]
      | none =>
        simp only [hxk] at h
        cases hs : symSplit s.facts s.known x m with
        | some qr =>
          obtain ⟨q, r⟩ := qr
          simp only [hs] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          obtain ⟨nq, _, bq, _⟩ := symSplit_sound H.facts H.known hx pos hs
          refine ⟨ρ, Carried.here H wf, _, rfl, bq, ?_⟩
          simp [binop, semv, nq, ym, pos]
        | none =>
          simp only [hs] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          obtain ⟨ρ', c, nq, _, bq, _⟩ := quotRem_sound (ctx := ctx) (s0 := s0) H wf hx pos
          refine ⟨ρ', c, _, rfl, bq, ?_⟩
          simp [binop, semv, nq, ym, pos]
    next => exact (refuse_ok h).elim

theorem isU64_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r : Row} {items rest : Items} (h : isU64 s r items = .ok ((), rest)) :
    0 ≤ ev ρ r ∧ ev ρ r < M64 := by
  unfold isU64 at h
  split at h
  · next hw => have := isWord32_sound H hw; unfold W32i at this; unfold M64; omega
  · obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
    have g0 := entail_sound h1 ρ H.facts
    have g1 := entail_sound h2 ρ H.facts
    simp only [ev_sub, ev_const] at g1
    unfold M64 at *; omega

theorem sxor_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : sxor s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) (hy : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop "^" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  unfold sxor at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gx0, gx1⟩ := isU64_sound H hc
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gy0, gy1⟩ := isU64_sound H hc
  obtain ⟨⟨v, s1⟩, _, hv, h⟩ := V.bind_ok h
  have hxa : EV.sem ρ s.nvars (ev ρ x).toNat (.lin x) := ⟨by omega, by omega, hx⟩
  have hyb : EV.sem ρ s.nvars (ev ρ y).toNat (.lin y) := ⟨by omega, by omega, hy⟩
  obtain ⟨ρ', c, _, hsem⟩ := symXor_sound hv H wf _ _ hxa hyb
  cases v with
  | lin r =>
    have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
    obtain ⟨_, er, br⟩ := hsem
    refine ⟨ρ', c, _, rfl, br, ?_⟩
    simp only [binop, semv, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    rw [ite_eq_left ⟨gx0, gy0⟩, er]
  | equal _ _ | below _ _ => exact (refuse_ok h).elim

theorem smul64_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : smul64 s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) (hy : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop "*%" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  unfold smul64 at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gx0, gx1⟩ := isU64_sound H hc
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gy0, gy1⟩ := isU64_sound H hc
  have hxa : EV.sem ρ s.nvars (ev ρ x).toNat (.lin x) := ⟨by omega, by omega, hx⟩
  have hyb : EV.sem ρ s.nvars (ev ρ y).toNat (.lin y) := ⟨by omega, by omega, hy⟩
  obtain ⟨ρ', c, _, erv, brv⟩ := symMul64Known_sound H wf (ev ρ x).toNat (ev ρ y).toNat hxa hyb
  cases hmk : symMul64Known s x y with
  | mk rv s1 =>
    simp only [hmk] at h c erv brv
    have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
    refine ⟨ρ', c, _, rfl, brv, ?_⟩
    simp only [binop, semv, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    rw [if_pos ⟨gx0, gy0⟩, erv]

theorem sand_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : sand s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) (hy : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop "&" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  unfold sand at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gx0, gx1⟩ := isU64_sound H hc
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gy0, gy1⟩ := isU64_sound H hc
  obtain ⟨⟨v, s1⟩, _, ha, h⟩ := V.bind_ok h
  have hxa : EV.sem ρ s.nvars (ev ρ x).toNat (.lin x) := ⟨by omega, by omega, hx⟩
  have hyb : EV.sem ρ s.nvars (ev ρ y).toNat (.lin y) := ⟨by omega, by omega, hy⟩
  obtain ⟨ρ', c, hsem⟩ := symAnd_sound (fun _ hc => by cases hc) (fun _ hc => by cases hc) ha H wf _ _ hxa hyb
  cases v with
  | lin r =>
    have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
    obtain ⟨_, er, br⟩ := hsem
    have hlt : (ev ρ x).toNat &&& (ev ρ y).toNat < M64 := by unfold M64 at *; exact Nat.and_lt_two_pow _ (by omega)
    refine ⟨ρ', c, _, rfl, br, ?_⟩
    simp only [binop, semv, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    rw [if_pos ⟨gx0, gy0⟩, ← Nat.mod_eq_of_lt hlt, er]
  | equal _ _ | below _ _ => exact (refuse_ok h).elim

theorem sor_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : sor s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) (hy : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop "|" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  unfold sor at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gx0, gx1⟩ := isU64_sound H hc
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gy0, gy1⟩ := isU64_sound H hc
  obtain ⟨⟨v, s1⟩, _, ho, h⟩ := V.bind_ok h
  have hxa : EV.sem ρ s.nvars (ev ρ x).toNat (.lin x) := ⟨by omega, by omega, hx⟩
  have hyb : EV.sem ρ s.nvars (ev ρ y).toNat (.lin y) := ⟨by omega, by omega, hy⟩
  obtain ⟨ρ', c, _, hsem⟩ := symOr_sound ho H wf _ _ hxa hyb
  cases v with
  | lin r =>
    have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
    obtain ⟨_, er, br⟩ := hsem
    refine ⟨ρ', c, _, rfl, br, ?_⟩
    simp only [binop, semv, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
    rw [if_pos ⟨gx0, gy0⟩, er]
  | equal _ _ | below _ _ => exact (refuse_ok h).elim

theorem sror64_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : sror64 s x y items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : bounded s.nvars x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ v, res = .val v ∧ v.bounded s'.nvars ∧
      binop ">>>" (.int (ev ρ x)) (.int (ev ρ y)) = some (semv ctx s0 ρ' v) := by
  unfold sror64 at h
  obtain ⟨_, _, hc, h⟩ := V.bind_ok h
  obtain ⟨gx0, gx1⟩ := isU64_sound H hc
  obtain ⟨⟨r, s1⟩, _, hr, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
  obtain ⟨hy0, hy64, ρ', c, evr, br⟩ := symRor64By_sound hr H wf hx (by decide) gx0 gx1
  refine ⟨ρ', c, _, rfl, br, ?_⟩
  simp only [binop, semv, String.reduceBEq, Bool.false_eq_true, ite_false, ite_true]
  rw [if_pos ⟨gx0, gx1, hy0, hy64⟩, evr]

theorem heldValues_mem : ∀ {facts : List SFact} {c : SCall} {v : Row}, (c, v) ∈ heldValues facts → SFact.value c v ∈ facts
  | [], _, _, h => by simp [heldValues] at h
  | .same _ _ :: more, c, v, h => by
    simp only [heldValues] at h
    exact List.mem_cons_of_mem _ (heldValues_mem h)
  | .neq _ :: more, c, v, h => by
    simp only [heldValues] at h
    exact List.mem_cons_of_mem _ (heldValues_mem h)
  | .definedNat _ _ :: more, c, v, h => by
    simp only [heldValues] at h
    exact List.mem_cons_of_mem _ (heldValues_mem h)
  | .word _ _ :: more, c, v, h => by
    simp only [heldValues] at h
    exact List.mem_cons_of_mem _ (heldValues_mem h)
  | .value c' v' :: more, c, v, h => by
    simp only [heldValues, List.mem_cons] at h
    rcases h with h | h
    · injection h with h1 h2
      subst h1 h2
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (heldValues_mem h)

theorem sameRegionSlice_sound (ctx : Ctx) (s0 : State) {facts : List Row} {ρ : Nat → Int}
    (hf : ∀ g ∈ facts, g.holds ρ) (hentry : ∀ r, r < ctx.nreg → ρ r = s0.reg r)
    {k1 k2 : Nat} {o l : Row} {items rest : Items}
    (h : sameRegionSlice ctx facts k1 k2 o l items = .ok ((), rest)) :
    semv ctx s0 ρ (.region k1) = semv ctx s0 ρ (.slice k2 o l) := by
  unfold sameRegionSlice at h
  split at h
  next hk =>
    have hkeq : k1 = k2 := by simpa using hk
    subst hkeq
    cases hreg : ctx.contract.regions[k1]? with
    | none => simp only [hreg] at h; exact (refuse_ok h).elim
    | some bl =>
      obtain ⟨base, lenR⟩ := bl
      simp only [hreg] at h
      obtain ⟨_, _, e1, h⟩ := V.bind_ok h
      obtain ⟨_, _, e2, h⟩ := V.bind_ok h
      obtain ⟨_, _, e3, e4⟩ := V.bind_ok h
      have g1 := entailAs_sound e1 ρ hf; have g2 := entailAs_sound e2 ρ hf
      have g3 := entailAs_sound e3 ρ hf; have g4 := entailAs_sound e4 ρ hf
      simp only [ev_sub, ev_const] at g2 g3 g4
      have hlt := (regions_lt (List.mem_of_getElem? hreg)).2
      have hl := RegionLen.ev_row hentry lenR hlt
      have eo : (ev ρ o).toNat = 0 := by omega
      have el : (ev ρ l).toNat = lenR.val s0 := by omega
      simp only [semv, hreg, eo, el, ← runBytes_eq_sliceBytes]
  next => exact (refuse_ok h).elim

/-- The things two uses are used with, shown the same, mean the same. -/
theorem sameArgs_sound (ctx : Ctx) (s0 : State) {facts : List Row} {ρ : Nat → Int}
    (hf : ∀ g ∈ facts, g.holds ρ) (hentry : ∀ r, r < ctx.nreg → ρ r = s0.reg r) :
    ∀ (as bs : List SVal) {items rest : Items}, sameArgs ctx facts as bs items = .ok ((), rest) →
    as.map (semv ctx s0 ρ) = bs.map (semv ctx s0 ρ)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp only [sameArgs] at h; exact (refuse_ok h).elim
  | _ :: _, [], _, _, h => by simp only [sameArgs] at h; exact (refuse_ok h).elim
  | a :: as, b :: bs, items, rest, h => by
    cases a with
    | lin x | word x | counter x =>
      cases b <;> simp only [sameArgs] at h <;> first
        | (obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
           obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
           have g1 := entailAs_sound e1 ρ hf
           have g2 := entailAs_sound e2 ρ hf
           rw [ev_sub] at g1 g2
           simp only [List.map_cons, semv, Int.le_antisymm (Int.sub_nonneg.mp g2) (Int.sub_nonneg.mp g1), sameArgs_sound ctx s0 hf hentry as bs h])
        | (split at h
           next hc => simp only [List.map_cons, mutArgPlainEq_sound hf hc, sameArgs_sound ctx s0 hf hentry as bs h]
           next => exact (refuse_ok h).elim)
    | slice k1 o1 l1 =>
      cases b with
      | slice k2 o2 l2 =>
        simp only [sameArgs] at h
        split at h
        next hk =>
          have hkeq : k1 = k2 := by simpa using hk
          subst hkeq
          obtain ⟨_, _, e1, h⟩ := V.bind_ok h
          obtain ⟨_, _, e2, h⟩ := V.bind_ok h
          obtain ⟨_, _, e3, h⟩ := V.bind_ok h
          obtain ⟨_, _, e4, h⟩ := V.bind_ok h
          have g1 := entailAs_sound e1 ρ hf; have g2 := entailAs_sound e2 ρ hf
          have g3 := entailAs_sound e3 ρ hf; have g4 := entailAs_sound e4 ρ hf
          rw [ev_sub] at g1 g2 g3 g4
          have eo : ev ρ o1 = ev ρ o2 := by omega
          have el : ev ρ l1 = ev ρ l2 := by omega
          simp only [List.map_cons, semv, eo, el, sameArgs_sound ctx s0 hf hentry as bs h]
        next => exact (refuse_ok h).elim
      | region k2 =>
        simp only [sameArgs] at h
        obtain ⟨_, _, e1, h⟩ := V.bind_ok h
        have eq := (sameRegionSlice_sound ctx s0 hf hentry e1).symm
        simp only [List.map_cons, eq, sameArgs_sound ctx s0 hf hentry as bs h]
      | _ =>
        simp only [sameArgs] at h
        split at h
        next hc => simp only [List.map_cons, mutArgPlainEq_sound hf hc, sameArgs_sound ctx s0 hf hentry as bs h]
        next => exact (refuse_ok h).elim
    | region k1 =>
      cases b with
      | slice k2 o2 l2 =>
        simp only [sameArgs] at h
        obtain ⟨_, _, e1, h⟩ := V.bind_ok h
        have eq := sameRegionSlice_sound ctx s0 hf hentry e1
        simp only [List.map_cons, eq, sameArgs_sound ctx s0 hf hentry as bs h]
      | _ =>
        simp only [sameArgs] at h
        split at h
        next hc => simp only [List.map_cons, mutArgPlainEq_sound hf hc, sameArgs_sound ctx s0 hf hentry as bs h]
        next => exact (refuse_ok h).elim
    | _ =>
      simp only [sameArgs] at h
      split at h
      next hc => simp only [List.map_cons, mutArgPlainEq_sound hf hc, sameArgs_sound ctx s0 hf hentry as bs h]
      next => exact (refuse_ok h).elim

private theorem foldl_option_inv {α β : Type} {P : β → Prop} {f : Option β → α → Option β}
    {l : List α} {init : Option β}
    (hinit : ∀ b, init = some b → P b)
    (hstep : ∀ acc x, (∀ b, acc = some b → P b) → x ∈ l → ∀ b, f acc x = some b → P b) :
    ∀ b, l.foldl f init = some b → P b := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih (fun b hb => hstep init x hinit (List.mem_cons_self ..) b hb) ?_
    intro acc y hacc hy
    exact hstep acc y hacc (List.mem_cons_of_mem _ hy)

theorem bestSamePair_spec {r1 r2 : List SCall} {a b : SCall}
    (h : bestSamePair r1 r2 = some (a, b)) :
    a ∈ r1 ∧ b ∈ r2 ∧ a.f = b.f := by
  unfold bestSamePair at h
  refine foldl_option_inv (β := SCall × SCall) (P := fun p => p.1 ∈ r1 ∧ p.2 ∈ r2 ∧ p.1.f = p.2.f)
    (fun _ h0 => by cases h0) ?_ (a, b) h
  intro acc x hacc hx
  refine foldl_option_inv (β := SCall × SCall) (P := fun p => p.1 ∈ r1 ∧ p.2 ∈ r2 ∧ p.1.f = p.2.f) hacc ?_
  intro acc2 y hacc2 hy p hp
  split at hp
  next hxy =>
    have hf : x.f = y.f := by simpa using (Bool.and_eq_true .. |>.mp hxy).1
    cases hacc2_eq : acc2 with
    | none =>
      simp only [hacc2_eq] at hp
      injection hp with hp; subst hp
      exact ⟨hx, hy, hf⟩
    | some q =>
      simp only [hacc2_eq] at hp
      split at hp
      · injection hp with hp; subst hp
        exact ⟨hx, hy, hf⟩
      · exact hacc2 p (by rw [hacc2_eq]; exact hp)
  next => exact hacc2 p hp

/-- Two uses the verifier takes to have the same value have the same value. -/
theorem sameUse_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    {c c' : SCall} {items rest : Items} (h : sameUse ctx s c c' items = .ok ((), rest)) : Eqv ctx s0 ρ c c' := by
  unfold sameUse at h
  split at h
  next hm =>
    have m : c' ∈ reach s.spec (s.spec.length + 1) [c] := by simpa using hm
    exact reach_sound c s.spec H.spec _ [c] (fun x mx => by simp only [List.mem_singleton] at mx; subst mx; exact fun _ => Iff.rfl) c' m
  next =>
    cases hfind : bestSamePair (reach s.spec (s.spec.length + 1) [c]) (reach s.spec (s.spec.length + 1) [c']) with
    | none => simp only [hfind] at h; exact (refuse_ok h).elim
    | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [hfind] at h
      obtain ⟨ha_mem, hb_mem, hab_f⟩ := bestSamePair_spec hfind
      have hca : Eqv ctx s0 ρ c a :=
        reach_sound c s.spec H.spec _ [c] (fun x mx => by simp only [List.mem_singleton] at mx; subst mx; exact fun _ => Iff.rfl) a ha_mem
      have hc'b : Eqv ctx s0 ρ c' b :=
        reach_sound c' s.spec H.spec _ [c'] (fun x mx => by simp only [List.mem_singleton] at mx; subst mx; exact fun _ => Iff.rfl) b hb_mem
      have ea := sameArgs_sound ctx s0 H.facts H.entry a.args b.args (withMeta_ok h)
      intro x
      rw [hca x, hc'b x]
      simp only [CallValue, hab_f, ea]

theorem bumpFresh {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (x : Int) (fs : List Row) (sp : List SFact)
    (hfb : ∀ r ∈ fs, bounded (s.nvars + 1) r) (hsb : ∀ f ∈ sp, f.bounded (s.nvars + 1))
    (hfh : ∀ r ∈ fs, r.holds (fun k => if k = s.nvars then x else ρ k))
    (hsh : ∀ f ∈ sp, f.holds ctx s0 (fun k => if k = s.nvars then x else ρ k)) :
    let ρ' := fun k => if k = s.nvars then x else ρ k
    let s' : Sym := { s with nvars := s.nvars + 1, facts := fs ++ s.facts, spec := sp ++ s.spec }
    Agree s.nvars ρ ρ' ∧ Holds ctx s0 ρ' s' st ∧ WF ctx s' := by
  intro ρ' s'
  have ag : Agree s.nvars ρ ρ' := fun k hk => by simp [ρ', Nat.ne_of_lt hk]
  have H' := H.agree wf ag
  have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
  refine ⟨ag, { H' with facts := fun r hr => ?_, spec := fun f hf => ?_ }, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hfh r hr
    · exact H'.facts r hr
  · rcases List.mem_append.mp hf with hf | hf
    · exact hsh f hf
    · exact H'.spec f hf
  · exact {
      regs := Nat.le_trans wf.regs le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      facts := fun r hr => (List.mem_append.mp hr).elim (hfb r) fun h => bounded_mono le (wf.facts r h)
      bytes := fun k o v m => ⟨Nat.lt_of_lt_of_le (wf.bytes k o v m).1 le, bounded_mono le (wf.bytes k o v m).2⟩
      spec := fun f hf => (List.mem_append.mp hf).elim (hsb f) fun h => SFact.bounded_mono le (wf.spec f h)
      words := wf.words.mono rfl rfl le
      known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m)
      pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _)
      mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩ }

/-- What is asked of a way to go one level down: what is held after a use of a definition was opened is so, and what an expression is worked out to be is what
it means. -/
structure DeeperSound (ctx : Ctx) (s0 : State) (deeper : Deeper) : Prop where
  use : ∀ {s s' : Sym} {hi : Option Nat} {c : SCall} {items rest : Items} {ρ : Nat → Int} {st : State},
    deeper.use s c items = .ok ((s', hi), rest) → Holds ctx s0 ρ s st → WF ctx s → c.bounded s.nvars → c.valid ctx s0 ρ →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ' c (.int n))
  text : ∀ {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State},
    deeper.text env s e items = .ok ((res, s'), rest) → Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e ∧ res.bounded s'.nvars ∧ res.valid ctx s0 ρ'

/-- A specification value is a scalar (integer or boolean). -/
def Val.isScalar : Val → Prop
  | .int _ => True
  | .bool _ => True
  | _ => False

mutual
/-- Every integer anywhere inside a specification value is non-negative. -/
def Val.nonneg : Val → Prop
  | .int n => 0 ≤ n
  | .list l => Val.nonnegList l
  | _ => True

def Val.nonnegList : List Val → Prop
  | [] => True
  | x :: xs => x.nonneg ∧ Val.nonnegList xs
end

theorem Val.nonnegList_iff : ∀ {l : List Val}, Val.nonnegList l ↔ ∀ x ∈ l, x.nonneg
  | [] => ⟨(fun _ _ h => nomatch h), fun _ => trivial⟩
  | x :: xs => by
    constructor
    · intro ⟨h1, h2⟩ y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1
      · exact Val.nonnegList_iff.mp h2 y hy
    · intro h
      exact ⟨h x List.mem_cons_self, Val.nonnegList_iff.mpr fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

def EnvNonneg (env : List (String × Val)) : Prop := ∀ kv ∈ env, kv.2.nonneg

theorem Val.nonneg_bytes (bs : List Nat) : (Val.bytes bs).nonneg := by
  simp only [Val.bytes, Val.nonneg, Val.nonnegList_iff]
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact Int.natCast_nonneg b

theorem wordop_word {op : String} {a b : Nat} {v : Val} (h : wordop op a b = some v) : ∃ w, v = .word w := by
  unfold wordop at h
  repeat (first | cases h | (split at h <;> try (injection h with h; subst h; exact ⟨_, rfl⟩)))

theorem binop_scalar_args {op : String} {x y v : Val}
    (h : binop op x y = some v) (hs : v.isScalar) :
    ∃ a b : Int, x = .int a ∧ y = .int b := by
  match x, y with
  | .int a, .int b => exact ⟨a, b, rfl, rfl⟩
  | .word a, .word b =>
    simp only [binop] at h
    obtain ⟨w, rfl⟩ := wordop_word h; cases hs
  | .word a, .int b =>
    simp only [binop] at h
    split at h
    · split at h
      · injection h with h; subst h; cases hs
      · cases h
    · split at h
      · split at h
        · injection h with h; subst h; cases hs
        · cases h
      · split at h
        · obtain ⟨w, rfl⟩ := wordop_word h; cases hs
        · cases h
  | .int a, .word b =>
    simp only [binop] at h
    split at h
    · obtain ⟨w, rfl⟩ := wordop_word h; cases hs
    · cases h
  | .counter c, .int n =>
    simp only [binop] at h
    split at h
    · injection h with h; subst h; cases hs
    · cases h
  | .int _, .bool _ | .int _, .counter _ | .int _, .list _
  | .bool _, _
  | .word _, .bool _ | .word _, .counter _ | .word _, .list _
  | .counter _, .bool _ | .counter _, .word _ | .counter _, .counter _ | .counter _, .list _
  | .list _, _ => simp [binop] at h

theorem binop_nonneg {op : String} {x y v : Val}
    (hx : x.nonneg) (hy : y.nonneg) (h : binop op x y = some v) : v.nonneg := by
  match x, y with
  | .int a, .int b =>
    change 0 ≤ a at hx
    change 0 ≤ b at hy
    rw [binop] at h
    by_cases h1 : (op == "+") = true
    · rw [if_pos h1] at h; injection h with h; subst h; change 0 ≤ a + b; omega
    rw [if_neg h1] at h
    by_cases h2 : (op == "-") = true
    · rw [if_pos h2] at h; by_cases hle : b ≤ a
      · rw [if_pos hle] at h; injection h with h; subst h; change 0 ≤ a - b; omega
      · rw [if_neg hle] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : (op == "*") = true
    · rw [if_pos h3] at h; injection h with h; subst h; exact Int.mul_nonneg hx hy
    rw [if_neg h3] at h
    by_cases h4 : (op == "==") = true
    · rw [if_pos h4] at h; injection h with h; subst h; trivial
    rw [if_neg h4] at h
    by_cases h5 : (op == "!=") = true
    · rw [if_pos h5] at h; injection h with h; subst h; trivial
    rw [if_neg h5] at h
    by_cases h6 : (op == "<") = true
    · rw [if_pos h6] at h; injection h with h; subst h; trivial
    rw [if_neg h6] at h
    by_cases h7 : (op == "<=") = true
    · rw [if_pos h7] at h; injection h with h; subst h; trivial
    rw [if_neg h7] at h
    by_cases h8 : (op == ">") = true
    · rw [if_pos h8] at h; injection h with h; subst h; trivial
    rw [if_neg h8] at h
    by_cases h9 : (op == ">=") = true
    · rw [if_pos h9] at h; injection h with h; subst h; trivial
    rw [if_neg h9] at h
    by_cases h10 : (op == "%") = true
    · rw [if_pos h10] at h; by_cases hp : 0 < b
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.emod_nonneg a (by omega)
      · rw [if_neg hp] at h; cases h
    rw [if_neg h10] at h
    by_cases h11 : (op == "/") = true
    · rw [if_pos h11] at h; by_cases hp : 0 < b
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.ediv_nonneg hx (by omega)
      · rw [if_neg hp] at h; cases h
    rw [if_neg h11] at h
    by_cases h12 : (op == "|") = true
    · rw [if_pos h12] at h; by_cases hp : 0 ≤ a ∧ 0 ≤ b
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.natCast_nonneg _
      · rw [if_neg hp] at h; cases h
    rw [if_neg h12] at h
    by_cases h13 : (op == "&") = true
    · rw [if_pos h13] at h; by_cases hp : 0 ≤ a ∧ 0 ≤ b
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.natCast_nonneg _
      · rw [if_neg hp] at h; cases h
    rw [if_neg h13] at h
    by_cases h14 : (op == "^") = true
    · rw [if_pos h14] at h; by_cases hp : 0 ≤ a ∧ 0 ≤ b
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.natCast_nonneg _
      · rw [if_neg hp] at h; cases h
    rw [if_neg h14] at h
    by_cases h15 : (op == "*%") = true
    · rw [if_pos h15] at h; by_cases hp : 0 ≤ a ∧ 0 ≤ b
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.natCast_nonneg _
      · rw [if_neg hp] at h; cases h
    rw [if_neg h15] at h
    by_cases h16 : (op == ">>>") = true
    · rw [if_pos h16] at h; by_cases hp : 0 ≤ a ∧ a < M64 ∧ 0 ≤ b ∧ b ≤ 64
      · rw [if_pos hp] at h; injection h with h; subst h; exact Int.natCast_nonneg _
      · rw [if_neg hp] at h; cases h
    rw [if_neg h16] at h; cases h
  | .word a, .word b =>
    simp only [binop] at h
    obtain ⟨w, rfl⟩ := wordop_word h; trivial
  | .word a, .int b =>
    simp only [binop] at h
    split at h
    · split at h
      · injection h with h; subst h; trivial
      · cases h
    · split at h
      · split at h
        · injection h with h; subst h; trivial
        · cases h
      · split at h
        · obtain ⟨w, rfl⟩ := wordop_word h; trivial
        · cases h
  | .int a, .word b =>
    simp only [binop] at h
    split at h
    · obtain ⟨w, rfl⟩ := wordop_word h; trivial
    · cases h
  | .counter c, .int n =>
    simp only [binop] at h
    split at h
    · injection h with h; subst h; trivial
    · cases h
  | .int _, .bool _ | .int _, .counter _ | .int _, .list _
  | .bool _, _
  | .word _, .bool _ | .word _, .counter _ | .word _, .list _
  | .counter _, .bool _ | .counter _, .word _ | .counter _, .counter _ | .counter _, .list _
  | .list _, _ => simp [binop] at h

theorem ofWords_nonneg : ∀ {l res : List Val}, ofWords l = some res → Val.nonnegList res
  | [], _, h => by simp only [ofWords, Option.some.injEq] at h; subst h; trivial
  | .word w :: rest, res, h => by
    simp only [ofWords] at h
    split at h
    · cases hr : ofWords rest with
      | none => simp [hr] at h
      | some bs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, ofWords_nonneg hr⟩
    · cases h
  | .int _ :: _, _, h | .bool _ :: _, _, h | .counter _ :: _, _, h | .list _ :: _, _, h => by
    simp [ofWords] at h

theorem toWords_nonneg : ∀ {l res : List Val}, toWords l = some res → Val.nonnegList res
  | [], _, h => by simp only [toWords, Option.some.injEq] at h; subst h; trivial
  | .int _ :: .int _ :: .int _ :: .int _ :: rest, res, h => by
    simp only [toWords] at h
    split at h
    · cases hr : toWords rest with
      | none => simp [hr] at h
      | some ws =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        exact ⟨trivial, toWords_nonneg hr⟩
    · cases h
  | [_], _, h | [_, _], _, h | [_, _, _], _, h
  | .bool _ :: _ :: _ :: _ :: _, _, h | .word _ :: _ :: _ :: _ :: _, _, h | .counter _ :: _ :: _ :: _ :: _, _, h
  | .list _ :: _ :: _ :: _ :: _, _, h
  | .int _ :: .bool _ :: _ :: _ :: _, _, h | .int _ :: .word _ :: _ :: _ :: _, _, h | .int _ :: .counter _ :: _ :: _ :: _, _, h
  | .int _ :: .list _ :: _ :: _ :: _, _, h
  | .int _ :: .int _ :: .bool _ :: _ :: _, _, h | .int _ :: .int _ :: .word _ :: _ :: _, _, h
  | .int _ :: .int _ :: .counter _ :: _ :: _, _, h | .int _ :: .int _ :: .list _ :: _ :: _, _, h
  | .int _ :: .int _ :: .int _ :: .bool _ :: _, _, h
  | .int _ :: .int _ :: .int _ :: .word _ :: _, _, h | .int _ :: .int _ :: .int _ :: .counter _ :: _, _, h
  | .int _ :: .int _ :: .int _ :: .list _ :: _, _, h => by
    simp [toWords] at h

theorem bytesLE_nonneg : ∀ (w n : Nat), Val.nonnegList (bytesLE w n)
  | 0, _ => trivial
  | w + 1, n => ⟨Int.natCast_nonneg _, bytesLE_nonneg w (n / 256)⟩

theorem nonnegList_append : ∀ {xs ys : List Val}, Val.nonnegList xs → Val.nonnegList ys → Val.nonnegList (xs ++ ys)
  | [], _, _, hy => hy
  | _ :: _, _, ⟨h1, h2⟩, hy => ⟨h1, nonnegList_append h2 hy⟩

theorem ofIntsLE_nonneg (w : Nat) : ∀ {l res : List Val}, ofIntsLE w l = some res → Val.nonnegList res
  | [], _, h => by simp only [ofIntsLE, Option.some.injEq] at h; subst h; trivial
  | .int n :: rest, res, h => by
    simp only [ofIntsLE] at h
    split at h
    · cases hr : ofIntsLE w rest with
      | none => simp [hr] at h
      | some bs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        exact nonnegList_append (bytesLE_nonneg w n.toNat) (ofIntsLE_nonneg w hr)
    · cases h
  | .bool _ :: _, _, h | .word _ :: _, _, h | .counter _ :: _, _, h | .list _ :: _, _, h => by
    simp [ofIntsLE] at h

theorem builtin_nonneg {f : String} {vs : List Val} {v : Val} (h : builtin f vs = some v) : v.nonneg := by
  cases vs with
  | nil => simp [builtin] at h
  | cons a rest =>
    cases rest with
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => simp [builtin] at h
      | nil =>
        cases a with
        | int w =>
          cases b with
          | list l =>
            simp only [builtin] at h
            split at h
            · cases hr : ofIntsLE w.toNat l with
              | none => simp [hr] at h
              | some bs => simp only [hr, Option.map_some, Option.some.injEq] at h; subst h; exact ofIntsLE_nonneg w.toNat hr
            · cases h
          | _ => simp [builtin] at h
        | _ => simp [builtin] at h
    | nil =>
      cases a <;> simp only [builtin] at h
      · repeat (first | cases h | (split at h <;> try (injection h with h; subst h; trivial)))
      · cases h
      · repeat (first | cases h | (split at h <;> try (injection h with h; subst h; first | trivial | exact Int.natCast_nonneg _)))
      · repeat (first | cases h | (split at h <;> try (injection h with h; subst h; first | trivial | exact Int.natCast_nonneg _)))
      · rename_i l
        split at h
        · cases hr : toWords l with
          | none => simp [hr] at h
          | some ws => simp only [hr, Option.map_some, Option.some.injEq] at h; subst h; exact toWords_nonneg hr
        split at h
        · cases hr : ofWords l with
          | none => simp [hr] at h
          | some bs => simp only [hr, Option.map_some, Option.some.injEq] at h; subst h; exact ofWords_nonneg hr
        cases h

theorem mem_set_of {α : Type} : ∀ {l : List α} {k : Nat} {x y : α}, y ∈ l.set k x → y = x ∨ y ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, x, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)
  | a :: xs, k + 1, x, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr List.mem_cons_self
    · exact (mem_set_of h).imp id (List.mem_cons_of_mem _)

theorem putAll_nonneg : ∀ {l puts res : List Val},
    Val.nonnegList l → Val.nonnegList puts → putAll l puts = some res → Val.nonnegList res
  | l, [], res, hl, _, h => by simp only [putAll, Option.some.injEq] at h; subst h; exact hl
  | l, .int i :: x :: rest, res, hl, hp, h => by
    simp only [putAll] at h
    split at h
    · apply putAll_nonneg _ hp.2.2 h
      rw [Val.nonnegList_iff] at hl ⊢
      intro y hy
      rcases mem_set_of hy with rfl | hy
      · exact hp.2.1
      · exact hl y hy
    · cases h
  | _, [_], _, _, _, h | _, .bool _ :: _ :: _, _, _, _, h | _, .word _ :: _ :: _, _, _, _, h
  | _, .counter _ :: _ :: _, _, _, _, h | _, .list _ :: _ :: _, _, _, _, h => by
    simp [putAll] at h

theorem evalList_nonneg {ev : SExpr → Option Val} (hev : ∀ e v, ev e = some v → v.nonneg) :
    ∀ {e : SExpr} {vs : List Val}, evalList ev e = some vs → Val.nonnegList vs
  | .nil, _, h => by simp only [evalList, Option.some.injEq] at h; subst h; trivial
  | .cons a rest, _, h => by
    simp only [evalList] at h
    cases ha : ev a with
    | none => simp [ha] at h
    | some v =>
      cases hr : evalList ev rest with
      | none => simp [ha, hr] at h
      | some vs =>
        simp only [ha, hr, Option.some.injEq] at h; subst h
        exact ⟨hev a v ha, evalList_nonneg hev hr⟩
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h | .index _ _, _, h
  | .call _ _, _, h | .list _, _, h | .letx _ _ _, _, h | .each _ _ _ _, _, h | .slice _ _ _, _, h
  | .withx _ _, _, h => by
    simp [evalList] at h

theorem evalSpec_nonneg (defs : List Def) : ∀ (fuel : Nat) {env : List (String × Val)} {e : SExpr} {v : Val},
    EnvNonneg env → evalSpec defs fuel env e = some v → v.nonneg
  | 0, _, _, _, _, h => by simp [evalSpec] at h
  | fuel + 1, env, e, v, henv, h => by
    cases e with
    | num n =>
      simp only [evalSpec] at h
      split at h
      · injection h with h; subst h; assumption
      · cases h
    | name x =>
      simp only [evalSpec] at h
      exact henv (x, v) (lookup_mem h)
    | nil | cons _ _ => simp [evalSpec] at h
    | bin op a b =>
      simp only [evalSpec] at h
      cases ha : evalSpec defs fuel env a with
      | none => simp [ha] at h
      | some va =>
        cases hb : evalSpec defs fuel env b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          exact binop_nonneg (evalSpec_nonneg defs fuel henv ha) (evalSpec_nonneg defs fuel henv hb) h
    | ifx c a b =>
      simp only [evalSpec] at h
      cases hc : evalSpec defs fuel env c with
      | none => simp [hc] at h
      | some vc =>
        simp only [hc] at h
        cases vc with
        | bool t =>
          cases t <;> exact evalSpec_nonneg defs fuel henv h
        | _ => cases h
    | index a i =>
      simp only [evalSpec] at h
      cases ha : evalSpec defs fuel env a with
      | none => simp [ha] at h
      | some va =>
        cases hi : evalSpec defs fuel env i with
        | none => simp [ha, hi] at h
        | some vi =>
          simp only [ha, hi] at h
          cases va with
          | list l =>
            cases vi with
            | int k =>
              by_cases hk : 0 ≤ k
              · simp only [hk, ↓reduceIte] at h
                have hl : Val.nonnegList l := evalSpec_nonneg defs fuel henv ha
                exact Val.nonnegList_iff.mp hl v (List.mem_of_getElem? h)
              · simp only [hk, ↓reduceIte] at h; cases h
            | _ => simp at h
          | _ => simp at h
    | call f args =>
      simp only [evalSpec] at h
      cases hl : evalList (evalSpec defs fuel env) args with
      | none => simp [hl] at h
      | some vs =>
        simp only [hl] at h
        have hvs := evalList_nonneg (fun e' v' h' => evalSpec_nonneg defs fuel henv h') hl
        split at h
        · cases vs with
          | cons a rest =>
            cases rest with
            | nil =>
              cases a with
              | list l => simp only [Option.some.injEq] at h; subst h; exact Int.natCast_nonneg _
              | _ => simp at h
            | cons _ _ => simp at h
          | nil => simp at h
        · split at h
          · exact builtin_nonneg h
          · cases hfd : findDef defs f with
            | none => simp [hfd] at h
            | some d =>
              simp only [hfd] at h
              split at h
              · apply evalSpec_nonneg defs fuel _ h
                intro kv hkv
                exact Val.nonnegList_iff.mp hvs kv.2 (List.of_mem_zip hkv).2
              · cases h
    | list items =>
      simp only [evalSpec] at h
      cases hl : evalList (evalSpec defs fuel env) items with
      | none => simp [hl] at h
      | some vs =>
        simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
        exact evalList_nonneg (fun e' v' h' => evalSpec_nonneg defs fuel henv h') hl
    | letx x ex rest =>
      simp only [evalSpec] at h
      cases hex : evalSpec defs fuel env ex with
      | none => simp [hex] at h
      | some vx =>
        simp only [hex] at h
        apply evalSpec_nonneg defs fuel _ h
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hkv
        · exact evalSpec_nonneg defs fuel henv hex
        · exact henv kv hkv
    | each body x a b =>
      simp only [evalSpec] at h
      cases ha : evalSpec defs fuel env a with
      | none => simp [ha] at h
      | some va =>
        cases hb : evalSpec defs fuel env b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          cases va with
          | int lo =>
            cases vb with
            | int hi =>
              have hlo : 0 ≤ lo := evalSpec_nonneg defs fuel henv ha
              cases he : evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) body) (hi - lo).toNat lo with
              | none => simp [he] at h
              | some vs =>
                simp only [he, Option.map_some, Option.some.injEq] at h; subst h
                have : ∀ (k : Nat) (lo' : Int) (vs' : List Val), 0 ≤ lo' →
                    evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) body) k lo' = some vs' → Val.nonnegList vs' := by
                  intro k
                  induction k with
                  | zero => intro lo' vs' _ h1; simp only [evalEach, Option.some.injEq] at h1; subst h1; trivial
                  | succ k ih =>
                    intro lo' vs' hlo' h1
                    simp only [evalEach] at h1
                    cases h1a : evalSpec defs fuel ((x, .int lo') :: env) body with
                    | none => simp [h1a] at h1
                    | some v1 =>
                      cases h1r : evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) body) k (lo' + 1) with
                      | none => simp [h1a, h1r] at h1
                      | some vs1 =>
                        simp only [h1a, h1r, Option.some.injEq] at h1; subst h1
                        refine ⟨evalSpec_nonneg defs fuel (fun kv hkv => ?_) h1a, ih (lo' + 1) vs1 (by omega) h1r⟩
                        rcases List.mem_cons.mp hkv with rfl | hkv
                        · exact hlo'
                        · exact henv kv hkv
                exact this (hi - lo).toNat lo vs hlo he
            | _ => cases h
          | _ => cases h
    | slice a lo hi =>
      simp only [evalSpec] at h
      cases ha : evalSpec defs fuel env a with
      | none => simp [ha] at h
      | some va =>
        cases hlo : evalSpec defs fuel env lo with
        | none => simp [ha, hlo] at h
        | some vlo =>
          cases hhi : evalSpec defs fuel env hi with
          | none => simp [ha, hlo, hhi] at h
          | some vhi =>
            simp only [ha, hlo, hhi] at h
            cases va with
            | list l =>
              cases vlo with
              | int i =>
                cases vhi with
                | int j =>
                  dsimp only at h
                  by_cases hc : 0 ≤ i ∧ i ≤ j ∧ j ≤ l.length
                  · rw [if_pos hc] at h
                    injection h with h; subst h
                    change Val.nonnegList ((l.drop i.toNat).take (j - i).toNat)
                    rw [Val.nonnegList_iff]
                    intro y hy
                    exact Val.nonnegList_iff.mp (evalSpec_nonneg defs fuel henv ha) y
                      (List.mem_of_mem_drop (List.mem_of_mem_take hy))
                  · rw [if_neg hc] at h; cases h
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
    | withx a puts =>
      simp only [evalSpec] at h
      cases ha : evalSpec defs fuel env a with
      | none => simp [ha] at h
      | some va =>
        cases hp : evalList (evalSpec defs fuel env) puts with
        | none => simp [ha, hp] at h
        | some ps =>
          simp only [ha, hp] at h
          cases va with
          | list l =>
            cases hpa : putAll l ps with
            | none => simp [hpa] at h
            | some res =>
              simp only [hpa, Option.map_some, Option.some.injEq] at h; subst h
              exact putAll_nonneg (evalSpec_nonneg defs fuel henv ha)
                (evalList_nonneg (fun e' v' h' => evalSpec_nonneg defs fuel henv h') hp) hpa
          | _ => cases h

theorem Value.nonneg {defs : List Def} {env : List (String × Val)} {e : SExpr} {v : Val}
    (henv : EnvNonneg env) (hv : Value defs env e v) : v.nonneg := by
  obtain ⟨f, hf⟩ := hv
  exact evalSpec_nonneg defs f henv hf

theorem Value.bin_inv {defs : List Def} {env : List (String × Val)} {op : String} {a b : SExpr} {v : Val}
    (hv : Value defs env (.bin op a b) v) (hs : v.isScalar) :
    ∃ xa xb : Int, Value defs env a (.int xa) ∧ Value defs env b (.int xb) := by
  obtain ⟨f, hf⟩ := hv
  cases f with
  | zero => simp [evalSpec] at hf
  | succ f =>
    simp only [evalSpec] at hf
    cases ha : evalSpec defs f env a with
    | none => simp [ha] at hf
    | some va =>
      cases hb : evalSpec defs f env b with
      | none => simp [ha, hb] at hf
      | some vb =>
        simp only [ha, hb] at hf
        obtain ⟨xa, xb, rfl, rfl⟩ := binop_scalar_args hf hs
        exact ⟨xa, xb, ⟨f, ha⟩, ⟨f, hb⟩⟩

theorem Value.index_inv {defs : List Def} {env : List (String × Val)} {a i : SExpr} {v : Val}
    (hv : Value defs env (.index a i) v) :
    ∃ k : Int, Value defs env i (.int k) := by
  obtain ⟨f, hf⟩ := hv
  cases f with
  | zero => simp [evalSpec] at hf
  | succ f =>
    simp only [evalSpec] at hf
    cases ha : evalSpec defs f env a with
    | none => simp [ha] at hf
    | some va =>
      cases hi : evalSpec defs f env i with
      | none => simp [ha, hi] at hf
      | some vi =>
        simp only [ha, hi] at hf
        cases va with
        | list l =>
          cases vi with
          | int k => exact ⟨k, f, hi⟩
          | _ => cases hf
        | _ => cases hf

theorem Value.ifx_cond_inv {defs : List Def} {env : List (String × Val)} {c a b : SExpr} {v : Val}
    (hv : Value defs env (.ifx c a b) v) :
    ∃ t : Bool, Value defs env c (.bool t) := by
  obtain ⟨f, hf⟩ := hv
  cases f with
  | zero => simp [evalSpec] at hf
  | succ f =>
    simp only [evalSpec] at hf
    cases hc : evalSpec defs f env c with
    | none => simp [hc] at hf
    | some vc =>
      simp only [hc] at hf
      cases vc with
      | bool t => exact ⟨t, f, hc⟩
      | _ => cases hf

theorem knownDefinedNat_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} :
    ∀ {sf : List SFact} {c : SCall} {hi : Option Nat},
    knownDefinedNat sf c = some hi → (∀ f ∈ sf, f.holds ctx s0 ρ) →
    ∃ n : Nat, (∀ b, hi = some b → n < b) ∧ CallValue ctx s0 ρ c (.int (n : Int))
  | [], _, _, h, _ => by simp [knownDefinedNat] at h
  | .same _ _ :: more, c, hi, h, hf => by
    simp only [knownDefinedNat] at h
    exact knownDefinedNat_sound h (fun f m => hf f (List.mem_cons_of_mem _ m))
  | .value _ _ :: more, c, hi, h, hf => by
    simp only [knownDefinedNat] at h
    exact knownDefinedNat_sound h (fun f m => hf f (List.mem_cons_of_mem _ m))
  | .neq _ :: more, c, hi, h, hf | .word _ _ :: more, c, hi, h, hf => by
    simp only [knownDefinedNat] at h
    exact knownDefinedNat_sound h (fun f m => hf f (List.mem_cons_of_mem _ m))
  | .definedNat c' hi0 :: more, c, hi, h, hf => by
    simp only [knownDefinedNat] at h
    split at h
    next heq =>
      have hc : c' = c := beq_iff_eq.mp heq
      subst hc
      obtain ⟨_, n, hlt0, hcv0⟩ := hf (.definedNat c' hi0) (List.mem_cons_self ..)
      cases hk : knownDefinedNat more c' with
      | none =>
        simp only [hk] at h
        injection h with hhi; subst hhi
        exact ⟨n, hlt0, hcv0⟩
      | some hi1 =>
        simp only [hk] at h
        injection h with hhi; subst hhi
        obtain ⟨n1, hlt1, hcv1⟩ := knownDefinedNat_sound hk (fun f m => hf f (List.mem_cons_of_mem _ m))
        have huniq := CallValue.unique hcv0 hcv1
        injection huniq with hni
        have hne : n = n1 := by omega
        subst hne
        refine ⟨n, fun b hb => ?_, hcv0⟩
        cases hi0 with
        | none => exact hlt1 b (by simpa [mergeHi] using hb)
        | some x =>
          cases hi1 with
          | none => exact hlt0 b (by simpa [mergeHi] using hb)
          | some y =>
            simp only [mergeHi] at hb
            injection hb with hmin; subst hmin
            exact Nat.lt_min.mpr ⟨hlt0 x rfl, hlt1 y rfl⟩
    next =>
      exact knownDefinedNat_sound h (fun f m => hf f (List.mem_cons_of_mem _ m))

/-- The value the verifier takes a use of a definition to have is its value (following chained tail-calls). -/
theorem heldForWith_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {holdOk : Bool} {hi : Option Nat} :
    ∀ {fuel : Nat} {seenF : List String} {autoKnown : Bool} {heldAs : Option Row} {ρ : Nat → Int} {s : Sym} {st : State},
    Holds ctx s0 ρ s st → WF ctx s →
    ∀ {c : SCall}, c.bounded s.nvars → c.valid ctx s0 ρ →
    ((holdOk = true → ∃ n : Nat, CallValue ctx s0 ρ c (.int n)) ∧
     (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ c (.int n))) →
    (∀ r, heldAs = some r → bounded s.nvars r ∧ CallValue ctx s0 ρ c (.int (ev ρ r))) →
    ∀ {x : Row} {s' : Sym} {items rest : Items},
    heldForWith ctx deeper holdOk hi fuel seenF s c autoKnown heldAs items = .ok ((x, s'), rest) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ CallValue ctx s0 ρ' c (.int (ev ρ' x)) ∧ bounded s'.nvars x
  | 0, _, autoKnown, _, ρ, s, st, H, wf, c, _, _, _, _, _, _, _, _, h => by
    unfold heldForWith at h
    cases hk : (if autoKnown then knownValue s.spec c else none) with
    | some v =>
      simp only [hk] at h
      have hk' : knownValue s.spec c = some v := by cases autoKnown <;> simp at hk; exact hk
      have m := knownValue_mem hk'
      have := V.pure_ok h
      injection this with h1 _
      injection h1 with h1 h2
      subst h1 h2
      exact ⟨ρ, Carried.here H wf, (H.spec _ m).2, (wf.spec _ m).2⟩
    | none =>
      simp only [hk] at h
      exact (refuse_ok h).elim
  | fuel + 1, seenF, autoKnown, heldAs, ρ, s, st, H, wf, c, hc, hcv, hdef, hAs, x, s', items, rest, h => by
    unfold heldForWith at h
    cases hk : (if autoKnown then knownValue s.spec c else none) with
    | some v =>
      simp only [hk] at h
      have hk' : knownValue s.spec c = some v := by cases autoKnown <;> simp at hk; exact hk
      have m := knownValue_mem hk'
      have := V.pure_ok h
      injection this with h1 _
      injection h1 with h1 h2
      subst h1 h2
      exact ⟨ρ, Carried.here H wf, (H.spec _ m).2, (wf.spec _ m).2⟩
    | none =>
      simp only [hk] at h
      obtain ⟨item, r1, _, h⟩ := V.bind_ok h
      cases item with
      | none => cases h
      | some it =>
        cases it with
        | proof _ _ => exact (refuse_ok h).elim
        | know _ => exact (refuse_ok h).elim
        | clear _ _ _ => exact (refuse_ok h).elim
        | tag name k =>
          simp only at h
          split at h
          next =>
            cases hv : (heldValues s.spec)[k]? with
            | none => simp only [hv] at h; exact (refuse_ok h).elim
            | some cv =>
              obtain ⟨c', v⟩ := cv
              simp only [hv] at h
              obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
              have := V.pure_ok h
              injection this with h1 _
              injection h1 with h1 h2
              subst h1 h2
              have m := heldValues_mem (List.mem_of_getElem? hv)
              have same := sameUse_sound H e2
              exact ⟨ρ, Carried.here H wf, (same _).mpr (H.spec _ m).2, (wf.spec _ m).2⟩
          next =>
            split at h
            next =>
              split at h
              next hok =>
                have heff : ∃ n : Nat,
                    (∀ b, (match knownDefinedNat s.spec c with | some hi' => mergeHi hi hi' | none => hi) = some b → n < b) ∧
                    CallValue ctx s0 ρ c (.int n) := by
                  cases hkd : knownDefinedNat s.spec c with
                  | some hi' =>
                    obtain ⟨n, hlt', hcv'⟩ := knownDefinedNat_sound hkd H.spec
                    refine ⟨n, fun b hb => ?_, hcv'⟩
                    cases hi with
                    | none => exact hlt' b (by simpa [mergeHi] using hb)
                    | some bx =>
                      obtain ⟨n0, hlt0, hcv0⟩ := hdef.2 bx rfl
                      have huniq := CallValue.unique hcv' hcv0
                      injection huniq with hni
                      have hne : n = n0 := by omega
                      subst hne
                      cases hi' with
                      | none =>
                        simp only [mergeHi] at hb; injection hb with h; subst h
                        exact hlt0
                      | some by_ =>
                        simp only [mergeHi] at hb
                        injection hb with hmin; subst hmin
                        exact Nat.lt_min.mpr ⟨hlt0, hlt' by_ rfl⟩
                  | none =>
                    cases hi with
                    | some bx =>
                      obtain ⟨n, hlt, hcv'⟩ := hdef.2 bx rfl
                      exact ⟨n, fun b hb => by injection hb with h_eq; subst h_eq; exact hlt, hcv'⟩
                    | none =>
                      have hhok : holdOk = true := by
                        simp only [hkd, Option.isSome_none, Bool.or_false] at hok
                        exact hok
                      obtain ⟨n, hcv'⟩ := hdef.1 hhok
                      exact ⟨n, fun _ hb => by simp at hb, hcv'⟩
                obtain ⟨n, hlt_eff, hcv_eff⟩ := heff
                have := V.pure_ok h
                injection this with h1 _
                cases heldAs with
                | some r =>
                  injection h1 with hx hs
                  rw [hx, hs]
                  exact ⟨ρ, Carried.here H wf, (hAs r rfl).2, (hAs r rfl).1⟩
                | none =>
                obtain ⟨ρ1, c1, b1, e1⟩ : Got ctx s0 ρ s st n (x, s') := by rw [h1]; exact holdCallRow_sound H wf hc hcv hcv_eff hlt_eff
                exact ⟨ρ1, c1, by dsimp only at e1; rw [e1]; exact (CallValue_agree hc c1.agree _).mp hcv_eff, b1⟩
              next => exact (refuse_ok h).elim
            next =>
              split at h
              next =>
                cases hget : (if name == "open" then some c else (reach s.spec (s.spec.length + 1) [c])[k]?) with
                | none => simp only [hget] at h; exact (refuse_ok h).elim
                | some c' =>
                  simp only [hget] at h
                  have hreq_bv : Eqv ctx s0 ρ c c' ∧ c'.bounded s.nvars ∧ c'.valid ctx s0 ρ := by
                    by_cases ho : name == "open"
                    · simp only [ho, ↓reduceIte, Option.some.injEq] at hget
                      subst hget
                      exact ⟨fun _ => Iff.rfl, hc, hcv⟩
                    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hget
                      have hmem_r : c' ∈ reach s.spec (s.spec.length + 1) [c] := List.mem_of_getElem? hget
                      refine ⟨reach_sound c s.spec H.spec _ [c]
                        (fun x mx => by simp only [List.mem_singleton] at mx; subst mx; exact fun _ => Iff.rfl) c' hmem_r, ?_⟩
                      exact reach_inv (P := fun x => x.bounded s.nvars ∧ x.valid ctx s0 ρ) s.spec
                        (fun a b m => ⟨⟨(wf.spec _ m).1, (H.spec _ m).1⟩, ⟨(wf.spec _ m).2, (H.spec _ m).2.1⟩⟩)
                        _ [c] (fun x mx => by simp only [List.mem_singleton] at mx; subst mx; exact ⟨hc, hcv⟩) c' hmem_r
                  obtain ⟨hreq, hbd', hcv'⟩ := hreq_bv
                  obtain ⟨⟨s1, hi2⟩, r2, e2, h2⟩ := V.bind_ok h
                  obtain ⟨ρ1, c1, hhi2⟩ := D.use e2 H wf hbd' hcv'
                  have hbd_c1 : c.bounded s1.nvars := SCall.bounded_mono c1.mono hc
                  cases hk1 : knownValue s1.spec c' with
                  | some v =>
                    simp only [hk1] at h2
                    have := V.pure_ok h2
                    injection this with h1 _
                    injection h1 with h1 h2'
                    subst h1 h2'
                    have m := knownValue_mem hk1
                    have hcv_c'1 : CallValue ctx s0 ρ1 c' (.int (ev ρ1 x)) := (c1.holds.spec _ m).2
                    have hcv_c'0 : CallValue ctx s0 ρ c' (.int (ev ρ1 x)) := (CallValue_agree hbd' c1.agree _).mpr hcv_c'1
                    have hcv_c0 : CallValue ctx s0 ρ c (.int (ev ρ1 x)) := (hreq _).mpr hcv_c'0
                    have hcv_c1 : CallValue ctx s0 ρ1 c (.int (ev ρ1 x)) := (CallValue_agree hc c1.agree _).mp hcv_c0
                    exact ⟨ρ1, c1, hcv_c1, (c1.wf.spec _ m).2⟩
                  | none =>
                    simp only [hk1] at h2
                    cases hsp : s1.spec with
                    | nil => simp only [hsp] at h2; exact (refuse_ok h2).elim
                    | cons sf more =>
                      simp only [hsp] at h2
                      cases sf with
                      | value _ _ | neq _ | definedNat _ _ | word _ _ => exact (refuse_ok h2).elim
                      | same ca cb =>
                        simp only at h2
                        split at h2
                        next hbeq =>
                          have hca : ca = c' := beq_iff_eq.mp hbeq
                          subst hca
                          have hmem : SFact.same ca cb ∈ s1.spec := by rw [hsp]; exact List.mem_cons_self
                          have hsame := c1.holds.spec _ hmem
                          have hbd2 : cb.bounded s1.nvars := (c1.wf.spec _ hmem).2
                          have hdef2 : (holdOk = true → ∃ n : Nat, CallValue ctx s0 ρ1 cb (.int n)) ∧
                              (∀ b, mergeHi hi hi2 = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ1 cb (.int n)) := by
                            constructor
                            · intro hh
                              obtain ⟨n, hn⟩ := hdef.1 hh
                              exact ⟨n, (hsame.2.2 _).mp ((CallValue_agree hbd' c1.agree _).mp ((hreq _).mp hn))⟩
                            · intro b hb
                              cases hi with
                              | none =>
                                obtain ⟨n, hlt, hbv2⟩ := hhi2 b (by simpa [mergeHi] using hb)
                                exact ⟨n, hlt, (hsame.2.2 _).mp hbv2⟩
                              | some bx =>
                                obtain ⟨n1, hlt1, hbv1⟩ := hdef.2 bx rfl
                                have hbv1' := (hsame.2.2 _).mp ((CallValue_agree hbd' c1.agree _).mp ((hreq _).mp hbv1))
                                cases hi2 with
                                | none =>
                                  simp only [mergeHi] at hb; injection hb with h; subst h
                                  exact ⟨n1, hlt1, hbv1'⟩
                                | some by_ =>
                                  obtain ⟨n2, hlt2, hbv2⟩ := hhi2 by_ rfl
                                  have hbv2' := (hsame.2.2 _).mp hbv2
                                  have huniq := CallValue.unique hbv1' hbv2'
                                  injection huniq with hni
                                  have hne : n1 = n2 := by omega
                                  subst hne
                                  simp only [mergeHi] at hb; injection hb with h; subst h
                                  exact ⟨n1, Nat.lt_min.mpr ⟨hlt1, hlt2⟩, hbv1'⟩
                          obtain ⟨ρ2, c2, cv2, b2⟩ := heldForWith_sound D c1.holds c1.wf hbd2 hsame.2.1 hdef2 (fun _ h => by cases h) h2
                          have cv2_at_1 := (CallValue_agree hbd2 c2.agree _).mpr cv2
                          have cv'_at_1 := (hsame.2.2 _).mpr cv2_at_1
                          have cv'_at_0 := (CallValue_agree hbd' c1.agree _).mpr cv'_at_1
                          have cv_at_0 := (hreq _).mpr cv'_at_0
                          have cv_at_1 := (CallValue_agree hc c1.agree _).mp cv_at_0
                          have cv_at_2 := (CallValue_agree hbd_c1 c2.agree _).mp cv_at_1
                          exact ⟨ρ2, c1.then c2, cv_at_2, b2⟩
                        next => exact (refuse_ok h2).elim
              next =>
                split at h
                next =>
                  cases hget : (heldValues s.spec)[k]? with
                  | none => simp only [hget] at h; exact (refuse_ok h).elim
                  | some cv =>
                    rcases cv with ⟨c', v'⟩
                    simp only [hget] at h
                    have hmem_hv : SFact.value c' v' ∈ s.spec := heldValues_mem (List.mem_of_getElem? hget)
                    obtain ⟨⟨s1, _⟩, _, e2, h2⟩ := V.bind_ok h
                    obtain ⟨ρ1, c1, _⟩ := D.use e2 H wf (wf.spec _ hmem_hv).1 (H.spec _ hmem_hv).1
                    have hbd_c1 : c.bounded s1.nvars := SCall.bounded_mono c1.mono hc
                    have hcv_c1 : c.valid ctx s0 ρ1 := (SCall.valid_agree hc c1.agree).mp hcv
                    have hdef1 : (holdOk = true → ∃ n : Nat, CallValue ctx s0 ρ1 c (.int n)) ∧
                        (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ1 c (.int n)) :=
                      ⟨fun hh => let ⟨n, hn⟩ := hdef.1 hh; ⟨n, (CallValue_agree hc c1.agree _).mp hn⟩,
                       fun b hb => let ⟨n, hlt, hn⟩ := hdef.2 b hb; ⟨n, hlt, (CallValue_agree hc c1.agree _).mp hn⟩⟩
                    obtain ⟨ρ2, c2, cv2, b2⟩ := heldForWith_sound D c1.holds c1.wf hbd_c1 hcv_c1 hdef1 (fun _ h => by cases h) h2
                    exact ⟨ρ2, c1.then c2, cv2, b2⟩
                next => exact (refuse_ok h).elim

/-- The value the verifier takes a use of a definition to have is its value. -/
theorem heldFor_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {holdOk : Bool} {hi : Option Nat}
    {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {c : SCall} (hc : c.bounded s.nvars) (hcv : c.valid ctx s0 ρ)
    (hdef : (holdOk = true → ∃ n : Nat, CallValue ctx s0 ρ c (.int n)) ∧
            (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ c (.int n)))
    {x : Row} {s' : Sym} {items rest : Items}
    (h : heldFor ctx deeper holdOk hi s c items = .ok ((x, s'), rest)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ CallValue ctx s0 ρ' c (.int (ev ρ' x)) ∧ bounded s'.nvars x :=
  heldForWith_sound D H wf hc hcv hdef (fun _ h => by cases h) h

/-- A result taken where a number is needed (optionally permitting lazy `hold` when defined): the expression
has that number as its value. -/
theorem numberVWith_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {holdOk : Bool} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {env : List (String × Val)} {e : SExpr} {res : SRes} {x : Row} {s' : Sym} {items rest : Items}
    (h : numberVWith ctx deeper holdOk s res items = .ok ((x, s'), rest)) (sem : res.sem ctx s0 ρ env e)
    (bd : res.bounded s.nvars) (rv : res.valid ctx s0 ρ)
    (hdef : holdOk = true → ∃ n : Nat, Value ctx.defs env e (.int n)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs env e (.int (ev ρ' x)) ∧ bounded s'.nvars x := by
  cases res with
  | list _ | bit _ => simp only [numberVWith] at h; exact (refuse_ok h).elim
  | val v =>
    cases v with
    | lin y =>
      simp only [numberVWith] at h
      have := V.pure_ok h
      injection this with h1 _
      injection h1 with h1 h2
      subst h1 h2
      exact ⟨ρ, Carried.here H wf, sem, bd⟩
    | _ => simp only [numberVWith] at h; exact (refuse_ok h).elim
  | tail c hi =>
    simp only [numberVWith] at h
    have hcdef : (holdOk = true → ∃ n : Nat, CallValue ctx s0 ρ c (.int n)) ∧
        (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ c (.int n)) :=
      ⟨fun hh => let ⟨n, hn⟩ := hdef hh; ⟨n, (sem.1 _).mp hn⟩, sem.2⟩
    obtain ⟨ρ1, c1, cv, b⟩ := heldFor_sound D H wf bd rv hcdef h
    exact ⟨ρ1, c1, (sem.1 _).mpr ((CallValue_agree bd c1.agree _).mpr cv), b⟩

/-- A result taken where a number is needed: the expression has that number as its value. -/
theorem numberV_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {env : List (String × Val)} {e : SExpr} {res : SRes} {x : Row} {s' : Sym} {items rest : Items}
    (h : numberV ctx deeper s res items = .ok ((x, s'), rest)) (sem : res.sem ctx s0 ρ env e) (bd : res.bounded s.nvars)
    (rv : res.valid ctx s0 ρ) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs env e (.int (ev ρ' x)) ∧ bounded s'.nvars x :=
  numberVWith_sound D H wf h sem bd rv (fun hf => by cases hf)

theorem nonneg_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) {r : Row} {items rest : Items} (h : nonneg s r items = .ok ((), rest)) :
    0 ≤ ev ρ r := by
  unfold nonneg at h
  split at h
  · next hw => exact (isWord32_sound H hw).1
  · exact holds_iff.mp (entail_sound h ρ H.facts)

/-- A result taken where a word is needed: the expression has a value that stands for that word, and where the result is a word the value is one. -/
theorem wordV_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {env : List (String × Val)} {e : SExpr} {res : SRes} {x : Row × Sym} {items rest : Items}
    (h : wordV ctx deeper s res items = .ok (x, rest)) (sem : res.sem ctx s0 ρ env e) (bd : res.bounded s.nvars) (rv : res.valid ctx s0 ρ) :
    ∃ ρ' w v, Carried ctx s0 ρ s ρ' x.2 st ∧ bounded x.2.nvars x.1 ∧ ev ρ' x.1 = (w : Nat) ∧ w < W32 ∧ Value ctx.defs env e v ∧ v.asWord w ∧
      (res.isWord = true → v = .word w) := by
  have number : res.isWord = false → (do
        let (n, s) ← numberV ctx deeper s res
        nonneg s n
        pure (symLow s n W32i) : V (Row × Sym)) items = .ok (x, rest) →
      ∃ ρ' w v, Carried ctx s0 ρ s ρ' x.2 st ∧ bounded x.2.nvars x.1 ∧ ev ρ' x.1 = (w : Nat) ∧ w < W32 ∧ Value ctx.defs env e v ∧ v.asWord w ∧
        (res.isWord = true → v = .word w) := fun no h => by
    obtain ⟨⟨n, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨_, _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with e _; subst e
    obtain ⟨ρ1, c1, v, b⟩ := numberV_sound D H wf h1 sem bd rv
    have n0 := nonneg_sound c1.holds h2
    obtain ⟨lt, ρ2, c2, b2, e2⟩ := low_word c1.holds c1.wf b n0 rfl
    exact ⟨ρ2, _, _, c1.then c2, b2, e2, lt, v, ⟨n0, rfl⟩, fun hw => by rw [no] at hw; cases hw⟩
  cases res with
  | val v =>
    cases v with
    | word r =>
      have := V.pure_ok h; injection this with e _; subst e
      have small : ((ev ρ r).toNat : Int) = ev ρ r := Int.toNat_of_nonneg rv.1
      exact ⟨ρ, _, _, Carried.here H wf, bd, small.symm, by have := rv.2; unfold W32i at this; unfold W32; omega, sem, rfl, fun _ => rfl⟩
    | _ => exact number rfl h
  | _ => exact number rfl h

theorem wordBin_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {ρ : Nat → Int} {s s' : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {env : List (String × SVal)} (hb : EnvB s.nvars env)
    {op : String} {a b : SExpr} {x y res : SRes} {items rest : Items} (h : wordBin ctx deeper s op x y items = .ok ((res, s'), rest))
    (one : (x.isWord || y.isWord) = true)
    (sx : x.sem ctx s0 ρ (semEnv ctx s0 ρ env) a) (bx : x.bounded s.nvars) (vx : x.valid ctx s0 ρ)
    (sy : y.sem ctx s0 ρ (semEnv ctx s0 ρ env) b) (by' : y.bounded s.nvars) (vy : y.valid ctx s0 ρ) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.bin op a b) ∧ res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
  unfold wordBin at h
  obtain ⟨⟨ra, s1⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨ρ1, w1, v1, c1, b1, e1, lt1, val1, as1, is1⟩ := wordV_sound D H wf h1 sx bx vx
  have env1 := semEnv_agree (ctx := ctx) (s0 := s0) hb c1.agree
  have sy1 := SRes.sem_agree sy by' hb c1.agree
  have by1 := SRes.bounded_mono c1.mono by'
  have vy1 := SRes.valid_agree by' c1.agree vy
  -- a word that comes out
  have done : ∀ {ρ2 : Nat → Int} {s2 : Sym} {w : Nat} {r : Row × Sym}, Carried ctx s0 ρ s ρ2 s2 st → GotWord ctx s0 ρ2 s2 st w r →
      Value ctx.defs (semEnv ctx s0 ρ env) (.bin op a b) (.word w) → (res, s') = (.val (.word r.1), r.2) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.bin op a b) ∧ res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
    intro ρ2 s2 w r c2 got v e
    obtain ⟨lt, ρ3, c3, b3, e3⟩ := got
    injection e with e4 e5; subst e4 e5
    refine ⟨ρ3, c2.then c3, ?_, b3, ?_⟩
    · simp only [SRes.sem, semv, e3, Int.toNat_natCast]
      rw [← semEnv_agree hb (c2.then c3).agree]; exact v
    · simp only [SRes.valid, SVal.valid, e3]; unfold W32 at lt; unfold W32i; omega
  dsimp only at h
  split at h
  · next hop =>
    obtain ⟨⟨n, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨r, _, h3, h⟩ := V.bind_ok h
    have hr := V.pure_ok h; injection hr with hr _
    have xw : x.isWord = true := by
      cases hx : x.isWord with
      | true => rfl
      | false =>
        rw [hx, Bool.false_or] at one
        cases y with
        | val v => cases v <;> simp only [SRes.isWord, Bool.false_eq_true] at one; simp only [numberV, numberVWith] at h2; exact (refuse_ok h2).elim
        | _ => simp [SRes.isWord] at one
    obtain ⟨ρ2, c2, vn, _⟩ := numberV_sound D c1.holds c1.wf h2 sy1 by1 vy1
    obtain ⟨w, got, hz⟩ := wordTurn_sound c2.holds c2.wf hop (bounded_mono c2.mono b1) (by rw [← ev_agree b1 c2.agree]; exact e1) lt1 h3
    rw [← env1] at vn
    exact done (c1.then c2) got (Value.bin (is1 xw ▸ val1) vn hz) hr
  · next hop =>
    obtain ⟨⟨rb, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨r, _, h3, h⟩ := V.bind_ok h
    have hr := V.pure_ok h; injection hr with hr _
    obtain ⟨ρ2, w2, v2, c2, b2, e2, lt2, val2, as2, is2⟩ := wordV_sound D c1.holds c1.wf h2 sy1 by1 vy1
    obtain ⟨w, got, hz⟩ := wordOp_sound c2.holds c2.wf (bounded_mono c2.mono b1) b2 (by rw [← ev_agree b1 c2.agree]; exact e1) e2 lt1 lt2 h3
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hop
    rw [← env1] at val2
    refine done (c1.then c2) got (Value.bin val1 val2 ?_) hr
    rw [binop_word as1 as2 ((Bool.or_eq_true _ _ ▸ one).imp (fun hx => ⟨_, is1 hx⟩) fun hy => ⟨_, is2 hy⟩) hop.1 hop.2]
    exact hz

theorem wordsOf_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {v : SVal} {len : Row} {res : SRes} {items rest : Items}
    (h : wordsOf v len s items = .ok ((res, s'), rest)) {mem : Nat → Byte} {a : Nat} (at_ : BytesAt ctx s0 ρ v mem a (ev ρ len).toNat)
    (vv : v.valid ctx s0 ρ) :
    res = .val (.words v) ∧ s' = s ∧ (SVal.words v).valid ctx s0 ρ ∧ builtin "words" [semv ctx s0 ρ v] = some (semv ctx s0 ρ (.words v)) := by
  unfold wordsOf at h
  split at h
  · next hc =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have e := ev_splitMod ρ len 4
    rw [ev_isConst (beq_iff_eq.mp hc), Int.add_zero] at e
    have hn : (ev ρ len).toNat = 4 * (ev ρ (Lin.splitMod len 4).1).toNat := by omega
    rw [hn] at at_
    exact ⟨rfl, rfl, ⟨vv, at_.words.1⟩, at_.words.2.1⟩
  · exact (refuse_ok h).elim

private theorem ofIntsLE_bytes (eb : Nat) (hpos : 0 < eb) : ∀ (ns : List Nat), (∀ x ∈ ns, x < 256 ^ eb) →
    ofIntsLE eb (ns.map fun n : Nat => Val.int (n : Int)) = some ((List.range (ns.length * eb)).map fun k => Val.int ((ns.getD (k / eb) 0 / 256 ^ (k % eb) % 256 : Nat) : Int))
  | [], _ => by simp [ofIntsLE]
  | a :: more, hlt => by
    have ha : a < 256 ^ eb := hlt a (List.mem_cons_self ..)
    have ih := ofIntsLE_bytes eb hpos more fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, ofIntsLE, Int.natCast_nonneg, Int.toNat_natCast, ha, and_self, ↓reduceIte, ih, Option.map_some, Option.some.injEq]
    have hlen : (a :: more).length * eb = eb + more.length * eb := by simp [Nat.succ_mul, Nat.add_comm]
    rw [hlen, List.range_add, List.map_append]
    congr 1
    · apply List.ext_getElem?
      intro j
      by_cases hj : j < eb
      · rw [List.getElem?_eq_getElem (by rw [bytesLE_len]; exact hj), bytesLE_getElem eb a j (by rw [bytesLE_len]; exact hj), List.getElem?_map, List.getElem?_range hj, Option.map_some]
        simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      · rw [List.getElem?_eq_none (by rw [bytesLE_len]; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      simp only [Function.comp_def, Nat.add_div_left _ hpos, Nat.add_mod_left]
      rfl

theorem ownCall_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {f : String} {vs : List SVal} {s s' : Sym} {res : SRes} {items rest : Items}
    {ρ : Nat → Int} {st : State} (h : ownCall ctx f vs s items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : ∀ v ∈ vs, v.bounded s.nvars) (hv : ∀ v ∈ vs, v.valid ctx s0 ρ) :
    ∃ ρ' v, res = .val v ∧ Carried ctx s0 ρ s ρ' s' st ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' ∧
      builtin f (vs.map (semv ctx s0 ρ)) = some (semv ctx s0 ρ' v) := by
  unfold ownCall at h
  split at h
  · next r =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    exact ⟨ρ, _, rfl, Carried.here H wf, hb _ (List.mem_singleton.mpr rfl), hv _ (List.mem_singleton.mpr rfl), rfl⟩
  · next r =>
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have r0 := nonneg_sound H h1
    obtain ⟨lt, ρ1, c1, b1, e1⟩ := low_word H wf (hb (.lin r) (List.mem_singleton.mpr rfl)) r0 rfl
    refine ⟨ρ1, .word (symLow s r W32i).1, rfl, c1, b1, ?_, ?_⟩
    · simp only [SVal.valid, e1]; unfold W32 at lt ⊢; unfold W32i; omega
    · simp only [List.map, semv, e1, Int.toNat_natCast, builtin, beq_self_eq_true, if_true, r0]
  · next r =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have hr := hv (.counter r) (List.mem_singleton.mpr rfl)
    refine ⟨ρ, _, rfl, Carried.here H wf, hb (.counter r) (List.mem_singleton.mpr rfl), hr, ?_⟩
    simp only [List.map, semv, builtin, beq_self_eq_true, ↓reduceIte]
  · next r =>
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have r0 := nonneg_sound H h1
    obtain ⟨ρ1, c1, e1, b1⟩ := symLow_sound H wf (hb (.lin r) (List.mem_singleton.mpr rfl)) (by decide : (0 : Int) < M64) r0
    have hlt : (ev ρ r).toNat % 2 ^ 64 < M64 := Nat.mod_lt _ (by decide)
    have he1' : ev ρ1 (symLow s r M64).1 = ((ev ρ r).toNat % 2 ^ 64 : Nat) := by rw [e1]; unfold M64; omega
    refine ⟨ρ1, .counter (symLow s r M64).1, rfl, c1, b1, ?_, ?_⟩
    · simp only [SVal.valid, he1']; omega
    · have hne : ("counter" == "word") = false := by decide
      simp only [List.map, semv, he1', Int.toNat_natCast, builtin, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, r0]
  · next r =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have hr := hv (.counter r) (List.mem_singleton.mpr rfl)
    obtain ⟨lt, ρ1, c1, b1, e1⟩ := low_word H wf (hb (.counter r) (List.mem_singleton.mpr rfl)) hr.1 rfl
    refine ⟨ρ1, .word (symLow s r W32i).1, rfl, c1, b1, ?_, ?_⟩
    · simp only [SVal.valid, e1]; unfold W32 at lt ⊢; unfold W32i; omega
    · have hne : ("lo" == "counter") = false := by decide
      simp only [List.map, semv, e1, Int.toNat_natCast, builtin, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · next r =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have hr := hv (.counter r) (List.mem_singleton.mpr rfl)
    obtain ⟨ρ1, c1, e1, b1⟩ := symQuot_sound H wf (hb (.counter r) (List.mem_singleton.mpr rfl)) (by decide : (0 : Int) < W32i) hr.1
    have h0 : 0 ≤ ev ρ r := hr.1
    have hlt : (ev ρ r).toNat / W32 < W32 := by have := hr.2; unfold M64 at this; unfold W32; omega
    have he1' : ev ρ1 (symQuot s r W32i).1 = ((ev ρ r).toNat / W32 : Nat) := by
      rw [e1, ← Int.toNat_of_nonneg h0]; rfl
    refine ⟨ρ1, .word (symQuot s r W32i).1, rfl, c1, b1, ?_, ?_⟩
    · simp only [SVal.valid, he1']; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt⟩
    · have hne1 : ("hi" == "counter") = false := by decide
      have hne2 : ("hi" == "lo") = false := by decide
      simp only [List.map, semv, he1', Int.toNat_natCast, builtin, hne1, hne2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · next r =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have hr := hv (.word r) (List.mem_singleton.mpr rfl)
    refine ⟨ρ, _, rfl, Carried.here H wf, hb (.word r) (List.mem_singleton.mpr rfl), trivial, ?_⟩
    have : ("number.of" == "word") = false := by decide
    simp only [List.map, semv, builtin, this, beq_self_eq_true, if_true, Bool.false_eq_true, if_false, Int.toNat_of_nonneg hr.1]
  · next r =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    have hr := hv (.counter r) (List.mem_singleton.mpr rfl)
    refine ⟨ρ, _, rfl, Carried.here H wf, hb (.counter r) (List.mem_singleton.mpr rfl), trivial, ?_⟩
    have hne1 : ("number.of" == "counter") = false := by decide
    have hne2 : ("number.of" == "lo") = false := by decide
    have hne3 : ("number.of" == "hi") = false := by decide
    simp only [List.map, semv, builtin, hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Int.toNat_of_nonneg hr.1]
  · next v =>
    cases hl : arrayLen ctx v with
    | none => simp only [hl] at h; exact (refuse_ok h).elim
    | some len =>
      simp only [hl] at h
      have vv := hv v (List.mem_singleton.mpr rfl)
      obtain ⟨e1, e2, vw, b⟩ := wordsOf_sound h (home_at H hl vv) vv
      subst e1 e2
      exact ⟨ρ, _, rfl, Carried.here H wf, hb v (List.mem_singleton.mpr rfl), vw, b⟩
  · next v =>
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    obtain ⟨vv, l, ws, el, ew⟩ := hv (.words v) (List.mem_singleton.mpr rfl)
    refine ⟨ρ, _, rfl, Carried.here H wf, hb (.words v) (List.mem_singleton.mpr rfl), vv, ?_⟩
    have : ("bytes_of" == "words") = false := by decide
    simp only [List.map, semv, el, ew, Option.getD_some, builtin, this, beq_self_eq_true, if_true, Bool.false_eq_true, if_false, ofWords_toWords ew, Option.map_some]
  · next sz xs =>
    cases hsz : Lin.isConst sz with
    | none => simp only [hsz] at h; exact (refuse_ok h).elim
    | some k =>
      simp only [hsz] at h
      split at h
      · next hk =>
        have hk4 : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by simp only [Bool.or_eq_true, beq_iff_eq] at hk; omega
        have heb : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 4 ∨ k.toNat = 8 := by omega
        have hpos : 0 < k.toNat := by omega
        obtain ⟨_, _, hchk, h⟩ := V.bind_ok h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with e1 e2; subst e1 e2
        have hxs : ∀ (l : List SVal) {it1 it2 : Items},
            checkBytes s'.facts (((256 ^ k.toNat : Nat) : Int) - 1) l it1 = .ok ((), it2) →
            ∃ ns : List Nat, ns.length = l.length ∧ (∀ x ∈ ns, x < 256 ^ k.toNat) ∧ semvList ctx s0 ρ l = ns.map fun n : Nat => Val.int (n : Int) := by
          intro l
          induction l with
          | nil => intro _ _ _; exact ⟨[], rfl, (fun _ m => nomatch m), rfl⟩
          | cons v more ih =>
            intro it1 it2 hc
            unfold checkBytes at hc
            cases v with
            | lin r =>
              obtain ⟨_, _, h1, hc⟩ := V.bind_ok hc
              obtain ⟨_, _, h2, hc⟩ := V.bind_ok hc
              have r0 : 0 ≤ ev ρ r := entail_sound h1 ρ H.facts
              have rtop : 0 ≤ ev ρ (Lin.sub (Lin.const (((256 ^ k.toNat : Nat) : Int) - 1)) r) := entail_sound h2 ρ H.facts
              rw [ev_sub, ev_const] at rtop
              obtain ⟨ns, hlen, hlt, hsem⟩ := ih hc
              refine ⟨(ev ρ r).toNat :: ns, by simp [hlen], fun x hx => ?_, by simp only [semvList, semv, List.map_cons, Int.toNat_of_nonneg r0, hsem]⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · exact hlt x hx
            | _ => exact (refuse_ok hc).elim
        obtain ⟨ns, hlen, hlt, hsem⟩ := hxs xs hchk
        have hxs_b : SVal.bounded s'.nvars (.items xs) := hb (.items xs) (by simp)
        have hxs_v : SVal.valid ctx s0 ρ (.items xs) := hv (.items xs) (by simp)
        have helem : ∀ j : Nat, j < xs.length → ∃ v : Nat, v < 256 ^ k.toNat ∧
            Value ctx.defs [("x", .int (j : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.index (.name "a") (.name "x")) (.int v) := fun j hj => by
          have hj' : j < ns.length := by omega
          have ha : Value ctx.defs [("x", .int (j : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.name "a") (.list (ns.map fun n : Nat => Val.int (n : Int))) := Value.name (by simp [List.lookup])
          have hi : Value ctx.defs [("x", .int (j : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.name "x") (.int (j : Int)) := Value.name (by simp [List.lookup])
          refine ⟨ns[j], hlt _ (List.getElem_mem hj'), Value.item ha hi (Int.natCast_nonneg _) ?_⟩
          rw [Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem hj']; rfl
        have hvalid : SVal.valid ctx s0 ρ (.made ["a"] [.items xs] "x" (.index (.name "a") (.name "x")) xs.length k.toNat) := by
          refine ⟨heb, ⟨hxs_v, trivial⟩, fun j hj => ?_⟩
          simpa only [semvList, List.zip_cons_cons, List.zip_nil_right, semv, hsem] using helem j hj
        refine ⟨ρ, _, rfl, Carried.here H wf, ⟨hxs_b, trivial⟩, hvalid, ?_⟩
        have ek : ev ρ sz = k := ev_isConst hsz
        have hle : ofIntsLE k.toNat (ns.map fun n : Nat => Val.int (n : Int)) = some ((List.range (ns.length * k.toNat)).map fun idx => Val.int ((ns.getD (idx / k.toNat) 0 / 256 ^ (idx % k.toNat) % 256 : Nat) : Int)) :=
          ofIntsLE_bytes k.toNat hpos ns hlt
        have hmade : madeBytes ctx.defs [("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] "x" (.index (.name "a") (.name "x")) xs.length k.toNat =
            (List.range (ns.length * k.toNat)).map fun idx => ns.getD (idx / k.toNat) 0 / 256 ^ (idx % k.toNat) % 256 := by
          unfold madeBytes; rw [← hlen]
          refine List.map_congr_left fun idx hidx => ?_
          have hlti : idx < ns.length * k.toNat := List.mem_range.mp hidx
          have hdiv : idx / k.toNat < ns.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlti)
          have ha' : Value ctx.defs [("x", .int ((idx / k.toNat : Nat) : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.name "a") (.list (ns.map fun n : Nat => Val.int (n : Int))) := Value.name (by simp [List.lookup])
          have hi' : Value ctx.defs [("x", .int ((idx / k.toNat : Nat) : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.name "x") (.int ((idx / k.toNat : Nat) : Int)) := Value.name (by simp [List.lookup])
          have hval : Value ctx.defs [("x", .int ((idx / k.toNat : Nat) : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.index (.name "a") (.name "x")) (.int ns[idx / k.toNat]) :=
            Value.item ha' hi' (Int.natCast_nonneg _) (by rw [Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem hdiv]; rfl)
          have hex : ∃ v : Nat, Value ctx.defs [("x", .int ((idx / k.toNat : Nat) : Int)), ("a", .list (ns.map fun n : Nat => Val.int (n : Int)))] (.index (.name "a") (.name "x")) (.int v) := ⟨_, hval⟩
          rw [dif_pos hex]
          have huniq : (hex.choose : Int) = (ns[idx / k.toNat] : Int) := Val.int.inj (Value.unique hex.choose_spec hval)
          have hnat : hex.choose = ns[idx / k.toNat] := Int.ofNat.inj huniq
          rw [hnat]; simp [List.getD, List.getElem?_eq_getElem hdiv]
        simp only [List.map, semv, semvList, ek, hsem, builtin, beq_self_eq_true, hk, Bool.and_self, ↓reduceIte, hle, Option.map_some,
          List.zip_cons_cons, List.zip_nil_right, hmade, Val.bytes, List.map_map, Function.comp_def]
      · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

mutual
private theorem findAnyMutCallIn_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {act m : SVal}, findAnyMutCallIn facts f args act = some m →
      act.bounded nvars → act.valid ctx s0 ρ →
      ∃ n' vs', m = .mutCall n' f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | .mutCall n' f' vs', m, h, hb, hv => by
    unfold findAnyMutCallIn at h
    by_cases hm : (f' == f && mutArgsPlainEq facts vs' args) = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, ha⟩ := hm
      exact ⟨n', vs', rfl, hb, hv, ha⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      exact findAnyMutCallInList_sound h hb hv.1
  | .put base _ _, m, h, hb, hv => by
    unfold findAnyMutCallIn at h
    exact findAnyMutCallIn_sound h hb.1 hv.1
  | .words base, m, h, hb, hv => by
    unfold findAnyMutCallIn at h
    exact findAnyMutCallIn_sound h hb hv.1
  | .lin _, _, h, _, _ | .region _, _, h, _, _ | .slice _ _ _, _, h, _, _ | .bool _, _, h, _, _
  | .made _ _ _ _ _ _, _, h, _, _ | .inRun _, _, h, _, _ => by
    unfold findAnyMutCallIn at h; cases h

private theorem findAnyMutCallInList_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {vs : List SVal} {m : SVal}, findAnyMutCallInList facts f args vs = some m →
      SVal.boundedList nvars vs → SVal.validList ctx s0 ρ vs →
      ∃ n' vs', m = .mutCall n' f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | [], _, h, _, _ => by unfold findAnyMutCallInList at h; cases h
  | v :: more, m, h, hb, hv => by
    unfold findAnyMutCallInList at h
    cases h1 : findAnyMutCallIn facts f args v with
    | some m1 =>
      simp only [h1, Option.some.injEq] at h; subst h
      exact findAnyMutCallIn_sound h1 hb.1 hv.1
    | none =>
      simp only [h1] at h
      exact findAnyMutCallInList_sound h hb.2 hv.2
end

private theorem findMutCallInSpec_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {sp : List SFact} {m : SVal}, findMutCallInSpec facts f args sp = some m →
      (∀ sf ∈ sp, sf.bounded nvars) → (∀ sf ∈ sp, sf.holds ctx s0 ρ) →
      ∃ n' vs', m = .mutCall n' f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | [], _, h, _, _ => by unfold findMutCallInSpec at h; cases h
  | .value c _ :: more, m, h, hb, hv | .word c _ :: more, m, h, hb, hv => by
    unfold findMutCallInSpec at h
    have hbc := (hb _ (List.mem_cons_self ..)).1
    have hvc := (hv _ (List.mem_cons_self ..)).1
    cases h1 : findAnyMutCallInList facts f args c.args with
    | some m1 =>
      simp only [h1, Option.some.injEq] at h; subst h
      exact findAnyMutCallInList_sound h1 (SVal.boundedList_iff.mpr hbc) (SVal.validList_iff.mpr hvc)
    | none =>
      simp only [h1] at h
      exact findMutCallInSpec_sound h (fun sf msf => hb sf (List.mem_cons_of_mem _ msf)) (fun sf msf => hv sf (List.mem_cons_of_mem _ msf))
  | .same a b :: more, m, h, hb, hv => by
    unfold findMutCallInSpec at h
    have ⟨hba, hbb⟩ := hb _ (List.mem_cons_self ..)
    have ⟨hva, hvb, _⟩ := hv _ (List.mem_cons_self ..)
    cases h1 : findAnyMutCallInList facts f args a.args with
    | some m1 =>
      simp only [h1, Option.some.injEq] at h; subst h
      exact findAnyMutCallInList_sound h1 (SVal.boundedList_iff.mpr hba) (SVal.validList_iff.mpr hva)
    | none =>
      simp only [h1] at h
      cases h2 : findAnyMutCallInList facts f args b.args with
      | some m2 =>
        simp only [h2, Option.some.injEq] at h; subst h
        exact findAnyMutCallInList_sound h2 (SVal.boundedList_iff.mpr hbb) (SVal.validList_iff.mpr hvb)
      | none =>
        simp only [h2] at h
        exact findMutCallInSpec_sound h (fun sf msf => hb sf (List.mem_cons_of_mem _ msf)) (fun sf msf => hv sf (List.mem_cons_of_mem _ msf))
  | .definedNat c _ :: more, m, h, hb, hv => by
    unfold findMutCallInSpec at h
    have hbc := hb _ (List.mem_cons_self ..)
    have hvc := (hv _ (List.mem_cons_self ..)).1
    cases h1 : findAnyMutCallInList facts f args c.args with
    | some m1 =>
      simp only [h1, Option.some.injEq] at h; subst h
      exact findAnyMutCallInList_sound h1 (SVal.boundedList_iff.mpr hbc) (SVal.validList_iff.mpr hvc)
    | none =>
      simp only [h1] at h
      exact findMutCallInSpec_sound h (fun sf msf => hb sf (List.mem_cons_of_mem _ msf)) (fun sf msf => hv sf (List.mem_cons_of_mem _ msf))
  | .neq _ :: more, m, h, hb, hv => by
    unfold findMutCallInSpec at h
    exact findMutCallInSpec_sound h (fun sf msf => hb sf (List.mem_cons_of_mem _ msf)) (fun sf msf => hv sf (List.mem_cons_of_mem _ msf))

private theorem findWitnessedMutCall_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {f : String} {args : List SVal} {m : SVal}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : findWitnessedMutCall s f args = some m) :
    ∃ n' vs', m = .mutCall n' f vs' ∧ m.bounded s.nvars ∧ m.valid ctx s0 ρ ∧
      mutArgsPlainEq s.facts vs' args = true := by
  unfold findWitnessedMutCall at h
  dsimp only at h
  split at h
  · next m1 h1 =>
    injection h with h; subst h
    obtain ⟨q, mq, h1⟩ := List.exists_of_findSome?_eq_some h1
    obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some h1
    cases y with
    | num _ | words _ => cases hy
    | value v st' =>
      have mv : (v, st') ∈ q.values s.facts false := List.mem_filterMap.mpr ⟨.value v st', my, rfl⟩
      obtain ⟨_, valid, w, _⟩ := Piece.values_sound mv H.facts (H.pieces.good q mq)
      exact findAnyMutCallIn_sound hy (w (wf.pieces q mq)).1 valid
    | made l by_ st' =>
      cases by_ with
      | none => cases hy
      | some gvs =>
        obtain ⟨g, vs⟩ := gvs
        obtain ⟨hf, hall⟩ := Option.filter_eq_some_iff.mp hy
        have mv : (.mutCall (l.n * l.eb) g vs, st') ∈ q.values s.facts false :=
          List.mem_filterMap.mpr ⟨.made l (some (g, vs)) st', my, by simp [hall]⟩
        obtain ⟨_, valid, w, _⟩ := Piece.values_sound mv H.facts (H.pieces.good q mq)
        exact findAnyMutCallIn_sound hf (w (wf.pieces q mq)).1 valid
  · cases h2 : findMutCallInSpec s.facts f args s.spec with
    | some m2 =>
      simp only [h2, Option.some.injEq] at h; subst h
      exact findMutCallInSpec_sound h2 wf.spec H.spec
    | none =>
      simp only [h2] at h
      obtain ⟨⟨v, mv, o⟩, hmem, hf3⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨_, _, _, hval, _, _, _, _, _⟩ := H.mutBytes v mv o hmem
      exact findAnyMutCallIn_sound hf3 (wf.mutBytes v mv o hmem).2.1 hval

/-! ### What is read of a list made thing by thing, and of an array -/

theorem splitMod_const {x : Row} {m k : Int} (pos : 0 < m) (h : Lin.isConst (Lin.splitMod x m).2 = some k) : 0 ≤ k ∧ k < m := by
  have e : k = x.constant % m := by
    unfold Lin.isConst at h
    split at h
    · injection h with h; exact h.symm
    · cases h
  rw [e]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ pos⟩

/-- A result that is a value or a use of a definition, right for one expression, is right for every one with the same value. -/
theorem SRes.sem_same {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {res : SRes} {env env' : List (String × Val)} {e e' : SExpr} {n : Int}
    (num : match res with | .val _ | .tail _ _ => True | _ => False) (sem : res.sem ctx s0 ρ env e)
    (h : Value ctx.defs env e (.int n)) (h' : Value ctx.defs env' e' (.int n)) : res.sem ctx s0 ρ env' e' := by
  cases res with
  | val v => have := Value.unique sem h; simp only [SRes.sem, this]; exact h'
  | tail c hi =>
    refine ⟨fun x => ⟨fun hx => ?_, fun hc => ?_⟩, sem.2⟩
    · rw [Value.unique hx h']; exact (sem.1 _).mp h
    · rw [CallValue.unique hc ((sem.1 _).mp h)]; exact h'
  | _ => exact num.elim

/-- Thing `q` of a list made thing by thing: it is within the list, and what comes out is right for every expression that has the value which the text gives. -/
theorem thing_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {s : Sym} {l : Each} {q : Row} {r : SRes × Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : thing deeper s l q items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars l.env) (hv : EnvV ctx s0 ρ l.env) (bq : bounded s.nvars q)
    (all : ∀ j : Nat, j < l.n → ev ρ q = j → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) :
    ∃ (j v : Nat) (ρ' : Nat → Int), ev ρ q = j ∧ j < l.n ∧ v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ Carried ctx s0 ρ s ρ' r.2 st ∧ r.1.bounded r.2.nvars ∧ r.1.valid ctx s0 ρ' ∧
      ∀ {env : List (String × Val)} {e : SExpr}, Value ctx.defs env e (.int v) → r.1.sem ctx s0 ρ' env e := by
  unfold thing at h
  obtain ⟨_, _, e1, h⟩ := V.bind_ok h
  obtain ⟨_, _, e2, h⟩ := V.bind_ok h
  obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
  have p1 := entail_sound e1 ρ H.facts
  have p2 := entail_sound e2 ρ H.facts
  rw [ev_sub, ev_const] at p2
  obtain ⟨j, ej⟩ : ∃ j : Nat, ev ρ q = j := ⟨_, (Int.toNat_of_nonneg p1).symm⟩
  have lt : j < l.n := by omega
  obtain ⟨N, small, elem⟩ := all j lt ej
  let s0' := if (Lin.isConst q).isSome then s else { s with facts := q :: Lin.sub (Lin.const ((l.n : Int) - 1)) q :: s.facts }
  have c0 : Carried ctx s0 ρ s ρ s0' st := by
    dsimp only [s0']; split
    · exact Carried.here H wf
    · exact carried_addFacts (Carried.here H wf) (rows := [_, _])
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact p1
                       · rw [List.mem_singleton.mp m, holds_iff, ev_sub, ev_const]; exact p2)
        (fun f m => by rcases List.mem_cons.mp m with rfl | m; · exact bq
                       · rw [List.mem_singleton.mp m]; exact bounded_sub (bounded_const _ _) bq)
  have envb : EnvB s0'.nvars ((l.x, .lin q) :: l.env) := fun kv hkv => by
    have hnv : s0'.nvars = s.nvars := by dsimp only [s0']; split <;> rfl
    rw [hnv]
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact bq
    · exact hb kv hkv
  have envv : EnvV ctx s0 ρ ((l.x, .lin q) :: l.env) := fun kv hkv => by
    rcases List.mem_cons.mp hkv with rfl | hkv
    · trivial
    · exact hv kv hkv
  obtain ⟨ρ1, c1, sem, bd, vd⟩ := D.text h1 c0.holds c0.wf envb envv
  have env : semEnv ctx s0 ρ1 ((l.x, .lin q) :: l.env) = (l.x, .int (j : Int)) :: semEnv ctx s0 ρ l.env := by
    rw [← semEnv_agree envb c1.agree]
    show (l.x, semv ctx s0 ρ (.lin q)) :: semEnv ctx s0 ρ l.env = _
    simp only [semv, ej]
  rw [env] at sem
  cases v with
  | list _ | bit _ => exact (refuse_ok h).elim
  | val v => cases V.pure_ok h; exact ⟨j, N, ρ1, ej, lt, small, elem, c0.then c1, bd, vd, fun h' => SRes.sem_same trivial sem elem h'⟩
  | tail c hi =>
    cases V.pure_ok h
    have cv : CallValue ctx s0 ρ1 c (.int N) := (sem.1 _).mp elem
    exact ⟨j, N, ρ1, ej, lt, small, elem, c0.then c1, bd, vd,
      fun h' => SRes.sem_same (res := .tail c (some (256 ^ l.eb))) trivial ⟨sem.1, fun b hb => ⟨N, by injection hb with hb; subst hb; exact small, cv⟩⟩ elem h'⟩

/-- `asFresh` changes only an error string, never an accepted proof. -/
theorem asFresh_ok {α : Type} {m : V α} {items : Items} {r : α × Items} (h : asFresh m items = .ok r) : m items = .ok r := by
  unfold asFresh at h
  cases e : m items with
  | error _ => rw [e] at h; cases h
  | ok _ => rw [e] at h; exact h

/-- Bytes of one thing of such a list: a part of what the text says of it. -/
theorem readThing_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {mem : Nat → Byte} {l : Each} {st : State} {i size : Nat} {s : Sym} {q : Row} {r : Row × Sym}
    {items rest : Items} {ρ : Nat → Int} {a : Nat}
    (h : readThing ctx deeper s l q i size items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hsz : i + size ≤ l.eb) (heb : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8)
    (hb : EnvB s.nvars l.env) (hv : EnvV ctx s0 ρ l.env) (bq : bounded s.nvars q)
    (things : ∀ j : Nat, j < l.n → ev ρ q = j → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ ∀ m : Nat, m < size → (mem (a + m)).val = v / 256 ^ (i + m) % 256) :
    (∃ j : Nat, ev ρ q = j ∧ j < l.n) ∧ Got ctx s0 ρ s st (load mem a size) r := by
  unfold readThing at h
  obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨⟨w, s2⟩, _, h2, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with h3 _; subst h3
  obtain ⟨j, N, ρ1, ej, lt, small, elem, c1, bd, vd, sem⟩ := thing_sound D h1 H wf hb hv bq fun j hj ej => let ⟨v, a, b, _⟩ := things j hj ej; ⟨v, a, b⟩
  refine ⟨⟨j, ej, lt⟩, ?_⟩
  obtain ⟨N', _, elem', bytes⟩ := things j lt ej
  have same : N' = N := by have := Value.unique elem' elem; injection this with this; exact Int.ofNat.inj this
  subst same
  obtain ⟨ρ2, c2, val, b2⟩ := numberVWith_sound D c1.holds c1.wf (asFresh_ok h2) (sem elem) bd vd fun _ => ⟨N', elem⟩
  have e2 : ev ρ2 w = N' := by have := Value.unique val elem; injection this
  have big : N' < 256 ^ 8 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
  let top := Lin.sub (Lin.const ((256 ^ l.eb : Nat) - 1)) w
  let fs := (if plain s2.facts w then [] else [w]) ++ (if plain s2.facts top then [] else [top])
  have hfs : ∀ f ∈ fs, f = w ∨ f = top := fun f hf => by
    rcases List.mem_append.mp hf with h1 | h2
    · split at h1
      · cases h1
      · exact Or.inl (List.mem_singleton.mp h1)
    · split at h2
      · cases h2
      · exact Or.inr (List.mem_singleton.mp h2)
  let s3 := if fs.isEmpty then s2 else { s2 with facts := fs ++ s2.facts }
  have c3 : Carried ctx s0 ρ2 s2 ρ2 s3 st := by
    dsimp only [s3]; split
    · exact Carried.here c2.holds c2.wf
    · exact carried_addFacts (Carried.here c2.holds c2.wf) (rows := fs)
        (fun f m => by rcases hfs f m with rfl | rfl; · rw [holds_iff, e2]; omega
                       · rw [holds_iff, ev_sub, ev_const, e2]; omega)
        (fun f m => by rcases hfs f m with rfl | rfl; · exact b2
                       · exact bounded_sub (bounded_const _ _) b2)
  have : load mem a size = N' / 256 ^ i % 256 ^ size := load_bytes _ _ _ _ fun m hm => by rw [bytes m hm, Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [this]
  have hnv : s3.nvars = s2.nvars := by dsimp only [s3]; split <;> rfl
  exact ((c1.then c2).then c3).got (partOf_sound c3.holds c3.wf (hnv ▸ b2) e2 big (by omega))

/-- Bytes of such a list, of one thing or of several: each byte is that of the thing it belongs to. -/
theorem readMade_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {mem : Nat → Byte} {l : Each} {st : State} (heb : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) :
    ∀ (fuel : Nat) {size : Nat} {s : Sym} {k : Row} {r : Row × Sym} {items rest : Items} {ρ : Nat → Int} {a : Nat},
    readMade ctx deeper l fuel s k size items = .ok (r, rest) → Holds ctx s0 ρ s st → WF ctx s → 0 < size → EnvB s.nvars l.env → EnvV ctx s0 ρ l.env → bounded s.nvars k →
    (∀ j i m : Nat, j < l.n → i < l.eb → m < size → ev ρ k + m = (l.eb * j + i : Nat) → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ (mem (a + m)).val = v / 256 ^ i % 256) →
    Got ctx s0 ρ s st (load mem a size) r
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => (refuse_ok h).elim
  | fuel + 1, size, s, k, r, items, rest, ρ, a, h, H, wf, pos, hb, hv, hk, thing => by
    unfold readMade at h
    dsimp only at h
    vsplit at h
    · exact (refuse_ok h).elim
    next c hr =>
    have epos : 0 < l.eb := by omega
    have hc := splitMod_const (by omega) hr
    have split := ev_splitMod ρ k (l.eb : Int)
    rw [ev_isConst hr] at split
    have bq : bounded s.nvars (Lin.splitMod k (l.eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hk)
    generalize (Lin.splitMod k (l.eb : Int)).1 = q at split bq h
    obtain ⟨i, rfl⟩ : ∃ i : Nat, c = i := ⟨_, (Int.toNat_of_nonneg hc.1).symm⟩
    rw [Int.toNat_natCast] at h
    -- so many bytes of the first of them
    have first : ∀ {size' : Nat}, size' ≤ size → 0 < size' → i + size' ≤ l.eb → ∀ j : Nat, j < l.n → ev ρ q = j →
        ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ ∀ m : Nat, m < size' → (mem (a + m)).val = v / 256 ^ (i + m) % 256 := fun {size'} le pos' hs j hj ej => by
      have place : ∀ m : Nat, ev ρ k + m = (l.eb * j + (i + m) : Nat) := fun m => by rw [split, ej]; push_cast; omega
      obtain ⟨v, small, elem, _⟩ := thing j (i + 0) 0 hj (by omega) (by omega) (place 0)
      refine ⟨v, small, elem, fun m hm => ?_⟩
      obtain ⟨v', _, elem', hb'⟩ := thing j (i + m) m hj (by omega) (by omega) (place m)
      have := Value.unique elem elem'; injection this with this; rw [Int.ofNat.inj this]; exact hb'
    vsplit at h
    · next le => exact (readThing_sound D h H wf (by omega) heb hb hv bq (first (Nat.le_refl _) pos (by omega))).2
    · next gt =>
      obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨y, s2⟩, _, h2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h3 _; subst h3
      obtain ⟨_, ρ1, c1, bx, ex⟩ := readThing_sound D h1 H wf (by omega) heb hb hv bq (first (by omega) (by omega) (by omega))
      obtain ⟨ρ2, c2, by_, ey⟩ := readMade_sound D heb fuel (a := a + (l.eb - i)) h2 c1.holds c1.wf (by omega) (hb.mono c1.mono) (hv.agree hb c1.agree)
        (bounded_add (bounded_mono c1.mono hk) (bounded_const _ _)) fun j i' m hj hi' hm e => by
          rw [ev_add, ev_const, ← ev_agree hk c1.agree] at e
          obtain ⟨v, small, elem, hb'⟩ := thing j i' (l.eb - i + m) hj hi' (by omega) (by rw [← e]; push_cast; omega)
          exact ⟨v, small, by unfold Each.elem at elem ⊢; rw [← semEnv_agree hb c1.agree]; exact elem, by rw [Nat.add_assoc]; exact hb'⟩
      refine ⟨ρ2, c1.then c2, bounded_add (bounded_mono c2.mono bx) (bounded_scale _ by_), ?_⟩
      dsimp only at ex ey ⊢
      have whole := load_add mem (l.eb - i) a (size - (l.eb - i))
      rw [show l.eb - i + (size - (l.eb - i)) = size by omega] at whole
      rw [ev_add, ev_scale, ← ev_agree bx c2.agree, ex, ey, whole, Int.natCast_add, Int.natCast_mul]

/-- Some bytes of an array, one after the other, as a number: where `mem` holds them from `a` on, the number that stands there. -/
theorem readArray_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {mem : Nat → Byte} {v : SVal} {st : State} {s : Sym} {o : Row} {size : Nat} {x : Row × Sym} {items rest : Items}
    {ρ : Nat → Int} {a : Nat} (h : readArray ctx deeper s v o size items = .ok (x, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bo : bounded s.nvars o)
    (valid : v.valid ctx s0 ρ)
    (so : ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ j : Nat, j < size → ∀ i : Nat, (i : Int) = ev ρ o + j → ∀ c, bs[i]? = some c → (mem (a + j)).val = c) :
    Got ctx s0 ρ s st (load mem a size) x := by
  unfold readArray at h
  cases hl : v.list? ctx with
  | some l =>
    simp only [hl] at h
    obtain ⟨heb, ve, be, hn, things⟩ := SVal.list?_sound hl valid
    obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes hn valid
    rcases Nat.eq_zero_or_pos size with rfl | pos
    · exact (refuse_ok h).elim
    refine readMade_sound D heb size h H wf pos (be bv) ve bo fun j i m hj hi hm e => ?_
    obtain ⟨w, small, elem, bytes⟩ := things j hj
    exact ⟨w, small, elem, so bs hs m hm _ e.symm _ (bytes bs hs i hi)⟩
  | none =>
  cases hg : givenWord ctx v o size with
  | none => simp only [hl, hg] at h; exact readMutBytes_sound E size h H wf bv bo valid so
  | some bk =>
    obtain ⟨base, k, r⟩ := bk
    simp only [hl, hg] at h
    obtain ⟨eo, hr, n, hn, hv⟩ := givenWord_spec (s0 := s0) (ρ := ρ) hg
    have same : load mem a size = load s0.mem (s0.reg base + (4 * k + r)) size := by
      rw [load_bytes mem size a (load s0.mem (s0.reg base + (4 * k + r)) size) fun j hj => ?_, Nat.mod_eq_of_lt (load_lt_pow256 _ _ _)]
      rw [so _ hv j hj (4 * k + r + j) (by omega) (s0.mem (s0.reg base + (4 * k + r) + j)).val (by
        rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, ← Nat.add_assoc (s0.reg base)]), load_byteAt_gen size _ j s0.mem hj]
    rw [same]
    exact wordPart_sound h H wf hr

/-- One byte of an array: it is within that, and the number is what it is. -/
theorem readArray_byte {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {v : SVal} {st : State} {s s' : Sym} {o b : Row} {items rest : Items} {ρ : Nat → Int}
    (h : readArray ctx deeper s v o 1 items = .ok ((b, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bo : bounded s.nvars o) (valid : v.valid ctx s0 ρ) :
    ∃ bs z, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ bs[(ev ρ o).toNat]? = some z ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧ ev ρ' b = (z : Int) := by
  unfold readArray at h
  cases hl : v.list? ctx with
  | some l =>
    simp only [hl] at h
    obtain ⟨heb, ve, be, hn, things⟩ := SVal.list?_sound hl valid
    obtain ⟨bs, hlen, small, hs⟩ := SVal.mut_bytes hn valid
    unfold readMade at h
    dsimp only at h
    vsplit at h
    · exact (refuse_ok h).elim
    next c hr =>
    have hc := splitMod_const (by omega) hr
    have split := ev_splitMod ρ o (l.eb : Int)
    rw [ev_isConst hr] at split
    have bq : bounded s.nvars (Lin.splitMod o (l.eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact bo)
    generalize (Lin.splitMod o (l.eb : Int)).1 = q at split bq h
    vsplit at h
    · -- the thing that has this byte
      let mem : Nat → Byte := fun k => if h : k < bs.length then ⟨bs[k], small _ (List.getElem_mem h)⟩ else 0
      obtain ⟨⟨j, ej, lt⟩, ρ', c', b', e'⟩ := readThing_sound D (mem := mem) (a := (ev ρ o).toNat) h H wf (by omega) heb (be bv) ve bq fun j hj ej => by
        obtain ⟨w, sm, elem, bytes⟩ := things j hj
        refine ⟨w, sm, elem, fun m hm => ?_⟩
        have at_ := bytes bs hs (c.toNat + m) (by omega)
        rw [show l.eb * j + (c.toNat + m) = (ev ρ o).toNat + m by rw [split, ej]; omega] at at_
        obtain ⟨hk, hb⟩ := List.getElem?_eq_some_iff.mp at_
        show (if h : _ then _ else _ : Byte).val = _
        rw [dif_pos hk]; exact hb
      have hmul : (l.eb : Int) * (j : Int) = ((l.eb * j : Nat) : Int) := (Int.natCast_mul l.eb j).symm
      have o0 : 0 ≤ ev ρ o := by rw [split, ej, hmul]; omega
      have hk : (ev ρ o).toNat < bs.length := by
        have : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ lt
        rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at this
        rw [hlen, split, ej, hmul]; omega
      refine ⟨bs, bs[(ev ρ o).toNat], hs, o0, List.getElem?_eq_getElem hk, ρ', c', b', ?_⟩
      rw [e']; simp only [load, Nat.mul_zero, Nat.add_zero, mem, dif_pos hk]
    · omega
  | none =>
  cases hg : givenWord ctx v o 1 with
  | none =>
    simp only [hl, hg, readMutBytes] at h
    obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h2; injection this with e _; injection e with e1 e2; subst e1 e2
    have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
    obtain ⟨bs, hs, i0, ρ1, c1, bb, z, hz, eb⟩ := readMutByte_sound E h1 H wf bv bo valid
    exact ⟨bs, z, hs, i0, hz, ρ1, c1, bounded_add bb (bounded_scale _ (bounded_const _ _)), by rw [ev_add, ev_scale, ev_const, eb]; omega⟩
  | some bk =>
    obtain ⟨base, k, r⟩ := bk
    simp only [hl, hg] at h
    obtain ⟨eo, hr, n, hn, hv⟩ := givenWord_spec (s0 := s0) (ρ := ρ) hg
    obtain ⟨ρ', c, b', e⟩ := wordPart_sound h H wf hr
    refine ⟨_, _, hv, by omega, by rw [eo, Int.toNat_natCast, List.getElem?_map, List.getElem?_range (by omega)]; rfl, ρ', c, b', ?_⟩
    rw [e]; simp only [load, Nat.mul_zero, Nat.add_zero]

private theorem SVal.bytes_small {ctx : Ctx} {s0 : State} {ρ : Nat → Int} :
    ∀ {v : SVal} {bs : List Nat}, v.isByteArray = true → v.valid ctx s0 ρ → semv ctx s0 ρ v = .bytes bs → ∀ b ∈ bs, b < 256
  | .region k, bs, _, _, hs => by
    simp only [semv] at hs; split at hs
    · have h := Val.bytes_inj hs; subst h; intro b hb
      simp only [runBytes, List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; exact (s0.mem _).isLt
    · have h := Val.bytes_inj hs; subst h; intro _ m; nomatch m
  | .slice k off len, bs, _, _, hs => by
    simp only [semv] at hs; split at hs
    · have h := Val.bytes_inj hs; subst h; intro b hb
      simp only [sliceBytes, List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; exact (s0.mem _).isLt
    · have h := Val.bytes_inj hs; subst h; intro _ m; nomatch m
  | .inRun w, bs, _, _, hs => by
    simp only [semv] at hs; split at hs
    · have h := Val.bytes_inj hs; subst h; intro b hb
      simp only [List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; exact (s0.mem _).isLt
    · have h := Val.bytes_inj hs; subst h; intro _ m; nomatch m
  | .put base o x, bs, _, hv, hs => by
    simp only [SVal.valid] at hv; obtain ⟨hvb, hrest⟩ := hv
    cases hml : mutValLen ctx base with
    | none => simp only [hml] at hrest
    | some n =>
      obtain ⟨bs0, _, sm0, hs0⟩ := SVal.mut_bytes hml hvb
      simp only [hml] at hrest
      simp only [semv, hs0, Val.bytes] at hs
      have hset : bs = bs0.set (ev ρ o).toNat (ev ρ x).toNat := by
        have hmap : bs.map (fun b : Nat => Val.int (b : Int)) = (bs0.set (ev ρ o).toNat (ev ρ x).toNat).map (fun b : Nat => Val.int (b : Int)) := by
          rw [List.map_set, Int.toNat_of_nonneg hrest.2.2.1]; exact Val.list.inj hs.symm
        exact Val.bytes_inj (by simp only [Val.bytes, hmap])
      rw [hset]; intro b hb
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      by_cases he : k = (ev ρ o).toNat
      · subst he; rw [List.getElem_set_self]; omega
      · rw [List.getElem_set_ne (Ne.symm he)]; exact sm0 _ (List.getElem_mem (by rw [List.length_set] at hk; exact hk))
  | .mutCall len f args, bs, _, hv, hs => by
    obtain ⟨_, _, sm, hs'⟩ := SVal.mut_bytes (n := len) rfl hv
    rw [Val.bytes_inj (hs.symm.trans hs')]; exact sm
  | .made ns vs x b n eb, bs, _, hv, hs => by
    obtain ⟨_, _, sm, hs'⟩ := SVal.mut_bytes (n := n * eb) rfl hv
    rw [Val.bytes_inj (hs.symm.trans hs')]; exact sm
  | .lin _, _, hba, _, _ | .bool _, _, hba, _, _ | .word _, _, hba, _, _ | .counter _, _, hba, _, _ | .words _, _, hba, _, _ | .items _, _, hba, _, _ => by cases hba

private theorem readMade_bounds {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {l : Each} (heb : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8)
    {bs : List Nat} (hlen : bs.length = l.n * l.eb) (small : ∀ b ∈ bs, b < 256) :
    ∀ (fuel : Nat) {ρ : Nat → Int} {s : Sym} {st : State} {k : Row} {size : Nat} {x : Row × Sym} {items rest : Items},
    readMade ctx deeper l fuel s k size items = .ok (x, rest) → Holds ctx s0 ρ s st → WF ctx s → 0 < size →
    EnvB s.nvars l.env → EnvV ctx s0 ρ l.env → bounded s.nvars k →
    (∀ j : Nat, j < l.n → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ ∀ m : Nat, m < l.eb → bs[l.eb * j + m]? = some (v / 256 ^ m % 256)) →
    0 ≤ ev ρ k ∧ (ev ρ k).toNat + size ≤ bs.length
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by unfold readMade at h; exact (refuse_ok h).elim
  | fuel + 1, ρ, s, st, k, size, x, items, rest, h, H, wf, pos, hb, hv, hk, things => by
    unfold readMade at h; dsimp only at h
    vsplit at h
    · exact (refuse_ok h).elim
    next c hr =>
    have hc := splitMod_const (by omega) hr
    have hsp := ev_splitMod ρ k (l.eb : Int)
    rw [ev_isConst hr] at hsp
    have bq : bounded s.nvars (Lin.splitMod k (l.eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hk)
    let mem : Nat → Byte := fun idx => if h : idx < bs.length then ⟨bs[idx], small _ (List.getElem_mem h)⟩ else 0
    have hmk : ∀ (sz : Nat), c.toNat + sz ≤ l.eb → ∀ j : Nat, j < l.n → ev ρ (Lin.splitMod k (l.eb : Int)).1 = j →
        ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧ ∀ m : Nat, m < sz → (mem ((ev ρ k).toNat + m)).val = v / 256 ^ (c.toNat + m) % 256 := fun sz hsz j hj ej => by
      obtain ⟨w, sm, elem, bytes⟩ := things j hj
      refine ⟨w, sm, elem, fun m hm => ?_⟩
      have at_ := bytes (c.toNat + m) (by omega)
      have hmul : (l.eb : Int) * (j : Int) = ((l.eb * j : Nat) : Int) := (Int.natCast_mul l.eb j).symm
      rw [show l.eb * j + (c.toNat + m) = (ev ρ k).toNat + m by rw [hsp, ej, hmul]; omega] at at_
      obtain ⟨hidx, hb'⟩ := List.getElem?_eq_some_iff.mp at_
      show (if h : _ then _ else _ : Byte).val = _
      rw [dif_pos hidx]; exact hb'
    vsplit at h
    · next hle =>
      obtain ⟨⟨j, ej, lt⟩, _, _, _, _⟩ := readThing_sound D (mem := mem) (a := (ev ρ k).toNat) h H wf (by omega) heb hb hv bq (hmk size (by omega))
      have hmul : (l.eb : Int) * (j : Int) = ((l.eb * j : Nat) : Int) := (Int.natCast_mul l.eb j).symm
      have hbound : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ lt
      rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at hbound
      rw [hlen, hsp, ej, hmul]; omega
    · next hgt =>
      obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s2⟩, _, h2, _⟩ := V.bind_ok h
      obtain ⟨⟨j, ej, lt⟩, ρ1, c1, _, _⟩ := readThing_sound D (mem := mem) (a := (ev ρ k).toNat) h1 H wf (by omega) heb hb hv bq (hmk (l.eb - c.toNat) (by omega))
      have hmul : (l.eb : Int) * (j : Int) = ((l.eb * j : Nat) : Int) := (Int.natCast_mul l.eb j).symm
      have hk0 : 0 ≤ ev ρ k := by rw [hsp, ej, hmul]; omega
      have ih := readMade_bounds D heb hlen small fuel h2 c1.holds c1.wf (by omega) (hb.mono c1.mono) (hv.agree hb c1.agree)
        (bounded_add (bounded_mono c1.mono hk) (bounded_const _ _)) fun j' hj' => by
          obtain ⟨w, sm, elem, bytes⟩ := things j' hj'
          exact ⟨w, sm, by unfold Each.elem at elem ⊢; rw [← semEnv_agree hb c1.agree]; exact elem, bytes⟩
      rw [ev_add, ev_const, ← ev_agree hk c1.agree] at ih
      omega

private theorem readMutBytes_bounds {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {v : SVal} :
    ∀ (size : Nat) {ρ : Nat → Int} {s : Sym} {st : State} {o : Row} {x : Row × Sym} {items rest : Items},
    readMutBytes ctx s v o size items = .ok (x, rest) → Holds ctx s0 ρ s st → WF ctx s → 0 < size →
    v.bounded s.nvars → bounded s.nvars o → v.valid ctx s0 ρ →
    ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ (ev ρ o).toNat + size ≤ bs.length
  | 0, _, _, _, _, _, _, _, _, _, _, pos, _, _, _ => by omega
  | size + 1, ρ, s, st, o, x, items, rest, h, H, wf, _, bv, bo, valid => by
    unfold readMutBytes at h
    obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s2⟩, _, h2, _⟩ := V.bind_ok h
    obtain ⟨bs, hs, o0, ρ1, c1, _, _, hz, _⟩ := readMutByte_sound E h1 H wf bv bo valid
    cases size with
    | zero => exact ⟨bs, hs, o0, by have := (List.getElem?_eq_some_iff.mp hz).1; omega⟩
    | succ size' =>
      obtain ⟨bs2, hs2, _, hlen2⟩ := readMutBytes_bounds E (size' + 1) h2 c1.holds c1.wf (Nat.succ_pos _)
        (SVal.bounded_mono c1.mono bv) (bounded_add (bounded_mono c1.mono bo) (bounded_const _ _)) ((SVal.valid_agree bv c1.agree).mp valid)
      rw [← semv_agree bv c1.agree, hs] at hs2
      have := Val.bytes_inj hs2; subst this
      rw [ev_add, ev_const, ← ev_agree bo c1.agree] at hlen2
      exact ⟨bs, hs, o0, by omega⟩

private theorem readArray_le {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {v : SVal} {st : State}
    {s s' : Sym} {o b : Row} {size : Nat} {items rest : Items} {ρ : Nat → Int}
    (h : readArray ctx deeper s v o size items = .ok ((b, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (pos : 0 < size)
    (hba : v.isByteArray = true) (bv : v.bounded s.nvars) (bo : bounded s.nvars o) (valid : v.valid ctx s0 ρ) :
    ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧
      ∃ w : Nat, w < 256 ^ size ∧ ev ρ' b = (w : Int) ∧ ∀ j < size, bs[(ev ρ o).toNat + j]? = some (w / 256 ^ j % 256) := by
  have hbnd : ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ 0 ≤ ev ρ o ∧ (ev ρ o).toNat + size ≤ bs.length := by
    have h' := h; unfold readArray at h'
    cases hl : v.list? ctx with
    | some l =>
      simp only [hl] at h'
      obtain ⟨heb, ve, be, hn, things⟩ := SVal.list?_sound hl valid
      obtain ⟨bs, hlen, sm, hs⟩ := SVal.mut_bytes hn valid
      have := readMade_bounds D heb hlen sm size h' H wf pos (be bv) ve bo fun j hj => by
        obtain ⟨w, smw, elem, bytes⟩ := things j hj; exact ⟨w, smw, elem, fun m hm => bytes bs hs m hm⟩
      exact ⟨bs, hs, this.1, this.2⟩
    | none =>
      cases hg : givenWord ctx v o size with
      | some bk =>
        obtain ⟨base, k, r⟩ := bk
        obtain ⟨eo, hr, n, hn, hv⟩ := givenWord_spec (s0 := s0) (ρ := ρ) hg
        exact ⟨_, hv, by omega, by simp [List.length_map, List.length_range]; omega⟩
      | none =>
        simp only [hl, hg] at h'
        exact readMutBytes_bounds E size h' H wf pos bv bo valid
  obtain ⟨bs, hs, o0, hlen⟩ := hbnd
  have sm := SVal.bytes_small hba valid hs
  let mem : Nat → Byte := fun k => if h : k < bs.length then ⟨bs[k], sm _ (List.getElem_mem h)⟩ else 0
  have got := readArray_sound E D (mem := mem) (a := (ev ρ o).toNat) h H wf bv bo valid fun bs' hs' j _ i hi c hc => by
    have := Val.bytes_inj (hs.symm.trans hs'); subst this
    obtain ⟨hidx, hbv⟩ := List.getElem?_eq_some_iff.mp hc
    have : (ev ρ o).toNat + j = i := by omega
    show (if h : _ then _ else _ : Byte).val = c
    rw [this, dif_pos hidx]; exact hbv
  obtain ⟨ρ', c', bb, eb⟩ := got
  refine ⟨bs, hs, o0, ρ', c', bb, load mem (ev ρ o).toNat size, load_lt mem (ev ρ o).toNat size, eb, fun j hj => ?_⟩
  have hidx : (ev ρ o).toNat + j < bs.length := by omega
  have hlb := load_byteAt_gen size (ev ρ o).toNat j mem hj
  simp only [mem, dif_pos hidx] at hlb
  rw [List.getElem?_eq_getElem hidx, ← hlb]

theorem readWord_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {s : Sym} {v : SVal} {i : Row} {x : Row × Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readWord ctx deeper s v i items = .ok (x, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bi : bounded s.nvars i)
    (valid : (SVal.words v).valid ctx s0 ρ) :
    0 ≤ ev ρ i ∧ ∃ w ws, GotWord ctx s0 ρ s st w x ∧ semv ctx s0 ρ (.words v) = .list ws ∧ ws[(ev ρ i).toNat]? = some (.word w) := by
  unfold readWord at h
  obtain ⟨_, _, h0, h⟩ := V.bind_ok h
  obtain ⟨_, _, h1, h⟩ := V.bind_ok h
  obtain ⟨_, _, h2, h⟩ := V.bind_ok h
  have o0 := entail_sound h0 ρ H.facts
  have i0 := entail_sound h1 ρ H.facts
  have i1 := entail_sound h2 ρ H.facts
  cases hl : arrayLen ctx v with
  | none => simp only [hl, Option.getD_none, ev_sub, ev_const, ev_scale] at i1; omega
  | some len =>
  simp only [hl, Option.getD_some, ev_sub, ev_const, ev_scale] at i1
  -- the array, and where these bytes stand in it
  obtain ⟨l, hr, br, vr, bo, at_⟩ : ∃ l, arrayLen ctx v.partOf.1 = some l ∧ v.partOf.1.bounded s.nvars ∧ v.partOf.1.valid ctx s0 ρ ∧ bounded s.nvars v.partOf.2 ∧
      BytesAt ctx s0 ρ v (home ctx s0 ρ v.partOf.1).1 ((home ctx s0 ρ v.partOf.1).2 + (ev ρ v.partOf.2).toNat) (ev ρ len).toNat := by
    have whole := home_at H hl valid.1
    cases v with
    | slice r off n =>
      obtain ⟨⟨base, l⟩, hreg, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact ⟨l.row, by simp only [SVal.partOf, arrayLen, hreg, Option.map_some], trivial, trivial, bv.1, by simpa only [SVal.partOf, home, hreg, Option.elim] using bytesAt_slice hreg⟩
    | _ => exact ⟨len, hl, bv, valid.1, bounded_const _ _, by simpa only [SVal.partOf, ev_const, Int.toNat_zero, Nat.add_zero] using whole⟩
  obtain ⟨m, hm⟩ := at_.fours valid
  rw [hm] at at_
  have got := readArray_sound E D (mem := (home ctx s0 ρ v.partOf.1).1) (a := (home ctx s0 ρ v.partOf.1).2 + (ev ρ v.partOf.2).toNat + 4 * (ev ρ i).toNat) h H wf br
    (bounded_add bo (bounded_scale _ bi)) vr fun bs hs j _ i' hi c hc => by
      have e := Val.bytes_inj (hs.symm.trans (home_at H hr vr)); subst e
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ hc)
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      rw [ev_add, ev_scale] at hi
      rw [List.getElem_range, show (home ctx s0 ρ v.partOf.1).2 + (ev ρ v.partOf.2).toNat + 4 * (ev ρ i).toNat + j = (home ctx s0 ρ v.partOf.1).2 + i' by omega]
  refine ⟨i0, _, _, ⟨load_lt _ _ 4, got⟩, at_.words.2.2, ?_⟩
  rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some]

/-- Where one unknown that stands for each thing of a list is shown to be a number of its many bytes, every thing is one. -/
theorem everyThing_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {s : Sym} {l : Each} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : everyThing ctx deeper s l items = .ok ((), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars l.env) (hv : EnvV ctx s0 ρ l.env) :
    ∀ j : Nat, j < l.n → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v := fun j hj => by
  unfold everyThing at h
  dsimp only at h
  obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨⟨w, s2⟩, _, h2, h⟩ := V.bind_ok h
  obtain ⟨_, _, g1, g2⟩ := V.bind_ok h
  have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
  have new' : ev (fun k => if k = s.nvars then (j : Int) else ρ k) (Lin.var s.nvars) = j := by rw [ev_var]; simp
  obtain ⟨ag, H1, wf1⟩ := bumpFresh H wf (j : Int) [Lin.var s.nvars, Lin.sub (Lin.const ((l.n : Int) - 1)) (Lin.var s.nvars)] []
    (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; · exact bv
                    · rw [List.mem_singleton.mp hf]; exact bounded_sub (bounded_const _ _) bv)
    (fun _ hf => nomatch hf)
    (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; · rw [holds_iff, new']; exact Int.natCast_nonneg _
                    · rw [List.mem_singleton.mp hf, holds_iff, ev_sub, ev_const, new']; omega)
    (fun _ hf => nomatch hf)
  have envb : EnvB (s.nvars + 1) ((l.x, .lin (Lin.var s.nvars)) :: l.env) := fun kv hkv => by
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact bv
    · exact SVal.bounded_mono (Nat.le_succ _) (hb kv hkv)
  have envv : EnvV ctx s0 (fun k => if k = s.nvars then (j : Int) else ρ k) ((l.x, .lin (Lin.var s.nvars)) :: l.env) := fun kv hkv => by
    rcases List.mem_cons.mp hkv with rfl | hkv
    · trivial
    · exact (hv.agree hb ag) kv hkv
  obtain ⟨ρ1, c1, sem, bd, vd⟩ := D.text h1 H1 wf1 envb envv
  obtain ⟨ρ2, c2, val, b2⟩ := numberVWith_sound D c1.holds c1.wf h2 sem bd vd (fun h => by cases h)
  have q1 := entail_sound g1 ρ2 c2.holds.facts
  have q2 := entail_sound g2 ρ2 c2.holds.facts
  rw [ev_sub, ev_const] at q2
  have env : semEnv ctx s0 ρ1 ((l.x, .lin (Lin.var s.nvars)) :: l.env) = (l.x, .int (j : Int)) :: semEnv ctx s0 ρ l.env := by
    rw [← semEnv_agree envb c1.agree, semEnv_agree hb ag]
    show (l.x, semv ctx s0 _ (.lin (Lin.var s.nvars))) :: semEnv ctx s0 _ l.env = _
    simp only [semv, new']
  rw [env] at val
  dsimp only at q1 q2
  have q1 : 0 ≤ ev ρ2 w := q1
  exact ⟨(ev ρ2 w).toNat, by omega, by unfold Each.elem; rw [Int.toNat_of_nonneg q1]; exact val⟩

/-- What a use of a definition gives, where that is found to be a list: it is a value, and the use has it. -/
theorem listV_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {c : SCall} (hc : c.bounded s.nvars) (hcv : c.valid ctx s0 ρ) {r : Option SVal × Sym} {items rest : Items} (h : listV ctx deeper s c items = .ok (r, rest)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' r.2 st ∧ ∀ v, r.1 = some v → CallValue ctx s0 ρ' c (semv ctx s0 ρ' v) ∧ v.bounded r.2.nvars ∧ v.valid ctx s0 ρ' := by
  unfold listV at h
  have whole : ∀ {n : Nat} {args : List SVal}, (SVal.mutCall n c.f args).valid ctx s0 ρ → semvList ctx s0 ρ args = semvList ctx s0 ρ c.args →
      CallValue ctx s0 ρ c (semv ctx s0 ρ (.mutCall n c.f args)) := fun {n args} hmV ha => by
    obtain ⟨_, hfd⟩ := hmV
    unfold CallValue
    cases hd : findDef ctx.defs c.f with
    | none => simp [hd] at hfd
    | some d =>
      simp only [hd] at hfd ⊢
      obtain ⟨_, bs, _, _, hval_body⟩ := hfd
      rw [semv, mutCallBytes_eq hd hval_body, ← semvList_eq, ← ha]
      exact hval_body
  cases hfw : findWitnessedMutCall s c.f c.args with
  | some m =>
    simp only [hfw] at h
    cases V.pure_ok h
    obtain ⟨n', vs', rfl, hmB, hmV, ha⟩ := findWitnessedMutCall_sound H wf hfw
    exact ⟨ρ, Carried.here H wf, fun v e => by injection e with e; subst e; exact ⟨whole hmV (mutArgsPlainEq_sound H.facts ha), hmB, hmV⟩⟩
  | none =>
    simp only [hfw] at h
    by_cases hn : native c.f = true
    · simp only [hn, ↓reduceIte] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, nofun⟩
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : findDef ctx.defs c.f with
    | none => simp only [hd] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, nofun⟩
    | some d =>
      simp only [hd] at h
      by_cases hne : (d.params.length != c.args.length) = true
      · simp only [hne, ↓reduceIte] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, nofun⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : thingByThing d.body with
      | some parts =>
        obtain ⟨x, b, n, eb⟩ := parts
        simp only [ht] at h
        obtain ⟨_, _, h1, h⟩ := V.bind_ok h
        cases V.pure_ok h
        have hm : madeBy ctx c.f c.args = some ⟨d.params.zip c.args, x, b, n, eb⟩ := by
          simp only [madeBy, hn, Bool.false_eq_true, ↓reduceIte, hd, hne, ht, Option.map_some]
        have valid := (made_whole hm hcv (everyThing_sound D h1 H wf (madeBy_bounded hm hc) (madeBy_valid hm hcv))).1
        exact ⟨ρ, Carried.here H wf, fun v e => by injection e with e; subst e; exact ⟨whole valid rfl, SVal.boundedList_iff.mpr hc, valid⟩⟩
      | none =>
        simp only [ht] at h
        split at h
        · obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
          obtain ⟨ρ1, c1, sem, bd, vd⟩ := D.text h1 H wf (EnvB.zip d.params c.args hc) (EnvV.zip d.params c.args hcv)
          cases v with
          | val v =>
            cases V.pure_ok h
            exact ⟨ρ1, c1, fun w e => by injection e with e; subst e; exact ⟨by unfold CallValue; simp only [hd]; rw [← semEnv_zip]; exact sem, bd, vd⟩⟩
          | _ => exact (refuse_ok h).elim
        · cases V.pure_ok h; exact ⟨ρ, Carried.here H wf, nofun⟩

/-- A result taken as one of the things a definition is used with: the expression has that value. -/
theorem argumentV_sound {ctx : Ctx} {s0 : State} {deeper : Deeper} (D : DeeperSound ctx s0 deeper)
    {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {env : List (String × Val)} {e : SExpr} {res : SRes} {v : SVal} {s' : Sym} {items rest : Items}
    (h : argumentV ctx deeper s res items = .ok ((v, s'), rest)) (sem : res.sem ctx s0 ρ env e) (bd : res.bounded s.nvars)
    (rv : res.valid ctx s0 ρ) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs env e (semv ctx s0 ρ' v) ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' := by
  cases res with
  | list _ | bit _ => simp only [argumentV] at h; exact (refuse_ok h).elim
  | val w =>
    simp only [argumentV] at h
    cases V.pure_ok h
    exact ⟨ρ, Carried.here H wf, sem, bd, rv⟩
  | tail c hi =>
    simp only [argumentV] at h
    obtain ⟨⟨r, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, is⟩ := listV_sound D H wf bd rv h1
    cases r with
    | some w =>
      cases V.pure_ok h
      obtain ⟨cv, b, va⟩ := is _ rfl
      exact ⟨ρ1, c1, (sem.1 _).mpr ((CallValue_agree bd c1.agree _).mpr cv), b, va⟩
    | none =>
      obtain ⟨⟨x, s2⟩, _, e1, h⟩ := V.bind_ok h
      cases V.pure_ok h
      have bd1 : c.bounded s1.nvars := fun v m => SVal.bounded_mono c1.mono (bd v m)
      obtain ⟨ρ2, c2, cv, b⟩ := heldFor_sound D c1.holds c1.wf bd1 ((SCall.valid_agree bd c1.agree).mp rv)
        ⟨(fun hf => by cases hf), fun b hb => let ⟨n, lt, hn⟩ := sem.2 b hb; ⟨n, lt, (CallValue_agree bd c1.agree _).mp hn⟩⟩ e1
      exact ⟨ρ2, c1.then c2, (sem.1 _).mpr ((CallValue_agree bd c1.agree _).mpr ((CallValue_agree bd1 c2.agree _).mpr cv)), b, trivial⟩

/-- Thing `o` of a value: that is what the expression means that indexes it. -/
theorem indexV_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper} (D : DeeperSound ctx s0 deeper) {ρ : Nat → Int} {s : Sym} {st : State} {v : SVal} {o : Row}
    {r : SRes × Sym} {items rest : Items} (h : indexV ctx deeper s v o items = .ok (r, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (bv : v.bounded s.nvars) (bo : bounded s.nvars o)
    (valid : v.valid ctx s0 ρ) {env : List (String × Val)} {a i : SExpr} (va : Value ctx.defs env a (semv ctx s0 ρ v)) (vi : Value ctx.defs env i (.int (ev ρ o))) :
    ∃ ρ', Carried ctx s0 ρ s ρ' r.2 st ∧ r.1.sem ctx s0 ρ' env (.index a i) ∧ r.1.bounded r.2.nvars ∧ r.1.valid ctx s0 ρ' := by
  have arr : (match (v.list? ctx).filter (·.eb == 1) with
      | some l => thing deeper s l o
      | none => do
        let (b, s) ← readArray ctx deeper s v o 1
        pure (.val (.lin b), s) : V (SRes × Sym)) items = .ok (r, rest) →
      ∃ ρ', Carried ctx s0 ρ s ρ' r.2 st ∧ r.1.sem ctx s0 ρ' env (.index a i) ∧ r.1.bounded r.2.nvars ∧ r.1.valid ctx s0 ρ' := fun h => by
    cases hl : (v.list? ctx).filter (·.eb == 1) with
    | some l =>
      simp only [hl] at h
      obtain ⟨hl, one⟩ := Option.filter_eq_some_iff.mp hl
      have one : l.eb = 1 := by simpa using one
      obtain ⟨_, ve, be, hn, things⟩ := SVal.list?_sound hl valid
      obtain ⟨j, w, ρ', ej, lt, small, elem, c, bd, vd, sem⟩ := thing_sound D h H wf (be bv) ve bo fun j hj _ => let ⟨w, a, b, _⟩ := things j hj; ⟨w, a, b⟩
      obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes hn valid
      obtain ⟨w', _, elem', bytes⟩ := things j lt
      have same : w' = w := by have := Value.unique elem' elem; injection this with this; exact Int.ofNat.inj this
      subst same
      have b := bytes bs hs 0 (by omega)
      rw [one] at b small
      rw [Nat.one_mul, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using small)] at b
      exact ⟨ρ', c, sem (Value.index (hs ▸ va) vi (by omega) (by rw [ej, Int.toNat_natCast]; exact b)), bd, vd⟩
    | none =>
      simp only [hl] at h
      obtain ⟨⟨b, s3⟩, _, e3, h⟩ := V.bind_ok h
      cases V.pure_ok h
      obtain ⟨bs, z, hs, o0, hz, ρ3, c3, hb3, eb⟩ := readArray_byte E D e3 H wf bv bo valid
      refine ⟨ρ3, c3, ?_, hb3, trivial⟩
      simp only [SRes.sem, semv, eb]
      exact Value.index (hs ▸ va) vi o0 hz
  unfold indexV at h
  cases v with
  | items l =>
    cases hk : (constOf s.facts o).bind fun k => if 0 ≤ k then l[k.toNat]? else none with
    | none => simp only [hk] at h; exact (refuse_ok h).elim
    | some w =>
      simp only [hk] at h
      cases V.pure_ok h
      obtain ⟨k, hc, hk⟩ := Option.bind_eq_some_iff.mp hk
      split at hk
      · next h0 =>
        have ek := constOf_sound hc ρ H.facts
        have m := List.mem_of_getElem? hk
        refine ⟨ρ, Carried.here H wf, ?_, SVal.boundedList_iff.mp bv w m, SVal.validList_iff.mp valid w m⟩
        simp only [SRes.sem, semv, semvList_eq] at va ⊢
        exact Value.item va vi (by rw [ek]; exact h0) (by rw [ek, List.getElem?_map, hk]; rfl)
      · cases hk
  | words v =>
    obtain ⟨⟨w, s3⟩, _, hw, h⟩ := V.bind_ok h
    cases V.pure_ok h
    obtain ⟨i0, z, ws, ⟨lt, ρ3, c3, bw, ew⟩, hws, hz⟩ := readWord_sound E D hw H wf bv bo valid
    refine ⟨ρ3, c3, ?_, bw, ?_⟩
    · simp only [SRes.sem, semv, ew, Int.toNat_natCast]
      exact Value.item (hws ▸ va) vi i0 hz
    · simp only [SRes.valid, SVal.valid, ew]; unfold W32 at lt; unfold W32i; omega
  | _ => exact arr h

/-- A use of a definition that reads one whole thing of a list made thing by thing has that thing as its value. -/
theorem wholeThing_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {f : String} {vs : List SVal} {l : Each} {q : Row} {n : Nat} (h : wholeThing ctx f vs = some (l, q))
    (ho : own.contains f = false) (hb : ∀ v ∈ vs, v.bounded n) (hv : ∀ v ∈ vs, v.valid ctx s0 ρ) {env : List (String × Val)} {args : SExpr}
    (ha : Values ctx.defs env args (vs.map (semv ctx s0 ρ))) :
    EnvB n l.env ∧ EnvV ctx s0 ρ l.env ∧ bounded n q ∧ (∀ j : Nat, j < l.n → ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) ∧
      ∀ j v : Nat, ev ρ q = j → j < l.n → l.elem ctx s0 ρ j v → Value ctx.defs env (.call f args) (.int v) := by
  unfold wholeThing at h
  cases vs with
  | nil => simp at h
  | cons v rest =>
    cases rest with
    | nil => simp at h
    | cons v2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at h
      | nil =>
        cases v2 with
        | lin off =>
          obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.mp h
          by_cases hn : native f = true
          · simp only [hn, ↓reduceIte] at h; cases h
          simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
          have hlen : (f == "len") = false := by simp only [native, Bool.or_eq_true, not_or] at hn; simp_all
          cases hd : findDef ctx.defs f with
          | none => simp only [hd] at h; cases h
          | some d =>
            simp only [hd] at h
            split at h
            · next hc =>
              injection h with h; injection h with h1 h2; subst h1 h2
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨hr, hrem⟩ := hc
              have valid := hv v (by simp)
              obtain ⟨heb, ve, be, hml, things⟩ := SVal.list?_sound hl valid
              obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes hml valid
              refine ⟨be (hb v (by simp)), ve, Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hb (.lin off) (by simp)), fun j hj => let ⟨w, a, b, _⟩ := things j hj; ⟨w, a, b⟩, fun j w ej lt el => ?_⟩
              unfold isLeReadDef at hr
              split at hr
              · next b o hp =>
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hr
                obtain ⟨⟨hne, _⟩, hbody⟩ := hr
                obtain ⟨w', small, el', bytes⟩ := things j lt
                have same : w' = w := by have := Value.unique el' el; injection this with this; exact Int.ofNat.inj this
                subst same
                have hoff : ev ρ off = ((l'.eb * j : Nat) : Int) := by rw [ev_splitMod ρ off (l'.eb : Int), ev_isConst hrem, Int.add_zero, ej, Int.natCast_mul]
                refine (Value.call hlen ho hd (by simp [hp]) ha _).mpr ?_
                have read := leReadExpr_sound (defs := ctx.defs) hne (bs := bs) (off := l'.eb * j) (w := w') (l'.eb - 1) fun i hi => bytes bs hs i (by omega)
                rw [show l'.eb - 1 + 1 = l'.eb by omega, Nat.mod_eq_of_lt small] at read
                simp only [hp, hbody, List.map, List.zip, List.zipWith, hs, semv, hoff]
                exact read
              · cases hr
            · cases h
        | _ => simp at h

/-- An operation on two numbers gives a number, or true or false, if anything. -/
theorem binop_ints (op : String) (a b : Int) : (binop op (.int a) (.int b)).elim True Val.isScalar := by
  simp only [binop, apply_ite (fun o : Option Val => o.elim True Val.isScalar), Option.elim_some, Option.elim_none, Val.isScalar, ite_self]

theorem binop_not_list (op : String) (a b : Int) (ls : List Val) : binop op (.int a) (.int b) ≠ some (.list ls) := fun h => by
  have := binop_ints op a b; rw [h] at this; exact this

theorem binop_not_word (op : String) (a b : Int) (w : Nat) : binop op (.int a) (.int b) ≠ some (.word w) := fun h => by
  have := binop_ints op a b; rw [h] at this; exact this

theorem binop_not_counter (op : String) (a b : Int) (w : Nat) : binop op (.int a) (.int b) ≠ some (.counter w) := fun h => by
  have := binop_ints op a b; rw [h] at this; exact this

theorem evalBin_sval_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {op : String} {a b : Int} {v : SVal}
    (h : binop op (.int a) (.int b) = some (semv ctx s0 ρ v)) : v.valid ctx s0 ρ := by
  cases v with
  | made _ _ _ _ _ _ => exact (binop_not_list op a b _ h).elim
  | inRun w =>
    simp only [semv] at h
    cases ho : ctx.contract.outs[w]? with
    | none => simp only [ho] at h; exact (binop_not_list op a b _ h).elim
    | some _ => simp only [ho] at h; exact (binop_not_list op a b _ h).elim
  | put base pv vv =>
    simp only [semv] at h
    cases hs : semv ctx s0 ρ base with
    | list ls => simp only [hs] at h; exact (binop_not_list op a b _ h).elim
    | _ => simp only [hs] at h; exact (binop_not_list op a b _ h).elim
  | mutCall _ _ _ => exact (binop_not_list op a b _ h).elim
  | word r => exact absurd h (binop_not_word op a b _)
  | counter r => exact absurd h (binop_not_counter op a b _)
  | words v =>
    simp only [semv] at h
    split at h <;> exact (binop_not_list op a b _ h).elim
  | items _ => exact (binop_not_list op a b _ h).elim
  | _ => trivial

theorem applyPuts_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List Row} {n nv : Nat}
    (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ (ps : List SVal) {cur mv' : SVal} {bs : List Nat} {items rest : Items},
    applyPuts facts n cur ps items = .ok (mv', rest) →
    mutValLen ctx cur = some n → cur.bounded nv → cur.valid ctx s0 ρ →
    semv ctx s0 ρ cur = .bytes bs → bs.length = n →
    (∀ p ∈ ps, p.bounded nv) →
    ∃ bs', putAll (bs.map fun b : Nat => Val.int b) (ps.map (semv ctx s0 ρ)) = some (bs'.map fun b : Nat => Val.int b) ∧
      semv ctx s0 ρ mv' = .bytes bs' ∧ bs'.length = n ∧ mv'.bounded nv ∧ mv'.valid ctx s0 ρ
  | [], cur, mv', bs, items, rest, h, _, hbc, hvc, hsem, hblen, _ => by
    simp only [applyPuts] at h
    have hp := V.pure_ok h; injection hp with hm _; subst hm
    exact ⟨bs, rfl, hsem, hblen, hbc, hvc⟩
  | .lin io :: .lin vo :: ps, cur, mv', bs, items, rest, h, hml, hbc, hvc, hsem, hblen, hbp => by
    simp only [applyPuts] at h
    obtain ⟨_, _, g1, h⟩ := V.bind_ok h
    obtain ⟨_, _, g2, h⟩ := V.bind_ok h
    obtain ⟨_, _, g3, h⟩ := V.bind_ok h
    obtain ⟨_, _, g4, h⟩ := V.bind_ok h
    have p1 := entail_sound g1 ρ hf
    have p2 := entail_sound g2 ρ hf
    have p3 := entail_sound g3 ρ hf
    have p4 := entail_sound g4 ρ hf
    simp only [ev_sub, ev_const] at p2 p4
    have hbio : bounded nv io := hbp (.lin io) (List.mem_cons_self ..)
    have hbvo : bounded nv vo := hbp (.lin vo) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hbp' : ∀ p ∈ ps, p.bounded nv := fun p mp => hbp p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mp))
    have hcur' : SVal.valid ctx s0 ρ (.put cur io vo) := by
      simp only [SVal.valid, hml]; exact ⟨hvc, p1, by omega, p3, by omega⟩
    have hsem' : semv ctx s0 ρ (.put cur io vo) = .bytes (bs.set (ev ρ io).toNat (ev ρ vo).toNat) := by
      simp only [semv, hsem, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg p3]
    obtain ⟨bs', hpa, hs', hl', hb', hv'⟩ :=
      applyPuts_sound hf ps h hml ⟨hbc, hbio, hbvo⟩ hcur' hsem' (by rw [List.length_set]; exact hblen) hbp'
    refine ⟨bs', ?_, hs', hl', hb', hv'⟩
    simp only [List.map_cons, semv, putAll, List.length_map, hblen]
    have hcond : 0 ≤ ev ρ io ∧ (ev ρ io).toNat < n := ⟨p1, by omega⟩
    rw [ite_eq_left hcond, ← Int.toNat_of_nonneg p3, ← List.map_set]
    exact hpa
  | [.lin _], _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .region _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .counter _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .counter _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .slice _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .bool _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .made _ _ _ _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .inRun _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .put _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .mutCall _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .region _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .slice _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .bool _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .made _ _ _ _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .inRun _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .put _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .mutCall _ _ _ :: _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim

/-- A list of rows `rs`, each bounded in `[0, 256^eb)`, wrapped as `SVal.made` with `eb ∈ {1, 2, 4, 8}`,
is well-formed and denotes the little-endian bytes of its elements. -/
theorem madeItems_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv eb : Nat} {rs : List Row}
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbd : ∀ r ∈ rs, bounded nv r)
    (hlo : ∀ r ∈ rs, 0 ≤ ev ρ r)
    (hhi : ∀ r ∈ rs, (ev ρ r).toNat < 256 ^ eb) :
    let v := SVal.made ["a"] [.items (rs.map .lin)] "x" (.index (.name "a") (.name "x")) rs.length eb
    v.bounded nv ∧ v.valid ctx s0 ρ ∧
    semv ctx s0 ρ v = .bytes ((List.range (rs.length * eb)).map fun idx =>
      (ev ρ (rs.getD (idx / eb) (Lin.const 0))).toNat / 256 ^ (idx % eb) % 256) := by
  have hpos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> decide
  have hb_list : ∀ {l : List Row}, (∀ r ∈ l, bounded nv r) → SVal.boundedList nv (l.map .lin) := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons r t ih => intro h; exact ⟨h r (List.mem_cons_self ..), ih (fun x mx => h x (List.mem_cons_of_mem _ mx))⟩
  have hv_list : ∀ {l : List Row}, SVal.validList ctx s0 ρ (l.map .lin) := by
    intro l; induction l with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih⟩
  have hsem : semvList ctx s0 ρ (rs.map .lin) = rs.map fun r => Val.int (ev ρ r) := by
    rw [semvList_eq, List.map_map]; rfl
  have helem : ∀ j : Nat, j < rs.length → ∃ v : Nat, v < 256 ^ eb ∧
      Value ctx.defs [("x", .int (j : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.index (.name "a") (.name "x")) (.int v) := fun j hj => by
    have hr := List.getElem_mem hj
    have ha : Value ctx.defs [("x", .int (j : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.name "a") (.list (rs.map fun r => Val.int (ev ρ r))) := Value.name (by simp [List.lookup])
    have hi : Value ctx.defs [("x", .int (j : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.name "x") (.int (j : Int)) := Value.name (by simp [List.lookup])
    have heq : ((ev ρ rs[j]).toNat : Int) = ev ρ rs[j] := Int.toNat_of_nonneg (hlo _ hr)
    refine ⟨(ev ρ rs[j]).toNat, hhi _ hr, Value.item ha hi (Int.natCast_nonneg _) ?_⟩
    rw [Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, heq]
  refine ⟨⟨hb_list hbd, trivial⟩, ⟨heb, ⟨hv_list, trivial⟩, fun j hj => ?_⟩, ?_⟩
  · simpa only [semvList, List.zip_cons_cons, List.zip_nil_right, semv, hsem] using helem j hj
  · simp only [semv, semvList, List.zip_cons_cons, List.zip_nil_right, hsem]
    congr 1; unfold madeBytes
    refine List.map_congr_left fun idx hidx => ?_
    have hlti : idx < rs.length * eb := List.mem_range.mp hidx
    have hdiv : idx / eb < rs.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlti)
    obtain ⟨v, _, hval⟩ := helem (idx / eb) hdiv
    have hval' : Value ctx.defs [("x", .int ((idx / eb : Nat) : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.index (.name "a") (.name "x")) (.int (ev ρ rs[idx / eb]).toNat) := by
      have hr := List.getElem_mem hdiv
      have ha' : Value ctx.defs [("x", .int ((idx / eb : Nat) : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.name "a") (.list (rs.map fun r => Val.int (ev ρ r))) := Value.name (by simp [List.lookup])
      have hi' : Value ctx.defs [("x", .int ((idx / eb : Nat) : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.name "x") (.int ((idx / eb : Nat) : Int)) := Value.name (by simp [List.lookup])
      refine Value.item ha' hi' (Int.natCast_nonneg _) ?_
      rw [Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem hdiv, Option.map_some, Int.toNat_of_nonneg (hlo _ hr)]
    have hex : ∃ v : Nat, Value ctx.defs [("x", .int ((idx / eb : Nat) : Int)), ("a", .list (rs.map fun r => Val.int (ev ρ r)))] (.index (.name "a") (.name "x")) (.int v) := ⟨_, hval'⟩
    simp only [hex, ↓reduceDIte]
    have hnat : hex.choose = (ev ρ rs[idx / eb]).toNat := Int.ofNat.inj (Val.int.inj (Value.unique hex.choose_spec hval'))
    rw [hnat]; simp [List.getD, List.getElem?_eq_getElem hdiv]

theorem frameList_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv eb : Nat} {rs : List Row}
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbd : ∀ r ∈ rs, bounded nv r) (hnn : ∀ r ∈ rs, 0 ≤ ev ρ r) (hlt : ∀ r ∈ rs, (ev ρ r).toNat < 256 ^ eb) :
    (frameList (rs.map .lin) rs.length eb).bounded nv ∧ (frameList (rs.map .lin) rs.length eb).valid ctx s0 ρ ∧
    semv ctx s0 ρ (frameList (rs.map .lin) rs.length eb) =
      .bytes ((List.range (rs.length * eb)).map fun k => (ev ρ (rs.getD (k / eb) (Lin.const 0))).toNat / 256 ^ (k % eb) % 256) := by
  have hm := madeItems_sound (ctx := ctx) (s0 := s0) (ρ := ρ) (nv := nv) heb hbd hnn hlt
  cases rs with
  | nil => simpa [frameList] using hm
  | cons r rest =>
    unfold frameList
    simp only [List.map_cons]
    split
    · next hall =>
      have heq_all : ∀ r' ∈ rest, ev ρ r' = ev ρ r := fun r' mr' => by
        have h1 := List.all_eq_true.mp hall (.lin r') (List.mem_map_of_mem mr')
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        simp only [ev, h1.1, dot_sameCoeff _ _ _ h1.2]
      have hpos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> decide
      have hr0_bd : bounded nv r := hbd r (List.mem_cons_self ..)
      have hr0_nn : 0 ≤ ev ρ r := hnn r (List.mem_cons_self ..)
      have hr0_lt : (ev ρ r).toNat < 256 ^ eb := hlt r (List.mem_cons_self ..)
      have helem : ∀ j : Nat, j < (r :: rest).length → ∃ w : Nat, w < 256 ^ eb ∧
          Value ctx.defs [("x", .int (j : Int)), ("v", .int (ev ρ r))] (.name "v") (.int (w : Int)) ∧
          w = (ev ρ ((r :: rest).getD j (Lin.const 0))).toNat := fun j hj => by
        have hget : ev ρ ((r :: rest).getD j (Lin.const 0)) = ev ρ r := by
          cases j with
          | zero => rfl
          | succ j' =>
            have hj' : j' < rest.length := by simp at hj; omega
            simp only [List.getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj', Option.getD_some]
            exact heq_all _ (List.getElem_mem hj')
        refine ⟨(ev ρ r).toNat, hr0_lt, ?_, by rw [hget]⟩
        have hv : Value ctx.defs [("x", .int (j : Int)), ("v", .int (ev ρ r))] (.name "v") (.int (ev ρ r)) :=
          Value.name (by simp [List.lookup])
        rw [Int.toNat_of_nonneg hr0_nn]; exact hv
      refine ⟨⟨hr0_bd, trivial⟩, ⟨heb, ⟨trivial, trivial⟩, fun j hj => ?_⟩, ?_⟩
      · obtain ⟨w, hw, hval, _⟩ := helem j hj
        simpa only [semvList, List.zip_cons_cons, List.zip_nil_right, semv] using ⟨w, hw, hval⟩
      · simp only [semv, semvList, List.zip_cons_cons, List.zip_nil_right]
        congr 1; unfold madeBytes
        refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range.mp hk
        have hdiv : k / eb < (r :: rest).length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
        obtain ⟨w, _, hval, hw⟩ := helem (k / eb) hdiv
        have hex : ∃ v : Nat, Value ctx.defs [("x", .int ((k / eb : Nat) : Int)), ("v", .int (ev ρ r))] (.name "v") (.int v) := ⟨w, hval⟩
        simp only [hex, ↓reduceDIte]
        have hnat : hex.choose = w := Int.ofNat.inj (Val.int.inj (Value.unique hex.choose_spec hval))
        rw [hnat, hw]
    · exact hm

/-- An expression of the specification worked out on symbols: what comes out is what the expression means. -/
theorem symByteLane_sound {ctx : Ctx} {s0 : State} :
    ∀ (lane : Nat) {s : Sym} {v : Row} {ρ : Nat → Int} {st : State},
    Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars v → 0 ≤ ev ρ v →
    ∃ ρ', Carried ctx s0 ρ s ρ' (symByteLane s v lane).2 st ∧
      ev ρ' (symByteLane s v lane).1 = (((ev ρ v).toNat / 256 ^ lane) % 256 : Nat) ∧
      bounded (symByteLane s v lane).2.nvars (symByteLane s v lane).1
  | 0, s, v, ρ, st, H, wf, hv, hv0 => by
    obtain ⟨ρ', c, _, hr, _, br⟩ := symDivide_sound H wf hv (by omega : (0 : Int) < 256) hv0
    simp only [symByteLane, Nat.pow_zero, Nat.div_one]
    refine ⟨ρ', c, ?_, br⟩
    rw [hr]
    omega
  | lane + 1, s, v, ρ, st, H, wf, hv, hv0 => by
    obtain ⟨ρ1, c1, hq, _, bq, _⟩ := symDivide_sound H wf hv (by omega : (0 : Int) < 256) hv0
    have hq0 : 0 ≤ ev ρ1 (symDivide s v 256).1 := by rw [hq]; omega
    obtain ⟨ρ2, c2, hlane, br⟩ := symByteLane_sound lane c1.holds c1.wf bq hq0
    simp only [symByteLane]
    refine ⟨ρ2, c1.then c2, ?_, br⟩
    rw [hlane]
    have hq_nat : (ev ρ1 (symDivide s v 256).1).toNat = (ev ρ v).toNat / 256 := by rw [hq]; omega
    rw [hq_nat, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem symTopByte_sound {ctx : Ctx} {s0 : State} :
    ∀ (lane : Nat) {s : Sym} {v : Row} {ρ : Nat → Int} {st : State},
    Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars v → 0 ≤ ev ρ v →
    ∃ ρ', Carried ctx s0 ρ s ρ' (symTopByte s v lane).2 st ∧
      ev ρ' (symTopByte s v lane).1 = ((ev ρ v).toNat / 256 ^ lane : Nat) ∧
      bounded (symTopByte s v lane).2.nvars (symTopByte s v lane).1
  | 0, s, v, ρ, st, H, wf, hv, hv0 => by
    simp only [symTopByte, Nat.pow_zero, Nat.div_one]
    exact ⟨ρ, Carried.here H wf, (Int.toNat_of_nonneg hv0).symm, hv⟩
  | lane + 1, s, v, ρ, st, H, wf, hv, hv0 => by
    obtain ⟨ρ1, c1, hq, _, bq, _⟩ := symDivide_sound H wf hv (by omega : (0 : Int) < 256) hv0
    have hq0 : 0 ≤ ev ρ1 (symDivide s v 256).1 := by rw [hq]; omega
    obtain ⟨ρ2, c2, htop, br⟩ := symTopByte_sound lane c1.holds c1.wf bq hq0
    simp only [symTopByte]
    refine ⟨ρ2, c1.then c2, ?_, br⟩
    rw [htop]
    have hq_nat : (ev ρ1 (symDivide s v 256).1).toNat = (ev ρ v).toNat / 256 := by rw [hq]; omega
    rw [hq_nat, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem symDivide_preserves (s : Sym) (x : Row) (m : Int) :
    (symDivide s x m).2.2.reg = s.reg ∧ (symDivide s x m).2.2.mem = s.mem ∧ (symDivide s x m).2.2.shape = s.shape := by
  unfold symDivide; split <;> exact ⟨rfl, rfl, rfl⟩

theorem symByteLane_preserves (s : Sym) (v : Row) : ∀ lane,
    (symByteLane s v lane).2.reg = s.reg ∧ (symByteLane s v lane).2.mem = s.mem ∧ (symByteLane s v lane).2.shape = s.shape
  | 0 => symDivide_preserves s v 256
  | lane + 1 => by
    have h1 := symDivide_preserves s v 256
    have h2 := symByteLane_preserves (symDivide s v 256).2.2 (symDivide s v 256).1 lane
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem symTopByte_preserves (s : Sym) (v : Row) : ∀ lane,
    (symTopByte s v lane).2.reg = s.reg ∧ (symTopByte s v lane).2.mem = s.mem ∧ (symTopByte s v lane).2.shape = s.shape
  | 0 => ⟨rfl, rfl, rfl⟩
  | lane + 1 => by
    have h1 := symDivide_preserves s v 256
    have h2 := symTopByte_preserves (symDivide s v 256).2.2 (symDivide s v 256).1 lane
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private theorem leReadTerm_sound {defs : List Def} {env : List (String × Val)} {arr : String} {off term : SExpr} {bs : List Nat} {o j b : Nat}
    (ht : leReadTerm arr off j term = true) (harr : env.lookup arr = some (.bytes bs))
    (hoff : Value defs env off (.int o)) (hb : bs[o + j]? = some b) : Value defs env term (.int b) := by
  unfold leReadTerm at ht
  cases term with
  | index a idx =>
    cases a with
    | name a' =>
      obtain ⟨ha, hidx⟩ := Bool.and_eq_true .. ▸ ht
      have ha' : a' = arr := beq_iff_eq.mp ha; subst ha'
      have hv_arr : Value defs env (.name a') (.bytes bs) := Value.name harr
      have hidx_val : Value defs env idx (.int (o + j : Nat)) := by
        split at hidx
        · next c d =>
          simp only [decide_eq_true_eq] at hidx
          have hc : c = (o : Int) := Val.int.inj (Value.unique (Value.num hidx.1) hoff)
          have hd : d = ((o + j : Nat) : Int) := by omega
          rw [hd]; exact Value.num (Int.natCast_nonneg _)
        · next o' d =>
          obtain ⟨he1, he2⟩ := Bool.and_eq_true .. ▸ hidx
          have ho2 : o' = off := (beq_iff_eq.mp he1).symm; subst ho2
          have hd2 : d = (j : Int) := beq_iff_eq.mp he2; subst hd2
          exact Value.bin hoff (Value.num (Int.natCast_nonneg j)) (by simp [binop])
        · obtain ⟨hj0, he⟩ := Bool.and_eq_true .. ▸ hidx
          have : j = 0 := beq_iff_eq.mp hj0; subst this
          have : idx = off := beq_iff_eq.mp he; subst this
          simpa using hoff
      exact Value.index hv_arr hidx_val (Int.natCast_nonneg _) (by simpa only [Int.toNat_natCast] using hb)
    | _ => cases ht
  | _ => cases ht

private theorem leReadRun_sound {defs : List Def} {env : List (String × Val)} : ∀ {e : SExpr} {arr : String} {off : SExpr} {k : Nat} {bs : List Nat} {o w : Nat},
    leReadRun e = some (arr, off, k) → env.lookup arr = some (.bytes bs) → Value defs env off (.int o) →
    (∀ j < k, bs[o + j]? = some ((w / 256 ^ j) % 256)) → Value defs env e (.int (w % 256 ^ k : Nat)) := by
  intro e
  induction e with
  | index a idx _ _ =>
    intro arr off k bs o w h harr hoff hbs
    cases a with
    | name a' =>
      simp only [leReadRun] at h
      injection h with h; injection h with h1 h; injection h with h2 h3; subst h1 h2 h3
      exact Value.index (Value.name harr) hoff (Int.natCast_nonneg _) (by simpa only [Int.toNat_natCast, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] using hbs 0 (by omega))
    | _ => simp only [leReadRun] at h; cases h
  | bin op l r ihl _ =>
    intro arr off k bs o w h harr hoff hbs
    unfold leReadRun at h
    split at h
    · next _ _ heq => cases heq
    · next rest w0 term heq =>
      injection heq with hop hl hr; subst hop hl hr
      cases hr' : leReadRun l with
      | none => simp only [hr'] at h; cases h
      | some triple =>
        obtain ⟨a', o', k'⟩ := triple
        simp only [hr'] at h
        split at h
        · next hc =>
          injection h with h; injection h with h1 h; injection h with h2 h3; subst h1 h2 h3
          obtain ⟨hc, ht⟩ := Bool.and_eq_true .. ▸ hc; obtain ⟨_, hw0⟩ := Bool.and_eq_true .. ▸ hc
          have hw' : w0 = ((256 ^ k' : Nat) : Int) := beq_iff_eq.mp hw0; subst hw'
          have hrest := ihl hr' harr hoff fun j hj => hbs j (Nat.lt_succ_of_lt hj)
          have hterm := leReadTerm_sound ht harr hoff (hbs k' (Nat.lt_succ_self k'))
          rw [Nat.pow_succ 256 k', Nat.mod_mul]
          exact Value.bin hrest
            (Value.bin (Value.num (Int.natCast_nonneg _)) hterm (z := .int (256 ^ k' * (w / 256 ^ k' % 256) : Nat))
              (by simp only [binop, Int.natCast_mul]; rfl))
            (by simp only [binop, Int.natCast_add]; rfl)
        · cases h
    · cases h
  | _ => intro _ _ _ _ _ _ h; simp only [leReadRun] at h; cases h

private theorem leReadOf_run {op : String} {a b : SExpr} {arr : String} {off : SExpr} {k : Nat}
    (h : leReadOf op a b = some (arr, off, k)) : op = "+" ∧ (k = 2 ∨ k = 4 ∨ k = 8) ∧ leReadRun (.bin "+" a b) = some (arr, off, k) := by
  unfold leReadOf at h
  split at h
  · cases h
  · next hne =>
    have hop : op = "+" := by simpa using hne
    subst hop
    split at h
    · next w' arr' idx' =>
      cases hr : leReadRun (.bin "+" a (.bin "*" (.num w') (.index (.name arr') idx'))) with
      | none => simp only [hr] at h; cases h
      | some triple =>
        obtain ⟨a', o', k'⟩ := triple
        simp only [hr] at h; split at h
        · next hk =>
          injection h with h; injection h with h1 h; injection h with h2 h3; subst h1 h2 h3
          have hk' : k' = 2 ∨ k' = 4 ∨ k' = 8 := by simp only [Bool.or_eq_true, beq_iff_eq] at hk; omega
          exact ⟨rfl, hk', rfl⟩
        · cases h
    · cases h

private theorem sevalWith_sound_aux {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper}
    (D : DeeperSound ctx s0 deeper) :
    ∀ (e : SExpr) {env : List (String × SVal)} {holdOk : Bool} {s s' : Sym} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State},
    sevalWith ctx deeper holdOk env s e items = .ok ((res, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (holdOk = true → EnvNonneg (semEnv ctx s0 ρ env) ∧ ∃ v, Value ctx.defs (semEnv ctx s0 ρ env) e v ∧ v.isScalar) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e ∧
      res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih_all =>
  subst hn
  cases e with
  | list xs =>
    have ih := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf xs) (by simp only [SExpr.list.sizeOf_spec]; omega) xs rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    obtain ⟨⟨vs, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, se, be, ve⟩ := ih e1 H wf hb hv (fun hf => by cases hf)
    cases vs with
    | list vs =>
      have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; subst e1 e2
      exact ⟨ρ1, c1, by simp only [SRes.sem, semv, semvList_eq]; exact Value.items se, SVal.boundedList_iff.mpr be, SVal.validList_iff.mpr ve⟩
    | _ => exact (refuse_ok h).elim
  | letx x e rest =>
    have ihe := fun {env holdOk s s' res items restI ρ st} => ih_all (sizeOf e) (by simp only [SExpr.letx.sizeOf_spec]; omega) e rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := restI) (ρ := ρ) (st := st)
    have ihrest := fun {env holdOk s s' res items restI ρ st} => ih_all (sizeOf rest) (by simp only [SExpr.letx.sizeOf_spec]; omega) rest rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := restI) (ρ := ρ) (st := st)
    intro env holdOk s s' res items restI ρ st h H wf hb hv hdef
    simp only [sevalWith] at h
    obtain ⟨⟨rv, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, se, be, ve⟩ := ihe e1 H wf hb hv (fun hf => by cases hf)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    have hstep : (do
        let (v, s) ← argumentV ctx deeper s1 rv
        let (r, s) ← sevalWith ctx deeper holdOk ((x, v) :: env) s rest
        match r with
        | .list _ => refuse "a list of things where a value is expected"
        | _ => pure (r, s)) r1 = .ok ((res, s'), restI) := by
      cases rv with
      | val vw =>
        cases vw with
        | bool _ => exact (refuse_ok h).elim
        | _ => exact h
      | tail _ _ | list _ | bit _ => exact h
    obtain ⟨⟨v, s2⟩, r2, e2, hstep⟩ := V.bind_ok hstep
    obtain ⟨⟨r, s3⟩, r3, e3, hstep⟩ := V.bind_ok hstep
    obtain ⟨ρ2, c2, hve, bv, vv⟩ := argumentV_sound D c1.holds c1.wf e2 se be ve
    have hb2 := hb1.mono c2.mono
    have hv2 := hv1.agree hb1 c2.agree
    have hve2 : Value ctx.defs (semEnv ctx s0 ρ2 env) e (semv ctx s0 ρ2 v) := by
      rw [← semEnv_agree hb1 c2.agree]
      exact hve
    have hb2' : EnvB s2.nvars ((x, v) :: env) := fun nv mem => by
      cases mem with
      | head => exact bv
      | tail _ m => exact hb2 nv m
    have hv2' : EnvV ctx s0 ρ2 ((x, v) :: env) := fun nv mem => by
      cases mem with
      | head => exact vv
      | tail _ m => exact hv2 nv m
    have hdef_rest : holdOk = true → EnvNonneg (semEnv ctx s0 ρ2 ((x, v) :: env)) ∧
        ∃ z, Value ctx.defs (semEnv ctx s0 ρ2 ((x, v) :: env)) rest z ∧ z.isScalar := by
      intro hh
      obtain ⟨hnn, z, hz, hsc⟩ := hdef hh
      have hagr : semEnv ctx s0 ρ env = semEnv ctx s0 ρ2 env :=
        semEnv_agree hb (c1.then c2).agree
      rw [hagr] at hnn hz
      have hnn_v : (semv ctx s0 ρ2 v).nonneg := by
        obtain ⟨fe, hfe⟩ := hve2
        exact evalSpec_nonneg ctx.defs fe hnn hfe
      have hnn' : EnvNonneg (semEnv ctx s0 ρ2 ((x, v) :: env)) := fun nv mem => by
        simp only [semEnv, List.map_cons] at mem
        cases mem with
        | head => exact hnn_v
        | tail _ m => exact hnn nv m
      exact ⟨hnn', z, (Value.letx_iff hve2 z).mp hz, hsc⟩
    obtain ⟨ρ3, c3, sr, br, vr⟩ := ihrest e3 c2.holds c2.wf hb2' hv2' hdef_rest
    have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) e (semv ctx s0 ρ3 v) := by
      rw [← semEnv_agree hb2 c3.agree, ← semv_agree bv c3.agree]
      exact hve2
    obtain ⟨hres, hs, nl⟩ := ifx_finish hstep
    subst hres hs
    refine ⟨ρ3, (c1.then c2).then c3, ?_, br, vr⟩
    cases r with
    | list vs => exact (nl vs rfl).elim
    | val w => exact (Value.letx_iff hve3 _).mpr sr
    | tail c' hi => exact ⟨fun z => (Value.letx_iff hve3 z).trans (sr.1 z), sr.2⟩
    | bit r' => exact ⟨sr.1, sr.2.1, (Value.letx_iff hve3 _).mpr sr.2.2⟩
  | each _ _ _ _ => intro env holdOk s s' res items rest ρ st h H wf hb hv _; simp only [sevalWith] at h; exact (refuse_ok h).elim
  | slice a lo hi =>
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf a) (by simp only [SExpr.slice.sizeOf_spec]; omega) a rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihlo := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf lo) (by simp only [SExpr.slice.sizeOf_spec]; omega) lo rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihhi := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf hi) (by simp only [SExpr.slice.sizeOf_spec]; omega) hi rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    obtain ⟨⟨va, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨vlo, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨vhi, s3⟩, _, e3, h⟩ := V.bind_ok h
    obtain ⟨⟨loR, s4⟩, _, e4, h⟩ := V.bind_ok h
    obtain ⟨⟨hiR, s5⟩, _, e5, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sa, ba, _⟩ := iha e1 H wf hb hv (fun hf => by cases hf)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    obtain ⟨ρ2, c2, slo, blo, vlo_v⟩ := ihlo e2 c1.holds c1.wf hb1 hv1 (fun hf => by cases hf)
    have hb2 := hb1.mono c2.mono
    have hv2 := hv1.agree hb1 c2.agree
    obtain ⟨ρ3, c3, shi, bhi, vhi_v⟩ := ihhi e3 c2.holds c2.wf hb2 hv2 (fun hf => by cases hf)
    have hb3 := hb2.mono c3.mono
    have sa2 := SRes.sem_agree sa ba hb1 c2.agree
    have sa3 := SRes.sem_agree sa2 (SRes.bounded_mono c2.mono ba) hb2 c3.agree
    have slo3 := SRes.sem_agree slo blo hb2 c3.agree
    have vlo3 := SRes.valid_agree blo c3.agree vlo_v
    obtain ⟨ρ4, c4, v_lo, blo4⟩ := numberV_sound D c3.holds c3.wf e4 slo3 (SRes.bounded_mono c3.mono blo) vlo3
    have hb4 := hb3.mono c4.mono
    have sa4 := SRes.sem_agree sa3 (SRes.bounded_mono (Nat.le_trans c2.mono c3.mono) ba) hb3 c4.agree
    have shi4 := SRes.sem_agree shi bhi hb3 c4.agree
    have vhi4 := SRes.valid_agree bhi c4.agree vhi_v
    obtain ⟨ρ5, c5, v_hi, bhi5⟩ := numberV_sound D c4.holds c4.wf e5 shi4 (SRes.bounded_mono c4.mono bhi) vhi4
    have hb5 := hb4.mono c5.mono
    have sa5 := SRes.sem_agree sa4 (SRes.bounded_mono (Nat.le_trans (Nat.le_trans c2.mono c3.mono) c4.mono) ba) hb4 c5.agree
    have v_lo5 : Value ctx.defs (semEnv ctx s0 ρ5 env) lo (.int (ev ρ5 loR)) := by
      rw [← semEnv_agree hb4 c5.agree, ← semEnv_agree hb3 c4.agree, ← ev_agree blo4 c5.agree]
      exact v_lo
    have v_hi5 : Value ctx.defs (semEnv ctx s0 ρ5 env) hi (.int (ev ρ5 hiR)) := by
      rw [← semEnv_agree hb4 c5.agree]
      exact v_hi
    have blo5 := bounded_mono c5.mono blo4
    have c15 := (((c1.then c2).then c3).then c4).then c5
    cases va with
    | tail _ _ | list _ | bit _ => exact (refuse_ok h).elim
    | val va =>
      cases va with
      | region r =>
        simp only at h
        cases hreg : ctx.contract.regions[r]? with
        | none => simp only [hreg] at h; exact (refuse_ok h).elim
        | some bl =>
          obtain ⟨base, lenR⟩ := bl
          simp only [hreg] at h
          obtain ⟨_, _, g1, h⟩ := V.bind_ok h
          obtain ⟨_, _, g2, h⟩ := V.bind_ok h
          obtain ⟨_, _, g3, h⟩ := V.bind_ok h
          have hp := V.pure_ok h
          injection hp with hp _
          injection hp with e_res e_s
          subst e_res e_s
          have p1 := entail_sound g1 ρ5 c5.holds.facts
          have p2 := entail_sound g2 ρ5 c5.holds.facts
          have p3 := entail_sound g3 ρ5 c5.holds.facts
          simp only [Row.holds, ev_sub] at p1 p2 p3
          have hlt := (regions_lt (List.mem_of_getElem? hreg)).2
          have hl := RegionLen.ev_row c5.holds.entry lenR hlt
          simp only [SRes.sem, semv, hreg] at sa5 ⊢
          have hval := Value.slice sa5 v_lo5 v_hi5 p1 (by omega) (by simp only [runBytes, List.length_map, List.length_range]; omega)
          rw [runBytes_slice s0 base lenR (ev ρ5 loR).toNat (ev ρ5 hiR - ev ρ5 loR).toNat (by omega)] at hval
          simp only [ev_sub] at hval ⊢
          exact ⟨ρ5, c15, hval, ⟨blo5, bounded_sub bhi5 blo5⟩, trivial⟩
      | slice r off slen =>
        simp only at h
        cases hreg : ctx.contract.regions[r]? with
        | none => simp only [hreg] at h; exact (refuse_ok h).elim
        | some bl =>
          obtain ⟨base, _⟩ := bl
          simp only [hreg] at h
          obtain ⟨_, _, g0, h⟩ := V.bind_ok h
          obtain ⟨_, _, g1, h⟩ := V.bind_ok h
          obtain ⟨_, _, g2, h⟩ := V.bind_ok h
          obtain ⟨_, _, g3, h⟩ := V.bind_ok h
          have hp := V.pure_ok h
          injection hp with hp _
          injection hp with e_res e_s
          have ba5 : SVal.bounded s5.nvars (.slice r off slen) :=
            SVal.bounded_mono (Nat.le_trans c2.mono (Nat.le_trans c3.mono (Nat.le_trans c4.mono c5.mono))) ba
          subst e_res e_s
          have p0 := entail_sound g0 ρ5 c5.holds.facts
          have p1 := entail_sound g1 ρ5 c5.holds.facts
          have p2 := entail_sound g2 ρ5 c5.holds.facts
          have p3 := entail_sound g3 ρ5 c5.holds.facts
          simp only [Row.holds, ev_sub] at p0 p1 p2 p3
          simp only [SRes.sem, semv, hreg] at sa5 ⊢
          have hval := Value.slice sa5 v_lo5 v_hi5 p1 (by omega) (by simp only [sliceBytes, List.length_map, List.length_range]; omega)
          rw [sliceBytes_slice s0.mem (s0.reg base) (ev ρ5 off).toNat (ev ρ5 slen).toNat
              (ev ρ5 loR).toNat (ev ρ5 hiR - ev ρ5 loR).toNat (by omega)] at hval
          have haddNat : (ev ρ5 off).toNat + (ev ρ5 loR).toNat = (ev ρ5 (Lin.add off loR)).toNat := by
            rw [ev_add]; omega
          rw [haddNat, ← ev_sub] at hval
          exact ⟨ρ5, c15, hval, ⟨bounded_add ba5.1 blo5, bounded_sub bhi5 blo5⟩, trivial⟩
      | _ => exact (refuse_ok h).elim
  | withx a puts =>
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf a) (by simp only [SExpr.withx.sizeOf_spec]; omega) a rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihputs := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf puts) (by simp only [SExpr.withx.sizeOf_spec]; omega) puts rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    obtain ⟨⟨av, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨pv, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sa1, ba1, va1⟩ := iha e1 H wf hb hv (fun hf => by cases hf)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    obtain ⟨ρ2, c2, sp2, bp2, vp2⟩ := ihputs e2 c1.holds c1.wf hb1 hv1 (fun hf => by cases hf)
    have sa2 := SRes.sem_agree sa1 ba1 hb1 c2.agree
    have ba2 := SRes.bounded_mono c2.mono ba1
    have va2 := SRes.valid_agree ba1 c2.agree va1
    cases av with
    | tail _ _ | list _ | bit _ => exact (refuse_ok h).elim
    | val mv =>
      cases pv with
      | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
      | list ps =>
        simp only at h
        cases hml : mutValLen ctx mv with
        | none => simp only [hml] at h; exact (refuse_ok h).elim
        | some n =>
          simp only [hml] at h
          obtain ⟨mv', r3, e3, h⟩ := V.bind_ok h
          have hp := V.pure_ok h
          injection hp with hp _
          injection hp with eres es
          subst eres es
          obtain ⟨bs, hblen, _, hsem⟩ := SVal.mut_bytes hml va2
          obtain ⟨bs', hpa, hsem', _, hbm', hvm'⟩ :=
            applyPuts_sound c2.holds.facts ps e3 hml ba2 va2 hsem hblen bp2
          refine ⟨ρ2, c1.then c2, ?_, hbm', hvm'⟩
          simp only [SRes.sem, hsem', Val.bytes]
          simp only [SRes.sem, hsem, Val.bytes] at sa2
          exact Value.withx sa2 sp2 hpa
  | num n =>
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    split at h
    next => exact (refuse_ok h).elim
    next hn =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with e1 e2
      subst e1 e2
      exact ⟨ρ, Carried.here H wf, by simpa [SRes.sem, semv] using Value.num (Int.not_lt.mp hn), bounded_const _ _, trivial⟩
  | name x =>
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    cases hl : env.lookup x with
    | none => simp only [hl] at h; exact (refuse_ok h).elim
    | some v =>
      simp only [hl] at h
      have := V.pure_ok h
      injection this with hp _
      injection hp with e1 e2
      subst e1 e2
      exact ⟨ρ, Carried.here H wf, Value.name (by rw [lookup_semEnv, hl]; rfl), hb _ (lookup_mem hl), hv _ (lookup_mem hl)⟩
  | nil =>
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    have := V.pure_ok h
    injection this with hp _
    injection hp with e1 e2
    subst e1 e2
    exact ⟨ρ, Carried.here H wf, Values.nil, (fun _ m => by cases m), (fun _ m => by cases m)⟩
  | cons a more =>
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf a) (by simp only [SExpr.cons.sizeOf_spec]; omega) a rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihm := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf more) (by simp only [SExpr.cons.sizeOf_spec]; omega) more rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    obtain ⟨⟨v, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨vs, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sa, ba, va_v⟩ := iha e1 H wf hb hv (fun hf => by cases hf)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    obtain ⟨ρ2, c2, sm, bm, vm_v⟩ := ihm e2 c1.holds c1.wf hb1 hv1 (fun hf => by cases hf)
    have hb2 := hb1.mono c2.mono
    have sa2 := SRes.sem_agree sa ba hb1 c2.agree
    have va2 := SRes.valid_agree ba c2.agree va_v
    obtain ⟨⟨av, s3⟩, r3, e3, h⟩ := V.bind_ok h
    obtain ⟨ρ3, c3, va, bva, vav⟩ := argumentV_sound D c2.holds c2.wf e3 sa2 (SRes.bounded_mono c2.mono ba) va2
    have sm3 := SRes.sem_agree sm bm hb2 c3.agree
    have vm3 := SRes.valid_agree bm c3.agree vm_v
    cases vs with
    | tail _ _ | bit _ => exact (refuse_ok h).elim
    | val _ => exact (refuse_ok h).elim
    | list vs =>
      simp only at h
      have := V.pure_ok h
      injection this with hp _
      injection hp with e1 e2
      subst e1 e2
      refine ⟨ρ3, (c1.then c2).then c3, Values.cons ?_ sm3, ?_, ?_⟩
      · rw [← semEnv_agree hb2 c3.agree]; exact va
      · intro w m
        cases m with
        | head => exact bva
        | tail _ m => exact SVal.bounded_mono c3.mono (bm w m)
      · intro w m
        cases m with
        | head => exact vav
        | tail _ m => exact vm3 w m
  | bin op a b =>
    intro env holdOk s s' res items rest ρ st h H wf hb hv hdef
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf a) (by simp only [SExpr.bin.sizeOf_spec]; omega) a rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihb := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf b) (by simp only [SExpr.bin.sizeOf_spec]; omega) b rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    rw [sevalWith] at h
    have hnorm : (do
        let (x, s) ← sevalWith ctx deeper holdOk env s a
        let (y, s) ← sevalWith ctx deeper holdOk env s b
        if x.isWord || y.isWord then wordBin ctx deeper s op x y
        else match x with
        | .val (.counter r) =>
          if op == "+" then do
            let (n, s) ← numberVWith ctx deeper holdOk s y
            nonneg s n
            let (r', s) := symLow s (Lin.add r n) M64
            pure (.val (.counter r'), s)
          else refuse s!"no operation of a counter: {op}"
        | _ => do
          let (x, s) ← numberVWith ctx deeper holdOk s x
          let (y, s) ← numberVWith ctx deeper holdOk s y
          if op == "%" then smod s x y
          else if op == "/" then sdiv s x y
          else if op == "^" then sxor s x y
          else if op == "*%" then smul64 s x y
          else if op == "&" then sand s x y
          else if op == "|" then sor s x y
          else if op == ">>>" then sror64 s x y
          else withMeta ctx s (sbin op s x y)) items = .ok ((res, s'), rest) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.bin op a b) ∧
          res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
      intro h
      obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
      dsimp only at h
      have hdef_ab : holdOk = true → EnvNonneg (semEnv ctx s0 ρ env) ∧
          ∃ xa xb : Int, Value ctx.defs (semEnv ctx s0 ρ env) a (.int xa) ∧ Value ctx.defs (semEnv ctx s0 ρ env) b (.int xb) := by
        intro hh
        obtain ⟨hnn, v, hvv, hsc⟩ := hdef hh
        exact ⟨hnn, Value.bin_inv hvv hsc⟩
      obtain ⟨ρ1, c1, sa, ba, va_v⟩ := iha e1 H wf hb hv (fun hh => by
        obtain ⟨hnn, xa, _, hva, _⟩ := hdef_ab hh; exact ⟨hnn, .int xa, hva, trivial⟩)
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      have heq1 := semEnv_agree (ctx := ctx) (s0 := s0) hb c1.agree
      obtain ⟨ρ2, c2, sb, bb, vb_v⟩ := ihb e2 c1.holds c1.wf hb1 hv1 (fun hh => by
        obtain ⟨hnn, _, xb, _, hvb⟩ := hdef_ab hh; rw [← heq1]; exact ⟨hnn, .int xb, hvb, trivial⟩)
      have hb2 := hb1.mono c2.mono
      have heq2 := heq1.trans (semEnv_agree (ctx := ctx) (s0 := s0) hb1 c2.agree)
      have sa2 := SRes.sem_agree sa ba hb1 c2.agree
      have va2 := SRes.valid_agree ba c2.agree va_v
      by_cases one : (x.isWord || y.isWord) = true
      · simp only [one, ↓reduceIte] at h
        obtain ⟨ρ3, c3, sem, bd, rv⟩ := wordBin_sound D c2.holds c2.wf hb2 h one sa2 (SRes.bounded_mono c2.mono ba) va2 sb bb vb_v
        exact ⟨ρ3, (c1.then c2).then c3, sem, bd, rv⟩
      simp only [one, Bool.false_eq_true, ↓reduceIte] at h
      have hnum : (do
          let (x, s) ← numberVWith ctx deeper holdOk s2 x
          let (y, s) ← numberVWith ctx deeper holdOk s y
          if op == "%" then smod s x y
          else if op == "/" then sdiv s x y
          else if op == "^" then sxor s x y
          else if op == "*%" then smul64 s x y
          else if op == "&" then sand s x y
          else if op == "|" then sor s x y
          else if op == ">>>" then sror64 s x y
          else withMeta ctx s (sbin op s x y)) r2 = .ok ((res, s'), rest) →
          ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.bin op a b) ∧ res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := fun h => by
        obtain ⟨⟨xr, s3⟩, r3, e3, h⟩ := V.bind_ok h
        obtain ⟨⟨yr, s4⟩, r4, e4, h⟩ := V.bind_ok h
        dsimp only at h
        obtain ⟨ρ3, c3, vx, bx⟩ := numberVWith_sound D c2.holds c2.wf e3 sa2 (SRes.bounded_mono c2.mono ba) va2 (fun hh => by
          obtain ⟨hnn, xa, _, hva, _⟩ := hdef_ab hh
          have hnnxa : 0 ≤ xa := Value.nonneg hnn hva
          rw [← heq2]; exact ⟨xa.toNat, by rw [Int.toNat_of_nonneg hnnxa]; exact hva⟩)
        have hb3 := hb2.mono c3.mono
        have heq3 := heq2.trans (semEnv_agree (ctx := ctx) (s0 := s0) hb2 c3.agree)
        have sb3 := SRes.sem_agree sb bb hb2 c3.agree
        have vb3 := SRes.valid_agree bb c3.agree vb_v
        obtain ⟨ρ4, c4, vy, by'⟩ := numberVWith_sound D c3.holds c3.wf e4 sb3 (SRes.bounded_mono c3.mono bb) vb3 (fun hh => by
          obtain ⟨hnn, _, xb, _, hvb⟩ := hdef_ab hh
          have hnnxb : 0 ≤ xb := Value.nonneg hnn hvb
          rw [← heq3]; exact ⟨xb.toNat, by rw [Int.toNat_of_nonneg hnnxb]; exact hvb⟩)
        have hb4 := hb3.mono c4.mono
        have vx4 : Value ctx.defs (semEnv ctx s0 ρ4 env) a (.int (ev ρ4 xr)) := by
          rw [← semEnv_agree hb3 c4.agree, ← semEnv_agree hb2 c3.agree, ← ev_agree bx c4.agree]; exact vx
        have vy4 : Value ctx.defs (semEnv ctx s0 ρ4 env) b (.int (ev ρ4 yr)) := by
          rw [← semEnv_agree hb3 c4.agree]; exact vy
        have bx4 := bounded_mono c4.mono bx
        split at h
        next hop =>
          have eop : op = "%" := by simpa using hop
          obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := smod_sound h c4.holds c4.wf bx4
          subst hres
          refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
          show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
          rw [← semEnv_agree hb4 c5.agree, eop]
          exact Value.bin vx4 vy4 hz
        next =>
          split at h
          next hop =>
            have eop : op = "/" := by simpa using hop
            obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := sdiv_sound h c4.holds c4.wf bx4
            subst hres
            refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
            show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
            rw [← semEnv_agree hb4 c5.agree, eop]
            exact Value.bin vx4 vy4 hz
          next =>
            split at h
            next hop =>
              have eop : op = "^" := by simpa using hop
              obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := sxor_sound h c4.holds c4.wf bx4 by'
              subst hres
              refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
              show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
              rw [← semEnv_agree hb4 c5.agree, eop]
              exact Value.bin vx4 vy4 hz
            next =>
              split at h
              next hop =>
                have eop : op = "*%" := by simpa using hop
                obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := smul64_sound h c4.holds c4.wf bx4 by'
                subst hres
                refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
                show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
                rw [← semEnv_agree hb4 c5.agree, eop]
                exact Value.bin vx4 vy4 hz
              next =>
                split at h
                next hop =>
                  have eop : op = "&" := by simpa using hop
                  obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := sand_sound h c4.holds c4.wf bx4 by'
                  subst hres
                  refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
                  show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
                  rw [← semEnv_agree hb4 c5.agree, eop]
                  exact Value.bin vx4 vy4 hz
                next =>
                  split at h
                  next hop =>
                    have eop : op = "|" := by simpa using hop
                    obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := sor_sound h c4.holds c4.wf bx4 by'
                    subst hres
                    refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
                    show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
                    rw [← semEnv_agree hb4 c5.agree, eop]
                    exact Value.bin vx4 vy4 hz
                  next =>
                    split at h
                    next hop =>
                      have eop : op = ">>>" := by simpa using hop
                      obtain ⟨ρ5, c5, v, hres, bv, hz⟩ := sror64_sound h c4.holds c4.wf bx4
                      subst hres
                      refine ⟨ρ5, (((c1.then c2).then c3).then c4).then c5, ?_, bv, evalBin_sval_valid hz⟩
                      show Value ctx.defs (semEnv ctx s0 ρ5 env) (.bin op a b) (semv ctx s0 ρ5 v)
                      rw [← semEnv_agree hb4 c5.agree, eop]
                      exact Value.bin vx4 vy4 hz
                    next =>
                      obtain ⟨hs, bres, hres⟩ := sbin_sound ctx s0 (withMeta_ok h) c4.holds.facts c4.holds.spec bx4 by'
                      subst hs
                      rcases hres with ⟨v, rfl, hz⟩ | ⟨r, rfl, hr0, hr1, hz⟩
                      · exact ⟨ρ4, ((c1.then c2).then c3).then c4, Value.bin vx4 vy4 hz, bres, evalBin_sval_valid hz⟩
                      · exact ⟨ρ4, ((c1.then c2).then c3).then c4, ⟨hr0, hr1, Value.bin vx4 vy4 hz⟩, bres, trivial⟩
      cases hx_ctor : x with
      | val vx =>
        cases vx with
        | counter r =>
          simp only [hx_ctor] at h sa2 va2 ba
          by_cases hop : (op == "+") = true
          · simp only [hop, ↓reduceIte] at h
            have oe : op = "+" := by simpa using hop
            rw [oe]
            obtain ⟨⟨n, s3⟩, _, hn, h⟩ := V.bind_ok h
            obtain ⟨_, _, hnn, h⟩ := V.bind_ok h
            have := V.pure_ok h; injection this with hp _; injection hp with hres hs'; subst hres hs'
            obtain ⟨ρ3, c3, vy, bn⟩ := numberVWith_sound D c2.holds c2.wf hn sb bb vb_v (fun hh => by
              obtain ⟨hnn', _, xb, _, hvb⟩ := hdef_ab hh
              have hnnxb : 0 ≤ xb := Value.nonneg hnn' hvb
              rw [← heq2]; exact ⟨xb.toNat, by rw [Int.toNat_of_nonneg hnnxb]; exact hvb⟩)
            have hn0 : 0 ≤ ev ρ3 n := nonneg_sound c3.holds hnn
            have br3 := bounded_mono c3.mono (SRes.bounded_mono c2.mono ba)
            have hr3 : 0 ≤ ev ρ3 r ∧ ev ρ3 r < M64 := by rw [← ev_agree (SRes.bounded_mono c2.mono ba) c3.agree]; exact va2
            have hr0 : 0 ≤ ev ρ3 r := hr3.1
            have heq3 := heq2.trans (semEnv_agree (ctx := ctx) (s0 := s0) hb2 c3.agree)
            have sa3 : Value ctx.defs (semEnv ctx s0 ρ3 env) a (.counter (ev ρ3 r).toNat) := by
              rw [← semEnv_agree hb2 c3.agree, ← ev_agree (SRes.bounded_mono c2.mono ba) c3.agree]; exact sa2
            have vy3 : Value ctx.defs (semEnv ctx s0 ρ3 env) b (.int (ev ρ3 n)) := by
              rw [← semEnv_agree hb2 c3.agree]; exact vy
            obtain ⟨ρ4, c4, e4, b4⟩ := symLow_sound c3.holds c3.wf (bounded_add br3 bn) (by decide : (0 : Int) < M64) (by simp only [ev_add]; omega)
            have heq4 := heq3.trans (semEnv_agree (ctx := ctx) (s0 := s0) (hb2.mono c3.mono) c4.agree)
            have hadd : ev ρ4 (symLow s3 (Lin.add r n) M64).1 = (((ev ρ3 r).toNat + (ev ρ3 n).toNat) % 2 ^ 64 : Nat) := by
              rw [e4, ev_add]; unfold M64; omega
            have hlt : ((ev ρ3 r).toNat + (ev ρ3 n).toNat) % 2 ^ 64 < M64 := Nat.mod_lt _ (by decide)
            refine ⟨ρ4, ((c1.then c2).then c3).then c4, ?_, b4, by simp only [SRes.valid, SVal.valid, hadd]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt⟩⟩
            simp only [SRes.sem, semv, hadd, Int.toNat_natCast]
            rw [← semEnv_agree (hb2.mono c3.mono) c4.agree]
            exact Value.bin sa3 vy3 (by simp only [binop, beq_self_eq_true, hn0, and_self, ↓reduceIte])
          · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h
            exact (refuse_ok h).elim
        | _ => simp only [hx_ctor] at h; rw [← hx_ctor] at h; exact hnum h
      | _ => simp only [hx_ctor] at h; rw [← hx_ctor] at h; exact hnum h
    cases hle : leReadOf op a b with
    | none => simp only [hle, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte] at h; exact hnorm h
    | some triple =>
      obtain ⟨arr, off, k⟩ := triple
      simp only [hle, Option.isSome_some, ↓reduceDIte, Option.get_some] at h
      cases hlk : env.lookup arr with
      | none => simp only [hlk] at h; exact hnorm h
      | some v =>
        simp only [hlk] at h
        split at h
        · next hba =>
          obtain ⟨rfl, hk, hrun⟩ := leReadOf_run hle
          obtain ⟨⟨oi, s1⟩, _, e1, h⟩ := V.bind_ok h
          obtain ⟨⟨o, s2⟩, _, e2, h⟩ := V.bind_ok h
          have hlt_off : sizeOf off < sizeOf (SExpr.bin "+" a b) := leReadOf_lt hle
          have hdef_off_z : holdOk = true → EnvNonneg (semEnv ctx s0 ρ env) ∧ ∃ z : Int, Value ctx.defs (semEnv ctx s0 ρ env) off (.int z) := fun hh => by
            obtain ⟨hnn, vv, hvv, hsc⟩ := hdef hh
            have hrun_off : ∀ {e0 : SExpr} {a0 : String} {o0 : SExpr} {k0 : Nat} {v0 : Val},
                leReadRun e0 = some (a0, o0, k0) → Value ctx.defs (semEnv ctx s0 ρ env) e0 v0 → v0.isScalar →
                ∃ z : Int, Value ctx.defs (semEnv ctx s0 ρ env) o0 (.int z) := by
              intro e0
              induction e0 with
              | index a' o' _ _ =>
                intro a0 o0 k0 v0 hr hv0 _
                cases a' with
                | name _ =>
                  simp only [leReadRun] at hr; injection hr with hr; injection hr with _ hr; injection hr with hr _; subst hr
                  exact Value.index_inv hv0
                | _ => simp only [leReadRun] at hr; cases hr
              | bin op' l' r' ihl' _ =>
                intro a0 o0 k0 v0 hr hv0 hsc0
                unfold leReadRun at hr
                split at hr
                · next _ _ heq => cases heq
                · next _ _ _ heq =>
                  injection heq with hop hl' hr2; subst hop hl' hr2
                  cases hrl : leReadRun l' with
                  | none => simp only [hrl] at hr; cases hr
                  | some t' =>
                    obtain ⟨_, _, _⟩ := t'; simp only [hrl] at hr; split at hr
                    · injection hr with hr; injection hr with _ hr; injection hr with hr _; subst hr
                      obtain ⟨xl, _, hvl, _⟩ := Value.bin_inv hv0 hsc0
                      exact ihl' hrl hvl trivial
                    · cases hr
                · cases hr
              | _ => intro _ _ _ _ hr; simp only [leReadRun] at hr; cases hr
            exact ⟨hnn, hrun_off hrun hvv hsc⟩
          obtain ⟨ρ1, c1, soi, boi, voi⟩ := ih_all (sizeOf off) hlt_off off rfl e1 H wf hb hv (fun hh => by obtain ⟨hnn, z, hz⟩ := hdef_off_z hh; exact ⟨hnn, .int z, hz, trivial⟩)
          have hb1 := hb.mono c1.mono; have hv1 := hv.agree hb c1.agree
          have hdef_o : holdOk = true → ∃ n : Nat, Value ctx.defs (semEnv ctx s0 ρ1 env) off (.int n) := fun hh => by
            obtain ⟨hnn, z, hv0⟩ := hdef_off_z hh
            have z0 : 0 ≤ z := Value.nonneg hnn hv0
            rw [semEnv_agree hb c1.agree] at hv0
            exact ⟨z.toNat, by rw [Int.toNat_of_nonneg z0]; exact hv0⟩
          obtain ⟨ρ2, c2, vo, bo⟩ := numberVWith_sound D c1.holds c1.wf e2 soi boi voi hdef_o
          have c12 := c1.then c2
          have hb2 := hb.mono c12.mono; have hv2 := hv.agree hb c12.agree
          have hvb : v.bounded s2.nvars := hb2 (arr, v) (lookup_mem hlk)
          have hvv : v.valid ctx s0 ρ2 := hv2 (arr, v) (lookup_mem hlk)
          have hlks : (semEnv ctx s0 ρ2 env).lookup arr = some (semv ctx s0 ρ2 v) := by rw [lookup_semEnv, hlk]; rfl
          rw [semEnv_agree hb1 c2.agree] at vo
          cases hq : ((v.list? ctx).bind fun l =>
              let (q, r) := Lin.splitMod o (l.eb : Int)
              if l.eb == k && Lin.isConst r == some 0 then some (l, q) else none) with
          | some lq =>
            obtain ⟨l, q⟩ := lq
            simp only [hq] at h
            obtain ⟨l', hlist, hmatch⟩ := Option.bind_eq_some_iff.mp hq
            dsimp only at hmatch
            split at hmatch
            · next hcond =>
              injection hmatch with hmatch; injection hmatch with h1 h2; subst h1 h2
              obtain ⟨heb_eq, hrem0⟩ := Bool.and_eq_true .. ▸ hcond
              have heb_k : l'.eb = k := beq_iff_eq.mp heb_eq
              obtain ⟨heb_v, hlv, hlb, hml, hthings⟩ := SVal.list?_sound hlist hvv
              obtain ⟨bs, _, _, hbs_sem⟩ := SVal.mut_bytes hml hvv
              have hsplit := ev_splitMod ρ2 o (l'.eb : Int)
              rw [ev_isConst (beq_iff_eq.mp hrem0), Int.add_zero] at hsplit
              have hq_b : bounded s2.nvars (Lin.splitMod o (l'.eb : Int)).1 := Nat.le_trans (strip_length _) (by rw [List.length_map]; exact bo)
              obtain ⟨j, w, ρ3, ej, lt, small, elem, c3, bd3, vd3, sem3⟩ :=
                thing_sound D h c2.holds c2.wf (hlb hvb) hlv hq_b fun j hj _ => let ⟨w, a, b, _⟩ := hthings j hj; ⟨w, a, b⟩
              obtain ⟨w', _, elem', hwbytes⟩ := hthings j lt
              have same : w' = w := by have := Value.unique elem' elem; injection this with this; exact Int.ofNat.inj this
              subst same
              have hvo3 : Value ctx.defs (semEnv ctx s0 ρ3 env) off (.int ((l'.eb * j : Nat) : Int)) := by
                rw [semEnv_agree hb2 c3.agree] at vo
                have hmul : (l'.eb : Int) * (j : Int) = ((l'.eb * j : Nat) : Int) := (Int.natCast_mul l'.eb j).symm
                rw [hsplit, ej, hmul] at vo; exact vo
              have hlk3 : (semEnv ctx s0 ρ3 env).lookup arr = some (.bytes bs) := by
                rw [lookup_semEnv, hlk, Option.map_some, ← semv_agree hvb c3.agree, hbs_sem]
              have hlerun : Value ctx.defs (semEnv ctx s0 ρ3 env) (.bin "+" a b) (.int w') := by
                have := leReadRun_sound hrun hlk3 hvo3 (w := w') fun m hm => hwbytes bs hbs_sem m (by omega)
                rwa [← heb_k, Nat.mod_eq_of_lt small] at this
              exact ⟨ρ3, c12.then c3, sem3 hlerun, bd3, vd3⟩
            · cases hmatch
          | none =>
            simp only [hq] at h
            obtain ⟨⟨r, s3⟩, _, e3, h⟩ := V.bind_ok h
            have hp := V.pure_ok h; injection hp with hp _; injection hp with e1' e2'; subst e1' e2'
            obtain ⟨bs, hbs_sem, o0, ρ3, c3, br, w, hwlt, ew, hbytes⟩ := readArray_le E D e3 c2.holds c2.wf (by omega) hba hvb bo hvv
            have hlk3 : (semEnv ctx s0 ρ3 env).lookup arr = some (.bytes bs) := by
              rw [lookup_semEnv, hlk, Option.map_some, ← semv_agree hvb c3.agree, hbs_sem]
            have hvo3 : Value ctx.defs (semEnv ctx s0 ρ3 env) off (.int ((ev ρ2 o).toNat : Int)) := by
              rw [semEnv_agree hb2 c3.agree] at vo; rw [Int.toNat_of_nonneg o0]; exact vo
            have hlerun := leReadRun_sound hrun hlk3 hvo3 hbytes
            rw [Nat.mod_eq_of_lt hwlt] at hlerun
            exact ⟨ρ3, c12.then c3, by simp only [SRes.sem, semv, ew]; exact hlerun, br, trivial⟩
        · exact hnorm h
  | index a i =>
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf a) (by simp only [SExpr.index.sizeOf_spec]; omega) a rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihi := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf i) (by simp only [SExpr.index.sizeOf_spec]; omega) i rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv hdef
    simp only [sevalWith] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨o, s2b⟩, r2b, e2b, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sa, ba, va_v⟩ := iha e1 H wf hb hv (fun hf => by cases hf)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    have heq1 := semEnv_agree (ctx := ctx) (s0 := s0) hb c1.agree
    have hdef_i : holdOk = true → EnvNonneg (semEnv ctx s0 ρ env) ∧ ∃ k : Int, Value ctx.defs (semEnv ctx s0 ρ env) i (.int k) := by
      intro hh
      obtain ⟨hnn, _, hvv, _⟩ := hdef hh
      exact ⟨hnn, Value.index_inv hvv⟩
    obtain ⟨ρ2, c2, sb, bb, vb_v⟩ := ihi e2 c1.holds c1.wf hb1 hv1 (fun hh => by
      obtain ⟨hnn, k, hvk⟩ := hdef_i hh; rw [← heq1]; exact ⟨hnn, .int k, hvk, trivial⟩)
    have hb2 := hb1.mono c2.mono
    have heq2 := heq1.trans (semEnv_agree (ctx := ctx) (s0 := s0) hb1 c2.agree)
    have sa2 := SRes.sem_agree sa ba hb1 c2.agree
    have va2 := SRes.valid_agree ba c2.agree va_v
    obtain ⟨ρ2b, c2b, v_o, bo⟩ := numberVWith_sound D c2.holds c2.wf e2b sb bb vb_v (fun hh => by
      obtain ⟨hnn, k, hvk⟩ := hdef_i hh
      have hnnk : 0 ≤ k := Value.nonneg hnn hvk
      rw [← heq2]; exact ⟨k.toNat, by rw [Int.toNat_of_nonneg hnnk]; exact hvk⟩)
    have hb2b := hb2.mono c2b.mono
    have sa2b := SRes.sem_agree sa2 (SRes.bounded_mono c2.mono ba) hb2 c2b.agree
    have ba2b := SRes.bounded_mono (Nat.le_trans c2.mono c2b.mono) ba
    have va2b := SRes.valid_agree (SRes.bounded_mono c2.mono ba) c2b.agree va2
    have vo2b : Value ctx.defs (semEnv ctx s0 ρ2b env) i (.int (ev ρ2b o)) := by rw [← semEnv_agree hb2 c2b.agree]; exact v_o
    cases x with
    | list _ | bit _ => exact (refuse_ok h).elim
    | val x =>
      obtain ⟨ρ3, c3, sem, bd, vd⟩ := indexV_sound E D h c2b.holds c2b.wf ba2b bo va2b sa2b vo2b
      exact ⟨ρ3, ((c1.then c2).then c2b).then c3, by rw [← semEnv_agree hb2b c3.agree]; exact sem, bd, vd⟩
    | tail c hi =>
      obtain ⟨⟨r, s3⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨ρ3, c3, is⟩ := listV_sound D c2b.holds c2b.wf ba2b va2b h1
      cases r with
      | none => exact (refuse_ok h).elim
      | some v =>
        obtain ⟨cv, bv, vv⟩ := is v rfl
        have sa3 := SRes.sem_agree sa2b ba2b hb2b c3.agree
        obtain ⟨ρ4, c4, sem, bd, vd⟩ := indexV_sound E D h c3.holds c3.wf bv (bounded_mono c3.mono bo) vv ((sa3.1 _).mpr cv)
          (by rw [← semEnv_agree hb2b c3.agree, ← ev_agree bo c3.agree]; exact vo2b)
        exact ⟨ρ4, (((c1.then c2).then c2b).then c3).then c4, by rw [← semEnv_agree (hb2b.mono c3.mono) c4.agree]; exact sem, bd, vd⟩
  | call f args =>
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf args) (by simp only [SExpr.call.sizeOf_spec]; omega) args rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv _
    simp only [sevalWith] at h
    obtain ⟨⟨vs, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sa, ba, va_v⟩ := iha e1 H wf hb hv (fun hf => by cases hf)
    cases vs with
    | tail _ _ | bit _ => exact (refuse_ok h).elim
    | val _ => exact (refuse_ok h).elim
    | list vs =>
      simp only at h
      vsplit at h
      · next ho =>
        obtain ⟨ρ2, v, rfl, c2, bd, rv, hv⟩ := ownCall_sound E h c1.holds c1.wf ba va_v
        refine ⟨ρ2, c1.then c2, ?_, bd, rv⟩
        rw [← semEnv_agree (hb.mono c1.mono) c2.agree]
        exact Value.of_own ho sa hv
      next ho =>
      have ho : own.contains f = false := by simpa using ho
      vsplit at h
      · next hop =>
        simp only [Bool.and_eq_true, bne_iff_ne, opensHere] at hop
        obtain ⟨hlen, _, hd⟩ := hop
        obtain ⟨d, hd, hd'⟩ : ∃ d, findDef ctx.defs f = some d ∧ (d.params.length == vs.length) = true := by
          cases hf : findDef ctx.defs f with
          | none => simp [hf] at hd
          | some d => simp only [hf, Option.any_some, Bool.and_eq_true] at hd; exact ⟨d, rfl, hd.1⟩
        -- the value that is held then
        have held : ∀ {ρ2 : Nat → Int} {s2 : Sym} {it : Items}, Carried ctx s0 ρ1 s1 ρ2 s2 st →
            (match knownWord s2.spec ⟨f, vs⟩, knownValue s2.spec ⟨f, vs⟩ with
              | some w, _ => pure (.val (.word w), s2)
              | none, some v => pure (.val (.lin v), s2)
              | none, none => scall ctx f vs s2 : V (SRes × Sym)) it = .ok ((res, s'), rest) →
            ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.call f args) ∧ res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
          intro ρ2 s2 it c2 h
          have use : ∀ {x : Val}, CallValue ctx s0 ρ2 ⟨f, vs⟩ x → Value ctx.defs (semEnv ctx s0 ρ2 env) (.call f args) x := fun {x} hx => by
            rw [← semEnv_agree (hb.mono c1.mono) c2.agree]
            refine (Value.call (by simpa using hlen) ho hd (by simpa using hd') sa x).mpr ?_
            have := (CallValue_agree (c := ⟨f, vs⟩) ba c2.agree x).mpr hx
            simpa only [CallValue, hd] using this
          cases hw : knownWord s2.spec ⟨f, vs⟩ with
          | some w =>
            simp only [hw] at h
            have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
            have m := knownWord_mem hw
            obtain ⟨_, w0, w1, hx⟩ := c2.holds.spec _ m
            exact ⟨ρ2, c1.then c2, use hx, (c2.wf.spec _ m).2, w0, w1⟩
          | none =>
            cases hk : knownValue s2.spec ⟨f, vs⟩ with
            | some v =>
              simp only [hw, hk] at h
              have := V.pure_ok h; injection this with e _; injection e with e1 e2; subst e1 e2
              have m := knownValue_mem hk
              exact ⟨ρ2, c1.then c2, use (c2.holds.spec _ m).2, (c2.wf.spec _ m).2, trivial⟩
            | none =>
              simp only [hw, hk] at h
              have sa2 := SRes.sem_agree (res := .list vs) sa ba (hb.mono c1.mono) c2.agree
              obtain ⟨hs, sem, bd, rv⟩ := scall_sound h c2.holds c2.wf ho (fun v m => SVal.bounded_mono c2.mono (ba v m))
                (fun v m => (SVal.valid_agree (ba v m) c2.agree).mp (va_v v m)) (semEnv ctx s0 ρ2 env) args sa2
              subst hs
              exact ⟨ρ2, c1.then c2, sem, bd, rv⟩
        vsplit at h
        · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
          have := V.pure_ok h1; injection this with e _; subst e
          exact held (Carried.here c1.holds c1.wf) h
        · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
          obtain ⟨ρ2, c2, _⟩ := D.use h1 c1.holds c1.wf ba va_v
          exact held c2 h
      · cases hw : wholeThing ctx f vs with
        | none =>
          simp only [hw] at h
          obtain ⟨hs, sem, bd, rv⟩ := scall_sound h c1.holds c1.wf ho ba va_v (semEnv ctx s0 ρ1 env) args sa
          subst hs
          exact ⟨ρ1, c1, sem, bd, rv⟩
        | some lq =>
          obtain ⟨l, q⟩ := lq
          simp only [hw] at h
          obtain ⟨lb, lv, bq, all, val⟩ := wholeThing_sound hw ho ba va_v sa
          obtain ⟨j, w, ρ2, ej, lt, _, el, c2, bd, vd, sem⟩ := thing_sound D h c1.holds c1.wf lb lv bq fun j hj _ => all j hj
          exact ⟨ρ2, c1.then c2, by rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact sem (val j w ej lt el), bd, vd⟩
  | ifx c a b =>
    have ihc := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf c) (by simp only [SExpr.ifx.sizeOf_spec]; omega) c rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have iha := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf a) (by simp only [SExpr.ifx.sizeOf_spec]; omega) a rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    have ihb := fun {env holdOk s s' res items rest ρ st} => ih_all (sizeOf b) (by simp only [SExpr.ifx.sizeOf_spec]; omega) b rfl (env := env) (holdOk := holdOk) (s := s) (s' := s') (res := res) (items := items) (rest := rest) (ρ := ρ) (st := st)
    intro env holdOk s s' res items rest ρ st h H wf hb hv hdef
    simp only [sevalWith] at h
    obtain ⟨⟨cv, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sc, bc, _⟩ := ihc e1 H wf hb hv (fun hh => by
      obtain ⟨hnn, _, hvv, _⟩ := hdef hh
      obtain ⟨t, htc⟩ := Value.ifx_cond_inv hvv
      exact ⟨hnn, .bool t, htc, trivial⟩)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    have heq1 := semEnv_agree (ctx := ctx) (s0 := s0) hb c1.agree
    cases cv with
    | tail _ _ => exact (refuse_ok h).elim
    | list _ => exact (refuse_ok h).elim
    | bit r =>
      simp only at h
      obtain ⟨⟨ra, s2⟩, r2, e2, h⟩ := V.bind_ok h
      obtain ⟨⟨rb, s3⟩, r3, e3, h⟩ := V.bind_ok h
      obtain ⟨ρ2, c2, sra, bra, vra⟩ := iha e2 c1.holds c1.wf hb1 hv1 (fun hf => by cases hf)
      have hb2 := hb1.mono c2.mono
      have hv2 := hv1.agree hb1 c2.agree
      obtain ⟨ρ3, c3, srb, brb, vrb⟩ := ihb e3 c2.holds c2.wf hb2 hv2 (fun hf => by cases hf)
      have hb3 := hb2.mono c3.mono
      have sc3 := SRes.sem_agree (SRes.sem_agree sc bc hb1 c2.agree) (SRes.bounded_mono c2.mono bc) hb2 c3.agree
      have sra3 := SRes.sem_agree sra bra hb2 c3.agree
      have vra3 := SRes.valid_agree bra c3.agree vra
      have br3 : bounded s3.nvars r := bounded_mono (Nat.le_trans c2.mono c3.mono) bc
      have bra3 := SRes.bounded_mono c3.mono bra
      obtain ⟨hr0, hr1, hvc⟩ := sc3
      have c13 := (c1.then c2).then c3
      have bit_num : ∀ {res_k : SRes} {s_out : Sym} {items_k rest_k : Items},
          ((do
            let (xa, s) ← numberV ctx deeper s3 ra
            let (xb, s) ← numberV ctx deeper s rb
            match Lin.isConst xa, Lin.isConst xb with
            | some ka, some kb =>
              pure (.val (.lin (Lin.add (Lin.const kb) (Lin.scale (ka - kb) r))), s)
            | _, _ =>
              if Lin.isConst xa = some 0 && isBit s.facts xb then
                let (rv, s') := symAndBitKnown s (Lin.sub (Lin.const 1) r) xb
                pure (.val (.lin rv), s')
              else if Lin.isConst xb = some 0 && isBit s.facts xa then
                let (rv, s') := symAndBitKnown s r xa
                pure (.val (.lin rv), s')
              else if Lin.isConst xa = some 1 && isBit s.facts xb then
                let (rv, s') := symOrBitKnown s r xb
                pure (.val (.lin rv), s')
              else if Lin.isConst xb = some 1 && isBit s.facts xa then
                let (rv, s') := symOrBitKnown s (Lin.sub (Lin.const 1) r) xa
                pure (.val (.lin rv), s')
              else do
                let lt ← isBelow s.facts r (Lin.const 1)
                pure (.val (.lin (if lt then xb else xa)), s)) : V (SRes × Sym)) items_k = .ok ((res_k, s_out), rest_k) →
          ∃ ρ', Carried ctx s0 ρ s ρ' s_out st ∧
            res_k.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.ifx c a b) ∧ res_k.bounded s_out.nvars ∧ res_k.valid ctx s0 ρ' := by
        intro _ _ _ _ hn
        obtain ⟨⟨xa, s4⟩, r4, e4, hn⟩ := V.bind_ok hn
        obtain ⟨⟨xb, s5⟩, r5, e5, hn⟩ := V.bind_ok hn
        obtain ⟨ρ4, c4, vxa, bxa⟩ := numberV_sound D c3.holds c3.wf e4 sra3 bra3 vra3
        have hb4 := hb3.mono c4.mono
        have srb4 := SRes.sem_agree srb brb hb3 c4.agree
        have vrb4 := SRes.valid_agree brb c4.agree vrb
        obtain ⟨ρ5, c5, vxb, bxb⟩ := numberV_sound D c4.holds c4.wf e5 srb4 (SRes.bounded_mono c4.mono brb) vrb4
        have c35 := c4.then c5
        have c15 := c13.then c35
        have br5 := bounded_mono c35.mono br3
        have er5 : ev ρ5 r = ev ρ3 r := (ev_agree br3 c35.agree).symm
        have hvc5 : Value ctx.defs (semEnv ctx s0 ρ5 env) c (.bool (decide (ev ρ5 r = 1))) := by
          rw [← semEnv_agree hb3 c35.agree, er5]; exact hvc
        have vxa5 : Value ctx.defs (semEnv ctx s0 ρ5 env) a (.int (ev ρ5 xa)) := by
          rw [← semEnv_agree hb3 c35.agree, ← ev_agree bxa c5.agree]; exact vxa
        have vxb5 : Value ctx.defs (semEnv ctx s0 ρ5 env) b (.int (ev ρ5 xb)) := by
          rw [← semEnv_agree hb4 c5.agree]; exact vxb
        have bxa5 := bounded_mono c5.mono bxa
        have hr05 : 0 ≤ ev ρ5 r := by omega
        have hr15 : ev ρ5 r ≤ 1 := by omega
        have hr01 : ev ρ5 r = 0 ∨ ev ρ5 r = 1 := by omega
        have bit_else : ∀ {res_k : SRes} {s_out : Sym} {items_k rest_k : Items},
            ((if Lin.isConst xa = some 0 && isBit s5.facts xb then
                let (rv, s') := symAndBitKnown s5 (Lin.sub (Lin.const 1) r) xb
                pure (.val (.lin rv), s')
              else if Lin.isConst xb = some 0 && isBit s5.facts xa then
                let (rv, s') := symAndBitKnown s5 r xa
                pure (.val (.lin rv), s')
              else if Lin.isConst xa = some 1 && isBit s5.facts xb then
                let (rv, s') := symOrBitKnown s5 r xb
                pure (.val (.lin rv), s')
              else if Lin.isConst xb = some 1 && isBit s5.facts xa then
                let (rv, s') := symOrBitKnown s5 (Lin.sub (Lin.const 1) r) xa
                pure (.val (.lin rv), s')
              else do
                let lt ← isBelow s5.facts r (Lin.const 1)
                pure (.val (.lin (if lt then xb else xa)), s5)) : V (SRes × Sym)) items_k = .ok ((res_k, s_out), rest_k) →
            ∃ ρ', Carried ctx s0 ρ s ρ' s_out st ∧
              res_k.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) (.ifx c a b) ∧ res_k.bounded s_out.nvars ∧ res_k.valid ctx s0 ρ' := by
          intro _ _ _ _ hn
          split at hn
          next h0b =>
            have := V.pure_ok hn; injection this with hp _; injection hp with he1 he2; subst he1 he2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h0b
            have exa : ev ρ5 xa = 0 := ev_isConst h0b.1
            obtain ⟨hb0, hb1b⟩ := isBit_sound h0b.2 c5.holds.facts
            have bnr : bounded s5.nvars (Lin.sub (Lin.const 1) r) := bounded_sub (bounded_const _ _) br5
            have hnr0 : 0 ≤ ev ρ5 (Lin.sub (Lin.const 1) r) := by rw [ev_sub, ev_const]; omega
            have hnr1 : ev ρ5 (Lin.sub (Lin.const 1) r) ≤ 1 := by rw [ev_sub, ev_const]; omega
            obtain ⟨ρ6, c6, brv, erv⟩ := symAndBitKnown_sound c5.holds c5.wf hnr0 hnr1 bnr hb0 hb1b bxb
            refine ⟨ρ6, c15.then c6, ?_, brv, trivial⟩
            show Value ctx.defs (semEnv ctx s0 ρ6 env) (.ifx c a b) (.int (ev ρ6 (symAndBitKnown s5 (Lin.sub (Lin.const 1) r) xb).1))
            rw [← semEnv_agree (hb4.mono c5.mono) c6.agree, erv, ev_sub, ev_const]
            rcases hr01 with h0 | h1
            · rw [h0] at hvc5 ⊢
              have hxbb : (ev ρ5 xb).toNat ≤ 1 := by omega
              have eqv : (((1 &&& (ev ρ5 xb).toNat : Nat) : Int)) = ev ρ5 xb := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxbb with h | h <;> simp [h] <;> omega
              simp only [Int.sub_zero, Int.toNat_one]
              rw [eqv]
              exact (Value.ifx hvc5 _).mpr (by simpa using vxb5)
            · rw [h1] at hvc5 ⊢
              simp only [Int.sub_self, Int.toNat_zero, Nat.zero_and, Int.natCast_zero]
              exact (Value.ifx hvc5 _).mpr (by simpa [exa] using vxa5)
          next =>
            split at hn
            next hb0 =>
              have := V.pure_ok hn; injection this with hp _; injection hp with he1 he2; subst he1 he2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb0
              have exb : ev ρ5 xb = 0 := ev_isConst hb0.1
              obtain ⟨ha0, ha1⟩ := isBit_sound hb0.2 c5.holds.facts
              obtain ⟨ρ6, c6, brv, erv⟩ := symAndBitKnown_sound c5.holds c5.wf hr05 hr15 br5 ha0 ha1 bxa5
              refine ⟨ρ6, c15.then c6, ?_, brv, trivial⟩
              show Value ctx.defs (semEnv ctx s0 ρ6 env) (.ifx c a b) (.int (ev ρ6 (symAndBitKnown s5 r xa).1))
              rw [← semEnv_agree (hb4.mono c5.mono) c6.agree, erv]
              rcases hr01 with h0 | h1
              · rw [h0] at hvc5 ⊢
                simp only [Int.toNat_zero, Nat.zero_and, Int.natCast_zero]
                exact (Value.ifx hvc5 _).mpr (by simpa [exb] using vxb5)
              · rw [h1] at hvc5 ⊢
                have hxaa : (ev ρ5 xa).toNat ≤ 1 := by omega
                have eqv : (((1 &&& (ev ρ5 xa).toNat : Nat) : Int)) = ev ρ5 xa := by
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxaa with h | h <;> simp [h] <;> omega
                simp only [Int.toNat_one]
                rw [eqv]
                exact (Value.ifx hvc5 _).mpr (by simpa using vxa5)
            next =>
              split at hn
              next h1b =>
                have := V.pure_ok hn; injection this with hp _; injection hp with he1 he2; subst he1 he2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1b
                have exa : ev ρ5 xa = 1 := ev_isConst h1b.1
                obtain ⟨hb0, hb1b⟩ := isBit_sound h1b.2 c5.holds.facts
                obtain ⟨ρ6, c6, brv, erv⟩ := symOrBitKnown_sound c5.holds c5.wf hr05 hr15 br5 hb0 hb1b bxb
                refine ⟨ρ6, c15.then c6, ?_, brv, trivial⟩
                show Value ctx.defs (semEnv ctx s0 ρ6 env) (.ifx c a b) (.int (ev ρ6 (symOrBitKnown s5 r xb).1))
                rw [← semEnv_agree (hb4.mono c5.mono) c6.agree, erv]
                rcases hr01 with h0 | h1
                · rw [h0] at hvc5 ⊢
                  simp only [Int.toNat_zero, Nat.zero_or]
                  have eqv : ((ev ρ5 xb).toNat : Int) = ev ρ5 xb := Int.toNat_of_nonneg hb0
                  rw [eqv]
                  exact (Value.ifx hvc5 _).mpr (by simpa using vxb5)
                · rw [h1] at hvc5 ⊢
                  have hxbb : (ev ρ5 xb).toNat ≤ 1 := by omega
                  have eqv : (((1 ||| (ev ρ5 xb).toNat : Nat) : Int)) = 1 := by
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxbb with h | h <;> simp [h]
                  simp only [Int.toNat_one]
                  rw [eqv]
                  exact (Value.ifx hvc5 _).mpr (by simpa [exa] using vxa5)
              next =>
                split at hn
                next hb1 =>
                  have := V.pure_ok hn; injection this with hp _; injection hp with he1 he2; subst he1 he2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
                  have exb : ev ρ5 xb = 1 := ev_isConst hb1.1
                  obtain ⟨ha0, ha1⟩ := isBit_sound hb1.2 c5.holds.facts
                  have bnr : bounded s5.nvars (Lin.sub (Lin.const 1) r) := bounded_sub (bounded_const _ _) br5
                  have hnr0 : 0 ≤ ev ρ5 (Lin.sub (Lin.const 1) r) := by rw [ev_sub, ev_const]; omega
                  have hnr1 : ev ρ5 (Lin.sub (Lin.const 1) r) ≤ 1 := by rw [ev_sub, ev_const]; omega
                  obtain ⟨ρ6, c6, brv, erv⟩ := symOrBitKnown_sound c5.holds c5.wf hnr0 hnr1 bnr ha0 ha1 bxa5
                  refine ⟨ρ6, c15.then c6, ?_, brv, trivial⟩
                  show Value ctx.defs (semEnv ctx s0 ρ6 env) (.ifx c a b) (.int (ev ρ6 (symOrBitKnown s5 (Lin.sub (Lin.const 1) r) xa).1))
                  rw [← semEnv_agree (hb4.mono c5.mono) c6.agree, erv, ev_sub, ev_const]
                  rcases hr01 with h0 | h1
                  · rw [h0] at hvc5 ⊢
                    have hxaa : (ev ρ5 xa).toNat ≤ 1 := by omega
                    have eqv : (((1 ||| (ev ρ5 xa).toNat : Nat) : Int)) = 1 := by
                      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxaa with h | h <;> simp [h]
                    simp only [Int.sub_zero, Int.toNat_one]
                    rw [eqv]
                    exact (Value.ifx hvc5 _).mpr (by simpa [exb] using vxb5)
                  · rw [h1] at hvc5 ⊢
                    simp only [Int.sub_self, Int.toNat_zero, Nat.zero_or]
                    have eqv : ((ev ρ5 xa).toNat : Int) = ev ρ5 xa := Int.toNat_of_nonneg ha0
                    rw [eqv]
                    exact (Value.ifx hvc5 _).mpr (by simpa using vxa5)
                next =>
                  obtain ⟨lt, r6, e6, hn⟩ := V.bind_ok hn
                  have hlt := isBelow_sound e6 ρ5 c5.holds.facts
                  rw [ev_const] at hlt
                  have := V.pure_ok hn; injection this with hp _; injection hp with he1 he2; subst he1 he2
                  cases lt with
                  | true =>
                    have hr0' : ev ρ5 r = 0 := by
                      have : ev ρ5 r < 1 := by simpa using hlt
                      omega
                    refine ⟨ρ5, c15, ?_, bxb, trivial⟩
                    show Value ctx.defs (semEnv ctx s0 ρ5 env) (.ifx c a b) (.int (ev ρ5 xb))
                    rw [hr0'] at hvc5
                    exact (Value.ifx hvc5 _).mpr vxb5
                  | false =>
                    have hr1' : ev ρ5 r = 1 := by
                      have : ¬(ev ρ5 r < 1) := by simpa using hlt
                      omega
                    refine ⟨ρ5, c15, ?_, bxa5, trivial⟩
                    show Value ctx.defs (semEnv ctx s0 ρ5 env) (.ifx c a b) (.int (ev ρ5 xa))
                    rw [hr1'] at hvc5
                    exact (Value.ifx hvc5 _).mpr vxa5
        dsimp only at hn
        cases hca : Lin.isConst xa with
        | some ka =>
          cases hcb : Lin.isConst xb with
          | some kb =>
            simp only [hca, hcb] at hn
            have := V.pure_ok hn; injection this with hp _; injection hp with he1 he2; subst he1 he2
            have exa : ev ρ5 xa = ka := ev_isConst hca
            have exb : ev ρ5 xb = kb := ev_isConst hcb
            refine ⟨ρ5, c15, ?_, bounded_add (bounded_const _ _) (bounded_scale _ br5), trivial⟩
            show Value ctx.defs (semEnv ctx s0 ρ5 env) (.ifx c a b)
              (.int (ev ρ5 (Lin.add (Lin.const kb) (Lin.scale (ka - kb) r))))
            rw [ev_add, ev_const, ev_scale]
            rcases hr01 with h0 | h1
            · rw [h0] at hvc5 ⊢
              have hval : kb + (ka - kb) * 0 = kb := by omega
              rw [hval]; exact (Value.ifx hvc5 _).mpr (by simpa [exb] using vxb5)
            · rw [h1] at hvc5 ⊢
              have hval : kb + (ka - kb) * 1 = ka := by omega
              rw [hval]; exact (Value.ifx hvc5 _).mpr (by simpa [exa] using vxa5)
          | none =>
            simp only [hca, hcb] at hn
            exact bit_else (by simpa [hca, hcb] using hn)
        | none =>
          simp only [hca] at hn
          exact bit_else (by simpa [hca] using hn)
      cases ra with
      | bit xa =>
        cases rb with
        | val vb =>
          cases vb with
          | bool tb =>
            cases tb with
            | false =>
              simp only at h
              have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
              obtain ⟨ha0, ha1, hva⟩ := sra3
              obtain ⟨ρ4, c4, brv, erv⟩ := symAndBitKnown_sound c3.holds c3.wf hr0 hr1 br3 ha0 ha1 bra3
              refine ⟨ρ4, c13.then c4, ?_, brv, trivial⟩
              have h01 : 0 ≤ ev ρ4 (symAndBitKnown s3 r xa).1 ∧ ev ρ4 (symAndBitKnown s3 r xa).1 ≤ 1 := by
                rw [erv]
                have h1 : (ev ρ3 r).toNat ≤ 1 := by omega
                have h2 : (ev ρ3 xa).toNat ≤ 1 := by omega
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp [h1, h2]
              refine ⟨h01.1, h01.2, ?_⟩
              rw [← semEnv_agree hb3 c4.agree, erv]
              have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
              rcases hr01 with h0 | h1
              · rw [h0] at hvc ⊢; simp only [Int.toNat_zero, Nat.zero_and, Int.natCast_zero]; exact (Value.ifx hvc _).mpr srb
              · rw [h1] at hvc ⊢
                have hxa01 : ev ρ3 xa = 0 ∨ ev ρ3 xa = 1 := by omega
                rcases hxa01 with ha | ha <;> rw [ha] at hva ⊢ <;> simpa using (Value.ifx hvc _).mpr hva
            | true =>
              simp only at h
              have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
              obtain ⟨ha0, ha1, hva⟩ := sra3
              have bnr : bounded s3.nvars (Lin.sub (Lin.const 1) r) := bounded_sub (bounded_const _ _) br3
              have hnr0 : 0 ≤ ev ρ3 (Lin.sub (Lin.const 1) r) := by rw [ev_sub, ev_const]; omega
              have hnr1 : ev ρ3 (Lin.sub (Lin.const 1) r) ≤ 1 := by rw [ev_sub, ev_const]; omega
              obtain ⟨ρ4, c4, brv, erv⟩ := symOrBitKnown_sound c3.holds c3.wf hnr0 hnr1 bnr ha0 ha1 bra3
              refine ⟨ρ4, c13.then c4, ?_, brv, trivial⟩
              have h01 : 0 ≤ ev ρ4 (symOrBitKnown s3 (Lin.sub (Lin.const 1) r) xa).1 ∧ ev ρ4 (symOrBitKnown s3 (Lin.sub (Lin.const 1) r) xa).1 ≤ 1 := by
                rw [erv]
                have h1 : (ev ρ3 (Lin.sub (Lin.const 1) r)).toNat ≤ 1 := by omega
                have h2 : (ev ρ3 xa).toNat ≤ 1 := by omega
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;>
                rw [h1, h2] <;> decide
              refine ⟨h01.1, h01.2, ?_⟩
              rw [← semEnv_agree hb3 c4.agree, erv, ev_sub, ev_const]
              have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
              rcases hr01 with h0 | h1
              · rw [h0] at hvc ⊢
                have hxa01 : ev ρ3 xa = 0 ∨ ev ρ3 xa = 1 := by omega
                rcases hxa01 with ha | ha <;> rw [ha] at hva ⊢ <;> (simp only [SRes.sem, semv] at srb; simpa using (Value.ifx hvc _).mpr srb)
              · rw [h1] at hvc ⊢
                have hxa01 : ev ρ3 xa = 0 ∨ ev ρ3 xa = 1 := by omega
                rcases hxa01 with ha | ha <;> rw [ha] at hva ⊢ <;> simpa using (Value.ifx hvc _).mpr hva
          | _ => simp only at h; exact bit_num h
        | bit xb =>
          simp only at h
          obtain ⟨lt, r4, e4, h⟩ := V.bind_ok h
          have hlt := isBelow_sound e4 ρ3 c3.holds.facts
          rw [ev_const] at hlt
          have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
          obtain ⟨ha0, ha1, hva⟩ := sra3
          obtain ⟨hb0, hb1b, hvb⟩ := srb
          cases lt with
          | true =>
            have hr0' : ev ρ3 r = 0 := by
              have : ev ρ3 r < 1 := by simpa using hlt
              omega
            refine ⟨ρ3, c13, ⟨hb0, hb1b, ?_⟩, brb, trivial⟩
            rw [hr0'] at hvc
            exact (Value.ifx hvc _).mpr hvb
          | false =>
            have hr1' : ev ρ3 r = 1 := by
              have : ¬(ev ρ3 r < 1) := by simpa using hlt
              omega
            refine ⟨ρ3, c13, ⟨ha0, ha1, ?_⟩, bra3, trivial⟩
            rw [hr1'] at hvc
            exact (Value.ifx hvc _).mpr hva
        | tail _ _ | list _ => simp only at h; exact bit_num h
      | val va =>
        cases va with
        | bool ta =>
          cases rb with
          | bit xb =>
            cases ta with
            | true =>
              simp only at h
              have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
              obtain ⟨hb0, hb1b, hvb⟩ := srb
              obtain ⟨ρ4, c4, brv, erv⟩ := symOrBitKnown_sound c3.holds c3.wf hr0 hr1 br3 hb0 hb1b brb
              refine ⟨ρ4, c13.then c4, ?_, brv, trivial⟩
              have h01 : 0 ≤ ev ρ4 (symOrBitKnown s3 r xb).1 ∧ ev ρ4 (symOrBitKnown s3 r xb).1 ≤ 1 := by
                rw [erv]
                have h1 : (ev ρ3 r).toNat ≤ 1 := by omega
                have h2 : (ev ρ3 xb).toNat ≤ 1 := by omega
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp [h1, h2]
              refine ⟨h01.1, h01.2, ?_⟩
              rw [← semEnv_agree hb3 c4.agree, erv]
              have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
              rcases hr01 with h0 | h1
              · rw [h0] at hvc ⊢
                have hxb01 : ev ρ3 xb = 0 ∨ ev ρ3 xb = 1 := by omega
                rcases hxb01 with hxb | hxb <;> rw [hxb] at hvb ⊢ <;> simpa using (Value.ifx hvc _).mpr hvb
              · rw [h1] at hvc ⊢
                have hxb01 : ev ρ3 xb = 0 ∨ ev ρ3 xb = 1 := by omega
                rcases hxb01 with hxb | hxb <;> rw [hxb] at hvb ⊢ <;>
                  (simp only [SRes.sem, semv] at sra3; simpa using (Value.ifx hvc _).mpr sra3)
            | false =>
              simp only at h
              have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
              obtain ⟨hb0, hb1b, hvb⟩ := srb
              have bnr : bounded s3.nvars (Lin.sub (Lin.const 1) r) := bounded_sub (bounded_const _ _) br3
              have hnr0 : 0 ≤ ev ρ3 (Lin.sub (Lin.const 1) r) := by rw [ev_sub, ev_const]; omega
              have hnr1 : ev ρ3 (Lin.sub (Lin.const 1) r) ≤ 1 := by rw [ev_sub, ev_const]; omega
              obtain ⟨ρ4, c4, brv, erv⟩ := symAndBitKnown_sound c3.holds c3.wf hnr0 hnr1 bnr hb0 hb1b brb
              refine ⟨ρ4, c13.then c4, ?_, brv, trivial⟩
              have h01 : 0 ≤ ev ρ4 (symAndBitKnown s3 (Lin.sub (Lin.const 1) r) xb).1 ∧ ev ρ4 (symAndBitKnown s3 (Lin.sub (Lin.const 1) r) xb).1 ≤ 1 := by
                rw [erv]
                have h1 : (ev ρ3 (Lin.sub (Lin.const 1) r)).toNat ≤ 1 := by omega
                have h2 : (ev ρ3 xb).toNat ≤ 1 := by omega
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;>
                rw [h1, h2] <;> decide
              refine ⟨h01.1, h01.2, ?_⟩
              rw [← semEnv_agree hb3 c4.agree, erv, ev_sub, ev_const]
              have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
              rcases hr01 with h0 | h1
              · rw [h0] at hvc ⊢
                have hxb01 : ev ρ3 xb = 0 ∨ ev ρ3 xb = 1 := by omega
                rcases hxb01 with hxb | hxb <;> rw [hxb] at hvb ⊢ <;> simpa using (Value.ifx hvc _).mpr hvb
              · rw [h1] at hvc ⊢
                simp only [Int.sub_self, Int.toNat_zero, Nat.zero_and, Int.natCast_zero]
                simp only [SRes.sem, semv] at sra3
                exact (Value.ifx hvc _).mpr sra3
          | val vb =>
            cases vb with
            | bool tb =>
              cases ta <;> cases tb
              · simp only at h
                have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
                refine ⟨ρ3, c13, ?_, trivial, trivial⟩
                simp only [SRes.sem, semv] at sra3 srb ⊢
                have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
                rcases hr01 with h0 | h1
                · rw [h0] at hvc; exact (Value.ifx hvc _).mpr srb
                · rw [h1] at hvc; exact (Value.ifx hvc _).mpr sra3
              · simp only at h
                have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
                refine ⟨ρ3, c13, ?_, bounded_sub (bounded_const _ _) br3, trivial⟩
                refine ⟨by rw [ev_sub, ev_const]; omega, by rw [ev_sub, ev_const]; omega, ?_⟩
                rw [ev_sub, ev_const]
                simp only [SRes.sem, semv] at sra3 srb
                have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
                rcases hr01 with h0 | h1
                · rw [h0] at hvc ⊢; simpa using (Value.ifx hvc _).mpr srb
                · rw [h1] at hvc ⊢; simpa using (Value.ifx hvc _).mpr sra3
              · simp only at h
                have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
                refine ⟨ρ3, c13, ⟨hr0, hr1, ?_⟩, br3, trivial⟩
                simp only [SRes.sem, semv] at sra3 srb
                have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
                rcases hr01 with h0 | h1
                · rw [h0] at hvc ⊢; simpa using (Value.ifx hvc _).mpr srb
                · rw [h1] at hvc ⊢; simpa using (Value.ifx hvc _).mpr sra3
              · simp only at h
                have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
                refine ⟨ρ3, c13, ?_, trivial, trivial⟩
                simp only [SRes.sem, semv] at sra3 srb ⊢
                have hr01 : ev ρ3 r = 0 ∨ ev ρ3 r = 1 := by omega
                rcases hr01 with h0 | h1
                · rw [h0] at hvc; exact (Value.ifx hvc _).mpr srb
                · rw [h1] at hvc; exact (Value.ifx hvc _).mpr sra3
            | _ => simp only at h; exact bit_num h
          | tail _ _ | list _ => simp only at h; exact bit_num h
        | word xa =>
          cases rb with
          | val vb =>
            cases vb with
            | word xb =>
              simp only at h
              obtain ⟨lt, _, e4, h⟩ := V.bind_ok h
              have hlt := isBelow_sound e4 ρ3 c3.holds.facts
              rw [ev_const] at hlt
              have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
              cases lt with
              | true =>
                have h0 : ev ρ3 r = 0 := by have : ev ρ3 r < 1 := by simpa using hlt
                                            omega
                rw [h0] at hvc
                exact ⟨ρ3, c13, (Value.ifx hvc _).mpr srb, brb, vrb⟩
              | false =>
                have h1 : ev ρ3 r = 1 := by have : ¬(ev ρ3 r < 1) := by simpa using hlt
                                            omega
                rw [h1] at hvc
                exact ⟨ρ3, c13, (Value.ifx hvc _).mpr sra3, bra3, vra3⟩
            | _ => simp only at h; exact bit_num h
          | _ => simp only at h; exact bit_num h
        | counter xa =>
          cases rb with
          | val vb =>
            cases vb with
            | counter xb =>
              simp only at h
              obtain ⟨lt, _, e4, h⟩ := V.bind_ok h
              have hlt := isBelow_sound e4 ρ3 c3.holds.facts
              rw [ev_const] at hlt
              have := V.pure_ok h; injection this with hp _; injection hp with he1 he2; subst he1 he2
              cases lt with
              | true =>
                have h0 : ev ρ3 r = 0 := by have : ev ρ3 r < 1 := by simpa using hlt
                                            omega
                rw [h0] at hvc
                exact ⟨ρ3, c13, (Value.ifx hvc _).mpr srb, brb, vrb⟩
              | false =>
                have h1 : ev ρ3 r = 1 := by have : ¬(ev ρ3 r < 1) := by simpa using hlt
                                            omega
                rw [h1] at hvc
                exact ⟨ρ3, c13, (Value.ifx hvc _).mpr sra3, bra3, vra3⟩
            | _ => simp only at h; exact bit_num h
          | _ => simp only at h; exact bit_num h
        | _ => simp only at h; exact bit_num h
      | tail _ _ | list _ => simp only at h; exact bit_num h
    | val cv =>
      cases cv with
      | bool t =>
        simp only at h
        cases t with
        | true =>
          simp only [if_true] at h
          obtain ⟨⟨r, s2⟩, r2, e2, h⟩ := V.bind_ok h
          obtain ⟨ρ2, c2, sr, br, vr⟩ := iha e2 c1.holds c1.wf hb1 hv1 (fun hh => by
            obtain ⟨hnn, v, hvv, hsc⟩ := hdef hh
            rw [← heq1]
            have hvc : Value ctx.defs (semEnv ctx s0 ρ env) c (.bool true) := by rw [heq1]; exact sc
            exact ⟨hnn, v, (Value.ifx hvc v).mp hvv, hsc⟩)
          have sc2 := SRes.sem_agree sc bc hb1 c2.agree
          simp only [SRes.sem, semv] at sc2
          obtain ⟨hres, hs, nl⟩ := ifx_finish h
          subst hres hs
          refine ⟨ρ2, c1.then c2, ?_, br, vr⟩
          cases r with
          | list vs => exact (nl vs rfl).elim
          | val v => exact (Value.ifx sc2 _).mpr sr
          | tail c' isByte => exact ⟨fun x => (Value.ifx sc2 x).trans (sr.1 x), sr.2⟩
          | bit r' => exact ⟨sr.1, sr.2.1, (Value.ifx sc2 _).mpr sr.2.2⟩
        | false =>
          simp only [Bool.false_eq_true, if_false] at h
          obtain ⟨⟨r, s2⟩, r2, e2, h⟩ := V.bind_ok h
          obtain ⟨ρ2, c2, sr, br, vr⟩ := ihb e2 c1.holds c1.wf hb1 hv1 (fun hh => by
            obtain ⟨hnn, v, hvv, hsc⟩ := hdef hh
            rw [← heq1]
            have hvc : Value ctx.defs (semEnv ctx s0 ρ env) c (.bool false) := by rw [heq1]; exact sc
            exact ⟨hnn, v, (Value.ifx hvc v).mp hvv, hsc⟩)
          have sc2 := SRes.sem_agree sc bc hb1 c2.agree
          simp only [SRes.sem, semv] at sc2
          obtain ⟨hres, hs, nl⟩ := ifx_finish h
          subst hres hs
          refine ⟨ρ2, c1.then c2, ?_, br, vr⟩
          cases r with
          | list vs => exact (nl vs rfl).elim
          | val v => exact (Value.ifx sc2 _).mpr sr
          | tail c' isByte => exact ⟨fun x => (Value.ifx sc2 x).trans (sr.1 x), sr.2⟩
          | bit r' => exact ⟨sr.1, sr.2.1, (Value.ifx sc2 _).mpr sr.2.2⟩
      | _ => exact (refuse_ok h).elim

theorem sevalWith_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper}
    (D : DeeperSound ctx s0 deeper) (env : List (String × SVal)) :
    ∀ (e : SExpr) {holdOk : Bool} {s s' : Sym} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State},
    sevalWith ctx deeper holdOk env s e items = .ok ((res, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (holdOk = true → EnvNonneg (semEnv ctx s0 ρ env) ∧ ∃ v, Value ctx.defs (semEnv ctx s0 ρ env) e v ∧ v.isScalar) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e ∧
      res.bounded s'.nvars ∧ res.valid ctx s0 ρ' :=
  fun e => sevalWith_sound_aux E D e

/-! ## Uses of definitions: opening one, and which are the same -/

theorem mem_zip_right {α β : Type} : ∀ {l : List α} {m : List β} {a : α} {b : β}, (a, b) ∈ l.zip m → b ∈ m
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: l, y :: m, a, b, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · injection h with h1 h2; subst h2; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_zip_right h)

theorem Holds.withSpec {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (f : SFact) (hf : f.holds ctx s0 ρ) : Holds ctx s0 ρ { s with spec := f :: s.spec } st :=
  ⟨H.entry, H.reg, H.small, H.zf, H.cf, H.facts, H.bytes,
   fun g m => by
     cases m with
     | head => exact hf
     | tail _ m => exact H.spec g m,
   H.mem, H.words, H.known, H.pieces, H.vecIntact, H.mutBytes⟩

theorem WF.withSpec {s : Sym} (wf : WF ctx s) (f : SFact) (hf : f.bounded s.nvars) : WF ctx { s with spec := f :: s.spec } :=
  { wf with
    words := wf.words.mono rfl rfl (Nat.le_refl _)
    spec := fun g m => (List.mem_cons.mp m).elim (fun e => e ▸ hf) (wf.spec g) }

theorem openCallWith_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {deeper : Deeper}
    (D : DeeperSound ctx s0 deeper) {s s' : Sym} {hi : Option Nat} {c : SCall} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : openCallWith ctx deeper s c items = .ok ((s', hi), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hc : c.bounded s.nvars) (hcv : c.valid ctx s0 ρ) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ b, hi = some b → ∃ n : Nat, n < b ∧ CallValue ctx s0 ρ' c (.int n)) := by
  cases hd : findDef ctx.defs c.f with
  | none => simp only [openCallWith, hd] at h; exact (refuse_ok h).elim
  | some d =>
    simp only [openCallWith, hd] at h
    split at h
    next => exact (refuse_ok h).elim
    next =>
      obtain ⟨⟨res, s1⟩, r1, e1, h⟩ := V.bind_ok h
      have hbenv : EnvB s.nvars (d.params.zip c.args) := fun nv m => hc nv.2 (mem_zip_right m)
      have hvenv : EnvV ctx s0 ρ (d.params.zip c.args) := fun nv m => hcv nv.2 (mem_zip_right m)
      have hhold : (((knownDefinedNat s.spec c).isSome || (knownValue s.spec c).isSome) &&
          c.args.all (fun | .lin r => knownNonneg s r || plain s.facts r | .items _ => false | _ => true)) = true →
          EnvNonneg (semEnv ctx s0 ρ (d.params.zip c.args)) ∧
          ∃ v, Value ctx.defs (semEnv ctx s0 ρ (d.params.zip c.args)) d.body v ∧ v.isScalar := by
        intro hh
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hh
        obtain ⟨hdef, hargs⟩ := hh
        refine ⟨?_, ?_⟩
        · intro kv hkv
          rw [semEnv_zip] at hkv
          have hmem := mem_zip_right hkv
          obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
          rw [← heq]
          have hnn := hargs a ha
          cases a with
          | lin r =>
            simp only [Bool.or_eq_true] at hnn
            simp only [semv, Val.nonneg]
            rcases hnn with h1 | h2
            · exact knownNonneg_sound H h1
            · exact holds_iff.mp (plain_sound h2 ρ H.facts)
          | region k =>
            simp only [semv]; split <;> exact Val.nonneg_bytes _
          | slice k off len =>
            simp only [semv]; split <;> exact Val.nonneg_bytes _
          | bool b => trivial
          | counter _ => trivial
          | made _ _ _ _ _ _ => exact Val.nonneg_bytes _
          | inRun w => simp only [semv]; split <;> exact Val.nonneg_bytes _
          | put base pv vv =>
            have hva := hcv (.put base pv vv) ha
            cases hml : mutValLen ctx base with
            | none => simp [SVal.valid, hml] at hva
            | some n =>
              obtain ⟨bs, _, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.put base pv vv) = some n from hml) hva
              rw [hsem]; exact Val.nonneg_bytes bs
          | mutCall len fn args =>
            have hva := hcv (.mutCall len fn args) ha
            obtain ⟨bs, _, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.mutCall len fn args) = some len from rfl) hva
            rw [hsem]; exact Val.nonneg_bytes bs
          | word r => trivial
          | words v =>
            obtain ⟨_, l, ws, el, ew⟩ := hcv (.words v) ha
            simp only [semv, el, ew, Option.getD_some]
            exact toWords_nonneg ew
          | items _ => cases hnn
        · rw [semEnv_zip]
          rcases hdef with hdn | hkv
          · cases hkd : knownDefinedNat s.spec c with
            | none => simp [hkd] at hdn
            | some hi0 =>
              obtain ⟨n0, _, hcv0⟩ := knownDefinedNat_sound hkd H.spec
              simp only [CallValue, hd] at hcv0
              exact ⟨.int n0, hcv0, trivial⟩
          · cases hkv0 : knownValue s.spec c with
            | none => simp [hkv0] at hkv
            | some v0 =>
              have hm0 := H.spec _ (knownValue_mem hkv0)
              simp only [SFact.holds, CallValue, hd] at hm0
              exact ⟨.int (ev ρ v0), hm0.2, trivial⟩
      obtain ⟨ρ1, c1, sem, bd, rv⟩ := sevalWith_sound E D _ d.body e1 H wf hbenv hvenv hhold
      rw [semEnv_zip] at sem
      have hc1 := SCall.bounded_mono c1.mono hc
      have hcv1 := (SCall.valid_agree hc c1.agree).mp hcv
      cases res with
      | list _ | bit _ => exact (refuse_ok h).elim
      | tail c' hi' =>
        simp only at h
        have hsame_c : ∀ x, CallValue ctx s0 ρ1 c x ↔ CallValue ctx s0 ρ1 c' x := fun x => by
          simp only [CallValue, hd]
          exact sem.1 x
        have hhi_ret : ∀ b, hi' = some b → ∃ m : Nat, m < b ∧ CallValue ctx s0 ρ1 c (.int m) := fun b hb => by
          obtain ⟨m, hmlt, hbv⟩ := sem.2 b hb
          exact ⟨m, hmlt, (hsame_c _).mpr hbv⟩
        cases hkd : knownDefinedNat s1.spec c with
        | some hi0 =>
          simp only [hkd] at h
          have := V.pure_ok h
          injection this with h1 _
          injection h1 with h1 h2
          subst h1 h2
          obtain ⟨n0, hlt0, hcv0⟩ := knownDefinedNat_sound hkd c1.holds.spec
          have hdn : SFact.holds ctx s0 ρ1 (.definedNat c' (mergeHi hi0 hi)) := by
            refine ⟨rv, n0, fun b hb => ?_, (hsame_c _).mp hcv0⟩
            cases hi0 with
            | none =>
              obtain ⟨m, hmlt, hmv⟩ := sem.2 b (by simpa [mergeHi] using hb)
              have huniq := CallValue.unique ((hsame_c _).mp hcv0) hmv
              injection huniq with hni
              have : n0 = m := by omega
              subst this; exact hmlt
            | some bx =>
              cases hi with
              | none =>
                simp only [mergeHi] at hb; injection hb with h_eq; subst h_eq
                exact hlt0 bx rfl
              | some by_ =>
                obtain ⟨m, hmlt, hmv⟩ := sem.2 by_ rfl
                have huniq := CallValue.unique ((hsame_c _).mp hcv0) hmv
                injection huniq with hni
                have : n0 = m := by omega
                subst this
                simp only [mergeHi] at hb; injection hb with h_eq; subst h_eq
                exact Nat.lt_min.mpr ⟨hlt0 bx rfl, hmlt⟩
          exact ⟨ρ1, ⟨c1.agree, c1.mono,
            (c1.holds.withSpec (.definedNat c' (mergeHi hi0 hi)) hdn).withSpec (.same c c') ⟨hcv1, rv, hsame_c⟩,
            (c1.wf.withSpec (.definedNat c' (mergeHi hi0 hi)) bd).withSpec (.same c c') ⟨hc1, bd⟩⟩, hhi_ret⟩
        | none =>
          simp only [hkd] at h
          cases hi' with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            have := V.pure_ok h
            injection this with h1 _
            injection h1 with h1 h2
            subst h1 h2
            exact ⟨ρ1, ⟨c1.agree, c1.mono, c1.holds.withSpec _ ⟨hcv1, rv, hsame_c⟩, c1.wf.withSpec _ ⟨hc1, bd⟩⟩, hhi_ret⟩
          | some b0 =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            have := V.pure_ok h
            injection this with h1 _
            injection h1 with h1 h2
            subst h1 h2
            obtain ⟨m, hmlt, hmv⟩ := sem.2 b0 rfl
            have hdn : SFact.holds ctx s0 ρ1 (.definedNat c' (some b0)) :=
              ⟨rv, m, fun b hb => by injection hb with h_eq; subst h_eq; exact hmlt, hmv⟩
            exact ⟨ρ1, ⟨c1.agree, c1.mono,
              (c1.holds.withSpec (.definedNat c' (some b0)) hdn).withSpec (.same c c') ⟨hcv1, rv, hsame_c⟩,
              (c1.wf.withSpec (.definedNat c' (some b0)) bd).withSpec (.same c c') ⟨hc1, bd⟩⟩, hhi_ret⟩
      | val v =>
        cases v with
        | lin v =>
          simp only at h
          have := V.pure_ok h
          injection this with h1 _
          injection h1 with h1 h2
          subst h1 h2
          have hreach : ∀ c0 ∈ reach s1.spec (s1.spec.length + 1) [c], Eqv ctx s0 ρ1 c c0 :=
            reach_sound c s1.spec c1.holds.spec _ [c] (fun x hx => by
              simp only [List.mem_singleton] at hx; subst hx; exact fun _ => Iff.rfl)
          have heq_ok : ∀ f ∈ ((reach s1.spec (s1.spec.length + 1) [c]).filterMap (knownValue s1.spec)).flatMap
              (fun v0 => [Lin.sub v0 v, Lin.sub v v0]), f.holds ρ1 ∧ bounded s1.nvars f := by
            intro f mf
            obtain ⟨v0, mv0, mf'⟩ := List.mem_flatMap.mp mf
            obtain ⟨c0, mc0, hkv0⟩ := List.mem_filterMap.mp mv0
            have hm0 := knownValue_mem hkv0
            have hv0_cv : CallValue ctx s0 ρ1 c0 (.int (ev ρ1 v0)) := (c1.holds.spec _ hm0).2
            have hv0_bd : bounded s1.nvars v0 := (c1.wf.spec _ hm0).2
            have hcv_c : CallValue ctx s0 ρ1 c (.int (ev ρ1 v0)) := (hreach c0 mc0 (.int (ev ρ1 v0))).mpr hv0_cv
            unfold CallValue at hcv_c
            simp only [hd] at hcv_c
            have heq_val := Value.unique hcv_c sem
            injection heq_val with heq_int
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mf'
            rcases mf' with rfl | rfl
            · exact ⟨by rw [holds_iff, ev_sub, heq_int]; omega, bounded_sub hv0_bd bd⟩
            · exact ⟨by rw [holds_iff, ev_sub, heq_int]; omega, bounded_sub bd hv0_bd⟩
          have hH : Holds ctx s0 ρ1 { s1 with
              facts := (((reach s1.spec (s1.spec.length + 1) [c]).filterMap (knownValue s1.spec)).flatMap
                fun v0 => [Lin.sub v0 v, Lin.sub v v0]) ++ s1.facts,
              spec := .value c v :: s1.spec } st :=
            { c1.holds with
              facts := fun f mf => (List.mem_append.mp mf).elim (fun m => (heq_ok f m).1) (c1.holds.facts f),
              spec := fun f mf => by
                rcases List.mem_cons.mp mf with rfl | mf
                · exact ⟨hcv1, by simp only [CallValue, hd]; exact sem⟩
                · exact c1.holds.spec f mf }
          have hW : WF ctx { s1 with
              facts := (((reach s1.spec (s1.spec.length + 1) [c]).filterMap (knownValue s1.spec)).flatMap
                fun v0 => [Lin.sub v0 v, Lin.sub v v0]) ++ s1.facts,
              spec := .value c v :: s1.spec } :=
            { c1.wf with
              facts := fun f mf => (List.mem_append.mp mf).elim (fun m => (heq_ok f m).2) (c1.wf.facts f),
              spec := fun f mf => by
                rcases List.mem_cons.mp mf with rfl | mf
                · exact ⟨hc1, bd⟩
                · exact c1.wf.spec f mf,
              words := c1.wf.words.mono rfl rfl (Nat.le_refl _) }
          exact ⟨ρ1, ⟨c1.agree, c1.mono, hH, hW⟩, fun _ hf => by cases hf⟩
        | word v =>
          have := V.pure_ok h
          injection this with h1 _
          injection h1 with h1 h2
          subst h1 h2
          exact ⟨ρ1, ⟨c1.agree, c1.mono, c1.holds.withSpec (.word c v) ⟨hcv1, rv.1, rv.2, by simp only [CallValue, hd]; exact sem⟩,
            c1.wf.withSpec (.word c v) ⟨hc1, bd⟩⟩, fun _ hf => by cases hf⟩
        | _ => exact (refuse_ok h).elim

/-- Opening a use of a definition, to any depth: what the verifier holds after it is so. -/
theorem opener_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) : ∀ n, DeeperSound ctx s0 (opener ctx n)
  | 0 => ⟨fun h => by simp only [opener] at h; exact (refuse_ok h).elim, fun h => by simp only [opener] at h; exact (refuse_ok h).elim⟩
  | n + 1 => ⟨fun h H wf hc hcv => by simp only [opener] at h; exact openCallWith_sound E (opener_sound E n) h H wf hc hcv,
      fun h H wf hb hv => by simp only [opener] at h; exact sevalWith_sound E (opener_sound E n) _ _ h H wf hb hv (fun hf => by cases hf)⟩

/-- An expression of the specification worked out on symbols: what comes out is what the expression means. -/
theorem seval_sound_v {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (e : SExpr) {s s' : Sym} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State},
    seval ctx env s e items = .ok ((res, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e ∧
      res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
  intro e s s' res items rest ρ st h H wf hb hv
  exact sevalWith_sound E (opener_sound E DEEP) env e (holdOk := false) h H wf hb hv (fun hf => by cases hf)

/-- An expression of a verified callee's `returns` postcondition worked out on symbols with lazy `t hold`. -/
theorem sevalAssume_sound_v {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (e : SExpr) {s s' : Sym} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State},
    sevalAssume ctx env s e items = .ok ((res, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    EnvNonneg (semEnv ctx s0 ρ env) → (∃ v, Value ctx.defs (semEnv ctx s0 ρ env) e v ∧ v.isScalar) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e ∧
      res.bounded s'.nvars ∧ res.valid ctx s0 ρ' := by
  intro e s s' res items rest ρ st h H wf hb hv hnn hval
  exact sevalWith_sound E (opener_sound E DEEP) env e (holdOk := true) h H wf hb hv (fun _ => ⟨hnn, hval⟩)

theorem seval_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (e : SExpr) {s s' : Sym} {res : SRes} {items rest : Items} {ρ : Nat → Int} {st : State},
    seval ctx env s e items = .ok ((res, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ res.sem ctx s0 ρ' (semEnv ctx s0 ρ' env) e ∧ res.bounded s'.nvars := by
  intro e s s' res items rest ρ st h H wf hb hv
  obtain ⟨ρ', c', sem, bd, _⟩ := seval_sound_v E env e h H wf hb hv
  exact ⟨ρ', c', sem, bd⟩

theorem openCall_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : SCall}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : openCall ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hc : c.bounded s.nvars) (hcv : c.valid ctx s0 ρ) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st := by
  unfold openCall at h
  obtain ⟨⟨s1, ib⟩, r1, e1, h2⟩ := V.bind_ok h
  have := V.pure_ok h2
  injection this with hs _
  subst hs
  obtain ⟨ρ', c', _⟩ := openCallWith_sound E (opener_sound E DEEP) e1 H wf hc hcv
  exact ⟨ρ', c'⟩

theorem holdsSpec_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List SFact} {goal : SFact}
    (h : holdsSpec facts goal = true) (hf : ∀ f ∈ facts, f.holds ctx s0 ρ) (hgv : goal.valid ctx s0 ρ) :
    goal.holds ctx s0 ρ := by
  cases goal with
  | same a b =>
    simp only [holdsSpec] at h
    have m : b ∈ reach facts (facts.length + 1) [a] := by simpa using h
    exact ⟨hgv.1, hgv.2, reach_sound a facts hf _ [a] (fun c mc => by simp only [List.mem_singleton] at mc; subst mc; exact fun _ => Iff.rfl) b m⟩
  | value c v =>
    simp only [holdsSpec] at h
    obtain ⟨c', m, hv⟩ := List.any_eq_true.mp h
    have hv' : SFact.value c' v ∈ facts := by simpa using hv
    have e := reach_sound c facts hf _ [c] (fun x mx => by simp only [List.mem_singleton] at mx; subst mx; exact fun _ => Iff.rfl) c' m
    exact ⟨hgv, (e _).mpr (hf _ hv').2⟩
  | neq _ | definedNat _ _ | word _ _ => simp [holdsSpec] at h

theorem mem_foldl_insert {c : SCall} : ∀ (xs acc : List SCall), c ∈ xs.foldl (fun l c => insert c l) acc → c ∈ acc ∨ c ∈ xs
  | [], _, h => Or.inl h
  | x :: xs, acc, h => by
    simp only [List.foldl] at h
    rcases mem_foldl_insert xs _ h with h | h
    · rcases mem_insert h with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem callsIn_bounded {n : Nat} {f : SFact} (hb : f.bounded n) : ∀ c ∈ callsIn f, c.bounded n := by
  cases f with
  | same a b =>
    intro c m
    simp only [callsIn, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with rfl | rfl
    · exact hb.1
    · exact hb.2
  | value a v =>
    intro c m
    simp only [callsIn, List.mem_cons, List.mem_nil_iff, or_false] at m
    subst m
    exact hb.1
  | neq _ | definedNat _ _ | word _ _ => intro c m; cases m

theorem callsOf_bounded {n : Nat} {facts : List SFact} {goal : SFact} (hf : ∀ f ∈ facts, f.bounded n) (hg : goal.bounded n) :
    ∀ c ∈ callsOf facts goal, c.bounded n := by
  intro c m
  unfold callsOf at m
  rcases mem_foldl_insert _ _ m with m | m
  · cases m
  · obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp m
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp hfm with hfm | hfm
    · exact callsIn_bounded (hf f (List.mem_reverse.mp hfm)) c hc
    · simp only [List.mem_singleton] at hfm
      subst hfm
      exact callsIn_bounded hg c hc

theorem callsIn_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {f : SFact} (hv : f.valid ctx s0 ρ) :
    ∀ c ∈ callsIn f, c.valid ctx s0 ρ := by
  cases f with
  | same a b =>
    intro c m
    simp only [callsIn, List.mem_cons, List.mem_nil_iff, or_false] at m
    rcases m with rfl | rfl
    · exact hv.1
    · exact hv.2
  | value a _ =>
    intro c m
    simp only [callsIn, List.mem_cons, List.mem_nil_iff, or_false] at m
    subst m
    exact hv
  | neq _ | definedNat _ _ | word _ _ => intro c m; cases m

theorem SFact.holds_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {f : SFact} (h : f.holds ctx s0 ρ) :
    f.valid ctx s0 ρ := by
  cases f with
  | same _ _ => exact ⟨h.1, h.2.1⟩
  | neq _ => trivial
  | value _ _ | definedNat _ _ | word _ _ => exact h.1

theorem callsOf_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List SFact} {goal : SFact}
    (hf : ∀ f ∈ facts, f.holds ctx s0 ρ) (hgv : goal.valid ctx s0 ρ) :
    ∀ c ∈ callsOf facts goal, c.valid ctx s0 ρ := by
  intro c m
  unfold callsOf at m
  rcases mem_foldl_insert _ _ m with m | m
  · cases m
  · obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp m
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp hfm with hfm | hfm
    · exact callsIn_valid (SFact.holds_valid (hf f (List.mem_reverse.mp hfm))) c hc
    · simp only [List.mem_singleton] at hfm
      subst hfm
      exact callsIn_valid hgv c hc

/-- A fact of a value carried over from a value held: it is so. -/
theorem carry_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    {goal : SFact} (hgv : goal.valid ctx s0 ρ) {k : Nat} {items rest : Items} (h : carry ctx s goal k items = .ok ((), rest)) :
    goal.holds ctx s0 ρ := by
  unfold carry at h
  cases goal with
  | same _ _ | neq _ | definedNat _ _ | word _ _ => simp only at h; exact (refuse_ok h).elim
  | value c v =>
    cases hv : (heldValues s.spec)[k]? with
    | none => simp only [hv] at h; exact (refuse_ok h).elim
    | some cv =>
      obtain ⟨c', v'⟩ := cv
      simp only [hv] at h
      obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨_, r2, e2, e3⟩ := V.bind_ok h
      have g1 := entail_sound (withMeta_ok e2) ρ H.facts
      have g2 := entail_sound (withMeta_ok e3) ρ H.facts
      rw [ev_sub] at g1 g2
      have e : ev ρ v = ev ρ v' := by omega
      have m := heldValues_mem (List.mem_of_getElem? hv)
      have same := sameUse_sound H e1
      refine ⟨hgv, ?_⟩
      show CallValue ctx s0 ρ c (.int (ev ρ v))
      rw [e]
      exact (same _).mpr (H.spec _ m).2

/-- A fact of the specification the verifier has come to: it is so. -/
theorem specGoal_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) :
    ∀ (fuel : Nat) {s s' : Sym} {goal : SFact} {items rest : Items} {ρ : Nat → Int} {st : State},
    specGoal ctx fuel s goal items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    goal.bounded s.nvars → goal.valid ctx s0 ρ →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ goal.holds ctx s0 ρ'
  | 0, s, s', goal, items, rest, ρ, st, h, H, wf, hg, hgv => by
    simp only [specGoal] at h
    exact (refuse_ok h).elim
  | fuel + 1, s, s', goal, items, rest, ρ, st, h, H, wf, hg, hgv => by
    simp only [specGoal] at h
    split at h
    next hh =>
      have := V.pure_ok h
      injection this with h1 _
      subst h1
      exact ⟨ρ, Carried.here H wf, holdsSpec_sound hh H.spec hgv⟩
    next =>
      obtain ⟨item, r1, _, h⟩ := V.bind_ok h
      cases item with
      | none => cases h
      | some it =>
        cases it with
        | proof _ _ => exact (refuse_ok h).elim
        | know _ => exact (refuse_ok h).elim
        | clear _ _ _ => exact (refuse_ok h).elim
        | tag name n =>
          simp only at h
          split at h
          next =>
            cases hc : (callsOf s.spec goal)[n]? with
            | none => simp only [hc] at h; exact (refuse_ok h).elim
            | some c =>
              simp only [hc] at h
              obtain ⟨s1, r2, e1, h⟩ := V.bind_ok h
              have hcb := callsOf_bounded wf.spec hg c (List.mem_of_getElem? hc)
              have hcv := callsOf_valid H.spec hgv c (List.mem_of_getElem? hc)
              obtain ⟨ρ1, c1⟩ := openCall_sound E e1 H wf hcb hcv
              obtain ⟨ρ2, c2, gh⟩ := specGoal_sound E fuel h c1.holds c1.wf (SFact.bounded_mono c1.mono hg) (SFact.valid_agree hg c1.agree hgv)
              exact ⟨ρ2, c1.then c2, gh⟩
          next =>
            split at h
            next =>
              obtain ⟨_, r2, e1, h⟩ := V.bind_ok h
              have := V.pure_ok h
              injection this with h1 _
              subst h1
              exact ⟨ρ, Carried.here H wf, carry_sound H hgv e1⟩
            next =>
              split at h
              next =>
                cases hci : (callsOf s.spec goal)[n / 256]? with
                | none => simp only [hci] at h; exact (refuse_ok h).elim
                | some ci =>
                  simp only [hci] at h
                  cases hcj : (callsOf s.spec goal)[n % 256]? with
                  | none => simp only [hcj] at h; exact (refuse_ok h).elim
                  | some cj =>
                    simp only [hcj] at h
                    obtain ⟨_, r2, e1, h⟩ := V.bind_ok h
                    have hciv := callsOf_valid H.spec hgv ci (List.mem_of_getElem? hci)
                    have hcjv := callsOf_valid H.spec hgv cj (List.mem_of_getElem? hcj)
                    have H1 := H.withSpec (.same ci cj) ⟨hciv, hcjv, sameUse_sound H e1⟩
                    have wf1 := wf.withSpec (.same ci cj)
                      ⟨callsOf_bounded wf.spec hg ci (List.mem_of_getElem? hci),
                       callsOf_bounded wf.spec hg cj (List.mem_of_getElem? hcj)⟩
                    obtain ⟨ρ2, c2, gh⟩ := specGoal_sound E fuel h H1 wf1 hg hgv
                    have c1 : Carried ctx s0 ρ s ρ { s with spec := .same ci cj :: s.spec } st :=
                      { mono := Nat.le_refl _, agree := fun _ _ => rfl, holds := H1, wf := wf1 }
                    exact ⟨ρ2, c1.then c2, gh⟩
              next => exact (refuse_ok h).elim

/-! ## The contract's names -/

theorem symEnvIn_bounded (c : Contract) {N : Nat} : ∀ (args : List (String × Kind)) (regs : List Nat) (k w : Nat),
    (∀ r ∈ regs, r < N) → EnvB N (symEnvIn c args regs k w)
  | [], _, _, _, _ => by intro nv m; simp [symEnvIn] at m
  | _ :: _, [], _, _, _ => by intro nv m; simp [symEnvIn] at m
  | (n, .number) :: args, r :: regs, k, w, hr => by
    intro nv m
    simp only [symEnvIn, List.mem_cons] at m
    rcases m with rfl | m
    · exact bounded_var (hr r (List.mem_cons_self ..))
    · exact symEnvIn_bounded c args regs k w (fun r' m' => hr r' (List.mem_cons_of_mem _ m')) nv m
  | (n, .out _) :: args, r :: regs, k, w, hr => by
    intro nv m
    simp only [symEnvIn] at m
    exact symEnvIn_bounded c args regs k (w + 1) (fun r' m' => hr r' (List.mem_cons_of_mem _ m')) nv m
  | (n, .inout _) :: args, r :: regs, k, w, hr => by
    intro nv m
    simp only [symEnvIn, List.mem_cons] at m
    rcases m with rfl | m
    · trivial
    · exact symEnvIn_bounded c args regs k (w + 1) (fun r' m' => hr r' (List.mem_cons_of_mem _ m')) nv m
  | (n, .bytesConst _) :: args, r :: regs, k, w, hr | (n, .fixed _) :: args, r :: regs, k, w, hr => by
    intro nv m
    simp only [symEnvIn, List.mem_cons] at m
    rcases m with rfl | m
    · trivial
    · exact symEnvIn_bounded c args regs (k + 1) w (fun r' m' => hr r' (List.mem_cons_of_mem _ m')) nv m
  | (n, .bytes len) :: args, r :: regs, k, w, hr => by
    intro nv m
    simp only [symEnvIn] at m
    split at m
    · simp only [List.mem_cons] at m
      rcases m with rfl | m
      · trivial
      · exact symEnvIn_bounded c args regs (k + 1) w (fun r' m' => hr r' (List.mem_cons_of_mem _ m')) nv m
    · exact symEnvIn_bounded c args regs k w (fun r' m' => hr r' (List.mem_cons_of_mem _ m')) nv m

theorem symEnv_bounded (c : Contract) : EnvB c.regs (symEnv c) :=
  symEnvIn_bounded c c.args c.argRegs 0 0 (fun _ m => argRegs_lt m)

theorem symEnvIn_valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) :
    ∀ (args : List (String × Kind)) (regs : List Nat) (k w : Nat),
    (∀ j, (outsIn args regs)[j]? = ctx.contract.outs[w + j]?) →
    EnvV ctx s0 ρ (symEnvIn ctx.contract args regs k w)
  | [], _, _, _, _ => fun _ m => by simp [symEnvIn] at m
  | _ :: _, [], _, _, _ => fun _ m => by simp [symEnvIn] at m
  | (_, .number) :: args, _ :: regs, k, w, hw => fun nv m => by
    rcases List.mem_cons.mp m with rfl | m
    · trivial
    · exact symEnvIn_valid ctx s0 ρ args regs k w (fun j => by simpa [outsIn] using hw j) nv m
  | (_, .out _) :: args, _ :: regs, k, w, hw =>
    symEnvIn_valid ctx s0 ρ args regs k (w + 1) (fun j => by
      have h := hw (j + 1); simp only [outsIn, List.getElem?_cons_succ] at h; rw [h]; congr 1; omega)
  | (_, .inout _) :: args, _ :: regs, k, w, hw => fun nv m => by
    rcases List.mem_cons.mp m with rfl | m
    · have h0 := hw 0; simp only [outsIn, List.getElem?_cons_zero, Nat.add_zero] at h0
      simp [SVal.valid, ← h0]
    · exact symEnvIn_valid ctx s0 ρ args regs k (w + 1) (fun j => by
        have h := hw (j + 1); simp only [outsIn, List.getElem?_cons_succ] at h; rw [h]; congr 1; omega) nv m
  | (_, .bytesConst _) :: args, _ :: regs, k, w, hw | (_, .fixed _) :: args, _ :: regs, k, w, hw => fun nv m => by
    rcases List.mem_cons.mp m with rfl | m
    · trivial
    · exact symEnvIn_valid ctx s0 ρ args regs (k + 1) w (fun j => by simpa [outsIn] using hw j) nv m
  | (_, .bytes len) :: args, _ :: regs, k, w, hw => fun nv m => by
    simp only [symEnvIn] at m
    split at m
    · rcases List.mem_cons.mp m with rfl | m
      · trivial
      · exact symEnvIn_valid ctx s0 ρ args regs (k + 1) w (fun j => by simpa [outsIn] using hw j) nv m
    · exact symEnvIn_valid ctx s0 ρ args regs k w (fun j => by simpa [outsIn] using hw j) nv m

theorem symEnv_valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : EnvV ctx s0 ρ (symEnv ctx.contract) :=
  symEnvIn_valid ctx s0 ρ ctx.contract.args ctx.contract.argRegs 0 0 (fun j => by simp [Contract.outs])

theorem semEnv_symEnvIn (ctx : Ctx) (s0 : State) (ρ : Nat → Int) {N : Nat} (hρ : ∀ r, r < N → ρ r = s0.reg r) :
    ∀ (args : List (String × Kind)) (regs : List Nat) (k w : Nat), (∀ r ∈ regs, r < N) →
    (∀ j, (regionsIn ctx.contract args regs)[j]? = ctx.contract.regions[k + j]?) →
    (∀ j, (outsIn args regs)[j]? = ctx.contract.outs[w + j]?) →
    semEnv ctx s0 ρ (symEnvIn ctx.contract args regs k w) = envIn ctx.contract s0 args regs
  | [], _, _, _, _, _, _ => by simp [symEnvIn, envIn, semEnv]
  | _ :: _, [], _, _, _, _, _ => by simp [symEnvIn, envIn, semEnv]
  | (n, .number) :: args, r :: regs, k, w, hr, hj, hw => by
    have ih := semEnv_symEnvIn ctx s0 ρ hρ args regs k w (fun r' m' => hr r' (List.mem_cons_of_mem _ m'))
      (by intro j; have := hj j; simpa only [regionsIn] using this)
      (by intro j; have := hw j; simpa only [outsIn] using this)
    simp only [symEnvIn, envIn, semEnv, List.map_cons, semv, ev_var] at ih ⊢
    rw [hρ r (hr r (List.mem_cons_self ..)), ih]
  | (n, .out _) :: args, r :: regs, k, w, hr, hj, hw => by
    have ih := semEnv_symEnvIn ctx s0 ρ hρ args regs k (w + 1) (fun r' m' => hr r' (List.mem_cons_of_mem _ m'))
      (by intro j; have := hj j; simpa only [regionsIn] using this)
      (by intro j; have := hw (j + 1); simp only [outsIn, List.getElem?_cons_succ] at this; rw [this]; congr 1; omega)
    simp only [symEnvIn, envIn]
    exact ih
  | (n, .inout count) :: args, r :: regs, k, w, hr, hj, hw => by
    have ih := semEnv_symEnvIn ctx s0 ρ hρ args regs k (w + 1) (fun r' m' => hr r' (List.mem_cons_of_mem _ m'))
      (by intro j; have := hj j; simpa only [regionsIn] using this)
      (by intro j; have := hw (j + 1); simp only [outsIn, List.getElem?_cons_succ] at this; rw [this]; congr 1; omega)
    have h0 := hw 0
    simp only [outsIn, List.getElem?_cons_zero, Nat.add_zero] at h0
    simp only [symEnvIn, envIn, semEnv, List.map_cons, semv, ← h0] at ih ⊢
    rw [ih]
  | (n, .bytesConst cnt) :: args, r :: regs, k, w, hr, hj, hw | (n, .fixed cnt) :: args, r :: regs, k, w, hr, hj, hw => by
    have ih := semEnv_symEnvIn ctx s0 ρ hρ args regs (k + 1) w (fun r' m' => hr r' (List.mem_cons_of_mem _ m'))
      (by intro j
          have := hj (j + 1)
          simp only [regionsIn, List.getElem?_cons_succ] at this
          rw [this]; congr 1; omega)
      (by intro j; have := hw j; simpa only [outsIn] using this)
    have h0 := hj 0
    simp only [regionsIn, List.getElem?_cons_zero, Nat.add_zero] at h0
    simp only [symEnvIn, envIn, semEnv, List.map_cons, semv, ← h0, runBytes, RegionLen.val] at ih ⊢
    rw [ih]
  | (n, .bytes len) :: args, r :: regs, k, w, hr, hj, hw => by
    cases hl : ctx.contract.regOf len with
    | none =>
      have ih := semEnv_symEnvIn ctx s0 ρ hρ args regs k w (fun r' m' => hr r' (List.mem_cons_of_mem _ m'))
        (by intro j; have := hj j; simpa only [regionsIn, hl] using this)
        (by intro j; have := hw j; simpa only [outsIn] using this)
      simp only [symEnvIn, envIn, hl]
      exact ih
    | some l =>
      have ih := semEnv_symEnvIn ctx s0 ρ hρ args regs (k + 1) w (fun r' m' => hr r' (List.mem_cons_of_mem _ m'))
        (by intro j
            have := hj (j + 1)
            simp only [regionsIn, hl, List.getElem?_cons_succ] at this
            rw [this]; congr 1; omega)
        (by intro j; have := hw j; simpa only [outsIn] using this)
      have h0 := hj 0
      simp only [regionsIn, hl, List.getElem?_cons_zero, Nat.add_zero] at h0
      simp only [symEnvIn, envIn, hl, semEnv, List.map_cons, semv, ← h0, runBytes, RegionLen.val] at ih ⊢
      rw [ih]

/-- The contract's names on symbols mean the contract's names in the state at entry. -/
theorem semEnv_symEnv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (hρ : ∀ r, r < ctx.nreg → ρ r = s0.reg r) :
    semEnv ctx s0 ρ (symEnv ctx.contract) = ctx.contract.env s0 :=
  semEnv_symEnvIn ctx s0 ρ hρ ctx.contract.args ctx.contract.argRegs 0 0 (fun _ m => argRegs_lt m)
    (by intro j; simp [Contract.regions]) (by intro j; simp [Contract.outs])

private theorem sbin_shape {op : String} {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : sbin op s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold sbin at h
  by_cases h1 : (op == "+") = true
  · simp only [h1, ↓reduceIte] at h; cases V.pure_ok h; rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (op == "-") = true
  · simp only [h2, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (op == "*") = true
  · simp only [h3, ↓reduceIte] at h
    cases hx : Lin.isConst x <;> cases hy : Lin.isConst y <;> simp only [hx, hy] at h
    · exact (refuse_ok h).elim
    · cases V.pure_ok h; rfl
    · cases V.pure_ok h; rfl
    · cases V.pure_ok h; rfl
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (op == "==") = true
  · simp only [h4, ↓reduceIte] at h
    by_cases hn : hasNeq s.spec x y = true
    · simp only [hn, ↓reduceIte] at h; cases V.pure_ok h; rfl
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : bitCmp s.facts "==" x y <;> simp only [hb] at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
    · cases V.pure_ok h; rfl
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (op == "!=") = true
  · simp only [h5, ↓reduceIte] at h
    by_cases hn : hasNeq s.spec x y = true
    · simp only [hn, ↓reduceIte] at h; cases V.pure_ok h; rfl
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : bitCmp s.facts "!=" x y <;> simp only [hb] at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
    · cases V.pure_ok h; rfl
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (op == "<") = true
  · simp only [h6, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h7 : (op == "<=") = true
  · simp only [h7, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h8 : (op == ">") = true
  · simp only [h8, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h9 : (op == ">=") = true
  · simp only [h9, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
  exact (refuse_ok h).elim

private theorem quotRem_shape (s : Sym) (x : Row) (m : Int) : (s.quotRem x m).2.2.shape = s.shape := by
  unfold Sym.quotRem
  split
  · exact symDivide_shape s x m
  · split <;> rfl

private theorem sdivMod_shape {quot : Bool} {kind : String} {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : sdivMod quot kind s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold sdivMod at h
  cases hy : Lin.isConst y with
  | none => simp only [hy] at h; exact (refuse_ok h).elim
  | some m =>
    simp only [hy] at h
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceIte] at h
      cases hx : Lin.isConst x with
      | some k =>
        simp only [hx] at h
        by_cases hk : 0 ≤ k
        · simp only [hk, ↓reduceIte] at h; cases V.pure_ok h; rfl
        · simp only [hk, ↓reduceIte] at h; cases V.pure_ok h; exact quotRem_shape s x m
      | none =>
        simp only [hx] at h
        cases hs : symSplit s.facts s.known x m with
        | some qr => simp only [hs] at h; cases V.pure_ok h; rfl
        | none => simp only [hs] at h; cases V.pure_ok h; exact quotRem_shape s x m
    · simp only [hm, ↓reduceIte] at h; exact (refuse_ok h).elim

private theorem sxor_shape {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : sxor s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold sxor at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨⟨v, t⟩, _, hx, h⟩ := V.bind_ok h
  cases v <;> try exact (refuse_ok h).elim
  cases V.pure_ok h; exact symXor_shape hx

private theorem smul64_shape {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : smul64 s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold smul64 at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  have hp := V.pure_ok h
  injection hp with hp _
  have hs' : s' = (symMul64Known s x y).2 := congrArg Prod.snd hp
  rw [hs']; exact symMul64Known_shape s x y

private theorem sand_shape {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : sand s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold sand at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨⟨v, t⟩, _, ha, h⟩ := V.bind_ok h
  cases v <;> try exact (refuse_ok h).elim
  cases V.pure_ok h; exact symAnd_shape ha

private theorem sor_shape {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : sor s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold sor at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨⟨v, t⟩, _, ho, h⟩ := V.bind_ok h
  cases v <;> try exact (refuse_ok h).elim
  cases V.pure_ok h; exact symOr_shape ho

private theorem sror64_shape {s s' : Sym} {x y : Row} {r : SRes} {items rest : Items}
    (h : sror64 s x y items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold sror64 at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨⟨_, _⟩, _, hr, h⟩ := V.bind_ok h
  cases V.pure_ok h; exact symRor64By_shape hr

theorem symByteLane_shape (s : Sym) (v : Row) : ∀ lane, (symByteLane s v lane).2.shape = s.shape
  | 0 => by simp only [symByteLane]; exact symDivide_shape s v 256
  | lane + 1 => by
    simp only [symByteLane]
    exact (symByteLane_shape _ _ lane).trans (symDivide_shape s v 256)

/-- Going one level down leaves the arrays as they are. -/
structure DeeperShape (deeper : Deeper) : Prop where
  use : ∀ {s s' : Sym} {c : SCall} {o : Option Nat} {it r : Items}, deeper.use s c it = .ok ((s', o), r) → s'.shape = s.shape
  text : ∀ {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {res : SRes} {it r : Items}, deeper.text env s e it = .ok ((res, s'), r) → s'.shape = s.shape

private theorem heldForWith_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {holdOk : Bool} :
    ∀ (fuel : Nat) {hi : Option Nat} {seenF : List String} {autoKnown : Bool} {heldAs : Option Row} {s s' : Sym} {c : SCall} {v : Row} {items rest : Items},
      heldForWith ctx deeper holdOk hi fuel seenF s c autoKnown heldAs items = .ok ((v, s'), rest) → s'.shape = s.shape
  | 0, _, _, autoKnown, _, s, s', c, _, _, _, h => by
    unfold heldForWith at h
    cases hk : (if autoKnown then knownValue s.spec c else none) with
    | some _ => simp only [hk] at h; cases V.pure_ok h; rfl
    | none => simp only [hk] at h; exact (refuse_ok h).elim
  | fuel + 1, hi, seenF, autoKnown, heldAs, s, s', c, v, items, rest, h => by
    unfold heldForWith at h
    cases hk : (if autoKnown then knownValue s.spec c else none) with
    | some _ => simp only [hk] at h; cases V.pure_ok h; rfl
    | none =>
      simp only [hk] at h
      obtain ⟨o, _, _, h⟩ := V.bind_ok h
      cases o with
      | none => cases h
      | some tk =>
        cases tk with
        | tag name k =>
          dsimp only at h
          by_cases h1 : (name == "held") = true
          · simp only [h1, ↓reduceIte] at h
            cases hg : (heldValues s.spec)[k]? with
            | some p => simp only [hg] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
            | none => simp only [hg] at h; exact (refuse_ok h).elim
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (name == "hold") = true
          · simp only [h2, ↓reduceIte] at h
            by_cases hc : (holdOk || hi.isSome || (knownDefinedNat s.spec c).isSome) = true
            · simp only [hc, ↓reduceIte] at h
              have hp := V.pure_ok h; injection hp with hp _
              cases heldAs with
              | some r => injection hp with _ hs'; rw [hs']
              | none =>
              have hs' : s' = (holdCallRow s c _).2 := congrArg Prod.snd hp
              rw [hs']; exact holdCallRow_shape s c _
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h3 : ((name == "open") || (name == "open_eq")) = true
          · simp only [h3, ↓reduceIte] at h
            cases ht : (if name == "open" then some c else (reach s.spec (s.spec.length + 1) [c])[k]?) with
            | none => simp only [ht] at h; exact (refuse_ok h).elim
            | some c' =>
              simp only [ht] at h
              obtain ⟨⟨s1, hi2⟩, _, hd, h⟩ := V.bind_ok h
              have hm1 := hdeep.use hd
              cases hkv : knownValue s1.spec c' with
              | some _ => simp only [hkv] at h; cases V.pure_ok h; exact hm1
              | none =>
                simp only [hkv] at h
                cases hsp : s1.spec with
                | nil => simp only [hsp] at h; exact (refuse_ok h).elim
                | cons sf sr =>
                  simp only [hsp] at h
                  cases sf with
                  | same c1 c2 =>
                    dsimp only at h
                    by_cases heq : (c1 == c') = true
                    · simp only [heq, ↓reduceIte] at h; exact (heldForWith_shape hdeep fuel h).trans hm1
                    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
                  | _ => exact (refuse_ok h).elim
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h4 : (name == "open_held") = true
          · simp only [h4, ↓reduceIte] at h
            cases hget : (heldValues s.spec)[k]? with
            | none => simp only [hget] at h; exact (refuse_ok h).elim
            | some cv =>
              simp only [hget] at h
              obtain ⟨⟨s1, _⟩, _, hd, h⟩ := V.bind_ok h
              exact (heldForWith_shape hdeep fuel h).trans (hdeep.use hd)
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          exact (refuse_ok h).elim
        | _ => exact (refuse_ok h).elim

theorem heldFor_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {holdOk : Bool} {hi : Option Nat} {s s' : Sym} {c : SCall} {v : Row} {items rest : Items}
    (h : heldFor ctx deeper holdOk hi s c items = .ok ((v, s'), rest)) : s'.shape = s.shape :=
  heldForWith_shape hdeep HELD_FUEL h

theorem numberVWith_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {holdOk : Bool} {s s' : Sym} {res : SRes} {v : Row} {items rest : Items}
    (h : numberVWith ctx deeper holdOk s res items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold numberVWith at h
  cases res with
  | val val => cases val <;> (try exact (refuse_ok h).elim); cases V.pure_ok h; rfl
  | tail c hi => exact heldFor_shape hdeep h
  | list _ => exact (refuse_ok h).elim
  | bit _ => exact (refuse_ok h).elim

private theorem wordV_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {s : Sym} {res : SRes} {x : Row × Sym} {items rest : Items} (h : wordV ctx deeper s res items = .ok (x, rest)) : x.2.shape = s.shape := by
  have number : (do
        let (n, s) ← numberV ctx deeper s res
        nonneg s n
        pure (symLow s n W32i) : V (Row × Sym)) items = .ok (x, rest) → x.2.shape = s.shape := fun h => by
    obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    cases V.pure_ok h; exact (symLow_shape _ _ _).trans (numberVWith_shape hdeep h1)
  cases res with
  | val v =>
    cases v with
    | word _ => cases V.pure_ok h; rfl
    | _ => exact number h
  | _ => exact number h

private theorem wordBin_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {s s' : Sym} {op : String} {x y res : SRes} {items rest : Items} (h : wordBin ctx deeper s op x y items = .ok ((res, s'), rest)) : s'.shape = s.shape := by
  unfold wordBin at h
  obtain ⟨⟨_, s1⟩, _, h1, h⟩ := V.bind_ok h
  dsimp only at h
  split at h <;> (
    obtain ⟨⟨_, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s3⟩, _, h3, h⟩ := V.bind_ok h
    cases V.pure_ok h)
  · exact (wordTurn_shape h3).trans ((numberVWith_shape hdeep h2).trans (wordV_shape hdeep h1))
  · exact (wordOp_shape h3).trans ((wordV_shape hdeep h2).trans (wordV_shape hdeep h1))

private theorem ownCall_shape {ctx : Ctx} {f : String} {vs : List SVal} {s s' : Sym} {res : SRes} {items rest : Items}
    (h : ownCall ctx f vs s items = .ok ((res, s'), rest)) : s'.shape = s.shape := by
  have words : ∀ {v : SVal} {len : Row} {it : Items}, wordsOf v len s it = .ok ((res, s'), rest) → s'.shape = s.shape := fun h => by
    unfold wordsOf at h
    split at h
    · cases V.pure_ok h; rfl
    · exact (refuse_ok h).elim
  unfold ownCall at h
  split at h
  · cases V.pure_ok h; rfl
  · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; exact symLow_shape _ _ _
  · cases V.pure_ok h; rfl
  · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; exact symLow_shape _ _ _
  · cases V.pure_ok h; exact symLow_shape _ _ _
  · cases V.pure_ok h; exact symQuot_shape _ _ _
  · cases V.pure_ok h; rfl
  · cases V.pure_ok h; rfl
  · next v =>
    cases hl : arrayLen ctx v <;> simp only [hl] at h
    · exact (refuse_ok h).elim
    · exact words h
  · cases V.pure_ok h; rfl
  · next sz xs =>
    cases hsz : Lin.isConst sz with
    | none => simp only [hsz] at h; exact (refuse_ok h).elim
    | some _ =>
      simp only [hsz] at h; split at h
      · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
      · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

theorem thing_shape {deeper : Deeper} (hdeep : DeeperShape deeper) {s : Sym} {l : Each} {q : Row} {r : SRes × Sym} {items rest : Items}
    (h : thing deeper s l q items = .ok (r, rest)) : r.2.shape = s.shape := by
  unfold thing at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
  cases v with
  | val _ | tail _ _ =>
    cases V.pure_ok h
    have e := hdeep.text h1
    have hsh : (if (Lin.isConst q).isSome then s else { s with facts := q :: Lin.sub (Lin.const ((l.n : Int) - 1)) q :: s.facts }).shape = s.shape := by split <;> rfl
    exact e.trans hsh
  | _ => exact (refuse_ok h).elim

theorem readThing_shape {ctx : Ctx} {deeper : Deeper} (hdeep : DeeperShape deeper) {s s' : Sym} {l : Each} {q r : Row} {i size : Nat} {items rest : Items}
    (h : readThing ctx deeper s l q i size items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold readThing at h
  obtain ⟨⟨v, s1⟩, _, h1, h⟩ := V.bind_ok h
  obtain ⟨⟨w, s2⟩, _, h2, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with hp _
  rw [show s' = _ from congrArg Prod.snd hp]
  have hsh : ∀ {t : Sym} {fs : List Row}, (if fs.isEmpty then t else { t with facts := fs ++ t.facts }).shape = t.shape := by intros; split <;> rfl
  exact ((partOf_shape ..).trans hsh).trans ((numberVWith_shape hdeep (asFresh_ok h2)).trans (thing_shape hdeep h1))

theorem readMade_shape {ctx : Ctx} {deeper : Deeper} (hdeep : DeeperShape deeper) {l : Each} :
    ∀ (fuel : Nat) {s s' : Sym} {k r : Row} {size : Nat} {items rest : Items},
      readMade ctx deeper l fuel s k size items = .ok ((r, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, _, h => (refuse_ok h).elim
  | fuel + 1, _, _, _, _, _, _, _, h => by
    unfold readMade at h
    dsimp only at h
    vsplit at h
    · exact (refuse_ok h).elim
    vsplit at h
    · exact readThing_shape hdeep h
    · obtain ⟨⟨_, _⟩, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, _⟩, _, h2, h⟩ := V.bind_ok h
      cases V.pure_ok h
      exact (readMade_shape hdeep fuel h2).trans (readThing_shape hdeep h1)

theorem readArray_shape {ctx : Ctx} {deeper : Deeper} (hdeep : DeeperShape deeper) {s : Sym} {v : SVal} {o : Row} {size : Nat} {x : Row × Sym} {items rest : Items}
    (h : readArray ctx deeper s v o size items = .ok (x, rest)) : x.2.shape = s.shape := by
  unfold readArray at h
  cases hl : v.list? ctx with
  | some l => simp only [hl] at h; exact readMade_shape hdeep size h
  | none =>
    cases hg : givenWord ctx v o size <;> simp only [hl, hg] at h
    · exact readMutBytes_shape size h
    · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      cases V.pure_ok h1; cases V.pure_ok h; exact (partOf_shape ..).trans (valOfTerm_shape _ _)

theorem readWord_shape {ctx : Ctx} {deeper : Deeper} (hdeep : DeeperShape deeper) {s : Sym} {v : SVal} {i : Row} {x : Row × Sym} {items rest : Items}
    (h : readWord ctx deeper s v i items = .ok (x, rest)) : x.2.shape = s.shape := by
  unfold readWord at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
  exact readArray_shape hdeep h

theorem listV_shape {ctx : Ctx} {deeper : Deeper} (hdeep : DeeperShape deeper) {s : Sym} {c : SCall} {r : Option SVal × Sym} {items rest : Items}
    (h : listV ctx deeper s c items = .ok (r, rest)) : r.2.shape = s.shape := by
  unfold listV at h
  cases hfw : findWitnessedMutCall s c.f c.args with
  | some _ => simp only [hfw] at h; cases V.pure_ok h; rfl
  | none =>
    simp only [hfw] at h
    split at h
    · cases V.pure_ok h; rfl
    · cases hd : findDef ctx.defs c.f with
      | none => simp only [hd] at h; cases V.pure_ok h; rfl
      | some d =>
        simp only [hd] at h
        split at h
        · cases V.pure_ok h; rfl
        · cases ht : thingByThing d.body with
          | some _ => simp only [ht] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
          | none =>
            simp only [ht] at h
            split at h
            · obtain ⟨⟨v, _⟩, _, h1, h⟩ := V.bind_ok h
              cases v with
              | val _ => cases V.pure_ok h; exact hdeep.text h1
              | _ => exact (refuse_ok h).elim
            · cases V.pure_ok h; rfl

theorem argumentV_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items}
    (h : argumentV ctx deeper s res items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold argumentV at h
  cases res with
  | val _ => cases V.pure_ok h; rfl
  | tail c hi =>
    obtain ⟨⟨r, s1⟩, _, h1, h⟩ := V.bind_ok h
    cases r with
    | some _ => cases V.pure_ok h; exact listV_shape hdeep h1
    | none =>
      obtain ⟨⟨_, _⟩, _, hh, h⟩ := V.bind_ok h
      cases V.pure_ok h; exact (heldFor_shape hdeep hh).trans (listV_shape hdeep h1)
  | list _ => exact (refuse_ok h).elim
  | bit _ => exact (refuse_ok h).elim

theorem indexV_shape {ctx : Ctx} {deeper : Deeper} (hdeep : DeeperShape deeper) {s : Sym} {v : SVal} {o : Row} {r : SRes × Sym} {items rest : Items}
    (h : indexV ctx deeper s v o items = .ok (r, rest)) : r.2.shape = s.shape := by
  have arr : (match (v.list? ctx).filter (·.eb == 1) with
      | some l => thing deeper s l o
      | none => do
        let (b, s) ← readArray ctx deeper s v o 1
        pure (.val (.lin b), s) : V (SRes × Sym)) items = .ok (r, rest) → r.2.shape = s.shape := fun h => by
    cases hl : (v.list? ctx).filter (·.eb == 1) with
    | some _ => simp only [hl] at h; exact thing_shape hdeep h
    | none =>
      simp only [hl] at h
      obtain ⟨⟨_, _⟩, _, hr, h⟩ := V.bind_ok h
      cases V.pure_ok h; exact readArray_shape hdeep hr
  unfold indexV at h
  cases v with
  | items l =>
    cases hk : (constOf s.facts o).bind fun k => if 0 ≤ k then l[k.toNat]? else none with
    | none => simp only [hk] at h; exact (refuse_ok h).elim
    | some _ => simp only [hk] at h; cases V.pure_ok h; rfl
  | words _ =>
    obtain ⟨⟨_, _⟩, _, hr, h⟩ := V.bind_ok h
    cases V.pure_ok h; exact readWord_shape hdeep hr
  | _ => exact arr h

private theorem scall_shape {ctx : Ctx} {f : String} {vs : List SVal} {s s' : Sym} {r : SRes} {items rest : Items}
    (h : scall ctx f vs s items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold scall at h
  by_cases hlen : (f == "len") = true
  · simp only [hlen, ↓reduceIte] at h
    cases vs with
    | cons v1 tl =>
      cases tl with
      | nil =>
        cases v1 with
        | region reg =>
          cases hr : ctx.contract.regions[reg]? <;> simp only [hr] at h
          · exact (refuse_ok h).elim
          · cases V.pure_ok h; rfl
        | slice reg off slen =>
          cases hr : ctx.contract.regions[reg]? <;> simp only [hr] at h
          · exact (refuse_ok h).elim
          · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
        | made _ _ _ _ _ _ => cases V.pure_ok h; rfl
        | inRun w =>
          cases ho : ctx.contract.outs[w]? <;> simp only [ho] at h
          · exact (refuse_ok h).elim
          · cases V.pure_ok h; rfl
        | mutCall _ _ _ | items _ => cases V.pure_ok h; rfl
        | put base _ _ =>
          cases hm : mutValLen ctx base <;> simp only [hm] at h
          · exact (refuse_ok h).elim
          · cases V.pure_ok h; rfl
        | lin _ | bool _ | word _ | counter _ | words _ => exact (refuse_ok h).elim
      | cons _ _ => simp only at h; exact (refuse_ok h).elim
    | nil => exact (refuse_ok h).elim
  simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
  cases hd : findDef ctx.defs f with
  | none => simp only [hd] at h; exact (refuse_ok h).elim
  | some d =>
    simp only [hd] at h
    cases hcn : constDefNum d vs with
    | some _ => simp only [hcn] at h; cases V.pure_ok h; rfl
    | none =>
      simp only [hcn] at h
      have hord : (if (d.params.length == vs.length) = true then pure (SRes.tail ⟨f, vs⟩ none, s)
          else refuse s!"{f} takes another number of things") items = .ok ((r, s'), rest) → s'.shape = s.shape := by
        intro ho
        by_cases he : (d.params.length == vs.length) = true
        · simp only [he, ↓reduceIte] at ho; cases V.pure_ok ho; rfl
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at ho; exact (refuse_ok ho).elim
      exact hord h

theorem sevalWith_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper) :
    ∀ {e : SExpr} {holdOk : Bool} {env : List (String × SVal)} {s s' : Sym} {r : SRes} {items rest : Items},
      sevalWith ctx deeper holdOk env s e items = .ok ((r, s'), rest) → s'.shape = s.shape := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  subst hn
  intro holdOk env s s' r items rest h
  match e, holdOk, env, s, s', r, items, rest, h with
  | .num n, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    by_cases hn : n < 0
    · simp only [hn, ↓reduceIte] at h; exact (refuse_ok h).elim
    · simp only [hn, ↓reduceIte] at h; cases V.pure_ok h; rfl
  | .name x, _, env, _, _, _, _, _, h =>
    rw [sevalWith] at h
    cases hl : env.lookup x <;> simp only [hl] at h
    · exact (refuse_ok h).elim
    · cases V.pure_ok h; rfl
  | .bin op a b, holdOk, env, s, s', r, items, rest, h =>
    rw [sevalWith] at h
    have hnorm : (do
        let (x, s) ← sevalWith ctx deeper holdOk env s a
        let (y, s) ← sevalWith ctx deeper holdOk env s b
        if x.isWord || y.isWord then wordBin ctx deeper s op x y
        else match x with
        | .val (.counter r) =>
          if op == "+" then do
            let (n, s) ← numberVWith ctx deeper holdOk s y
            nonneg s n
            let (r', s) := symLow s (Lin.add r n) M64
            pure (.val (.counter r'), s)
          else refuse s!"no operation of a counter: {op}"
        | _ => do
          let (x, s) ← numberVWith ctx deeper holdOk s x
          let (y, s) ← numberVWith ctx deeper holdOk s y
          if op == "%" then smod s x y
          else if op == "/" then sdiv s x y
          else if op == "^" then sxor s x y
          else if op == "*%" then smul64 s x y
          else if op == "&" then sand s x y
          else if op == "|" then sor s x y
          else if op == ">>>" then sror64 s x y
          else withMeta ctx s (sbin op s x y)) items = .ok ((r, s'), rest) → s'.shape = s.shape := by
      intro h
      obtain ⟨⟨vx, s1⟩, _, ha, h⟩ := V.bind_ok h
      obtain ⟨⟨vy, s2⟩, r2, hb, h⟩ := V.bind_ok h
      dsimp only at h
      have hm12 : s2.shape = s.shape :=
        (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hb).trans
        (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha)
      vsplit at h
      · exact (wordBin_shape hdeep h).trans hm12
      have hnum : (do
          let (x, s) ← numberVWith ctx deeper holdOk s2 vx
          let (y, s) ← numberVWith ctx deeper holdOk s vy
          if op == "%" then smod s x y
          else if op == "/" then sdiv s x y
          else if op == "^" then sxor s x y
          else if op == "*%" then smul64 s x y
          else if op == "&" then sand s x y
          else if op == "|" then sor s x y
          else if op == ">>>" then sror64 s x y
          else withMeta ctx s (sbin op s x y)) r2 = .ok ((r, s'), rest) → s'.shape = s.shape := fun h => by
        obtain ⟨⟨_, s3⟩, _, hx, h⟩ := V.bind_ok h
        obtain ⟨⟨_, s4⟩, _, hy, h⟩ := V.bind_ok h
        have hm1234 : s4.shape = s.shape := (numberVWith_shape hdeep hy).trans ((numberVWith_shape hdeep hx).trans hm12)
        have hfin : s'.shape = s4.shape := by
          by_cases h1 : (op == "%") = true; · simp only [h1, ↓reduceIte] at h; exact sdivMod_shape h
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (op == "/") = true; · simp only [h2, ↓reduceIte] at h; exact sdivMod_shape h
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h3 : (op == "^") = true; · simp only [h3, ↓reduceIte] at h; exact sxor_shape h
          simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h4 : (op == "*%") = true; · simp only [h4, ↓reduceIte] at h; exact smul64_shape h
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h5 : (op == "&") = true; · simp only [h5, ↓reduceIte] at h; exact sand_shape h
          simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h6 : (op == "|") = true; · simp only [h6, ↓reduceIte] at h; exact sor_shape h
          simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h7 : (op == ">>>") = true; · simp only [h7, ↓reduceIte] at h; exact sror64_shape h
          simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
          exact sbin_shape (withMeta_ok h)
        exact hfin.trans hm1234
      cases hvx : vx with
      | val v =>
        cases v with
        | counter r0 =>
          simp only [hvx] at h
          split at h
          · obtain ⟨⟨_, s3⟩, _, hy, h⟩ := V.bind_ok h
            obtain ⟨_, _, _, h⟩ := V.bind_ok h
            cases V.pure_ok h
            exact (symLow_shape _ _ _).trans ((numberVWith_shape hdeep hy).trans hm12)
          · exact (refuse_ok h).elim
        | _ => simp only [hvx] at h; rw [← hvx] at h; exact hnum h
      | _ => simp only [hvx] at h; rw [← hvx] at h; exact hnum h
    cases hle : leReadOf op a b with
    | none => simp only [hle, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte] at h; exact hnorm h
    | some triple =>
      obtain ⟨arr, off, k⟩ := triple
      simp only [hle, Option.isSome_some, ↓reduceDIte, Option.get_some] at h
      cases hlk : env.lookup arr with
      | none => simp only [hlk] at h; exact hnorm h
      | some v =>
        simp only [hlk] at h; split at h
        · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
          obtain ⟨⟨o, s2⟩, _, e2, h⟩ := V.bind_ok h
          have h12 : s2.shape = s.shape := (numberVWith_shape hdeep e2).trans (ih _ (leReadOf_lt hle) rfl e1)
          cases hq : ((v.list? ctx).bind fun l =>
              let (q, r) := Lin.splitMod o (l.eb : Int)
              if l.eb == k && Lin.isConst r == some 0 then some (l, q) else none) with
          | some lq => simp only [hq] at h; exact (thing_shape hdeep h).trans h12
          | none =>
            simp only [hq] at h
            obtain ⟨⟨_, s3⟩, _, e3, h⟩ := V.bind_ok h
            cases V.pure_ok h
            exact (readArray_shape hdeep e3).trans h12
        · exact hnorm h
  | .ifx c a b, _, _, _, s', r, _, rest, h =>
    rw [sevalWith] at h
    obtain ⟨⟨vc, s1⟩, _, hc, h⟩ := V.bind_ok h
    have hmc := ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hc
    cases vc with
    | val v =>
      cases v with
      | bool t =>
        cases t <;> (
          simp only [↓reduceIte, Bool.false_eq_true] at h
          obtain ⟨⟨vr, s2⟩, _, hbr, h⟩ := V.bind_ok h
          have hm2 := ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hbr
          cases vr <;> try exact (refuse_ok h).elim
          all_goals (cases V.pure_ok h; exact hm2.trans hmc))
      | _ => exact (refuse_ok h).elim
    | bit rb =>
      dsimp only at h
      obtain ⟨⟨ra, s2⟩, _, ha, h⟩ := V.bind_ok h
      obtain ⟨⟨rb', s3⟩, _, hb, h⟩ := V.bind_ok h
      simp only at h
      have hm3 : s3.shape = _ := (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hb).trans ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha).trans hmc)
      have hnum : ∀ {it} (ra0 rb0 : SRes),
          (do let __x ← numberV ctx deeper s3 ra0
              let __x_1 ← numberV ctx deeper __x.snd rb0
              match Lin.isConst __x.fst, Lin.isConst __x_1.fst with
              | some ka, some kb => pure (SRes.val (SVal.lin (Lin.add (Lin.const kb) (Lin.scale (ka - kb) rb))), __x_1.snd)
              | _, _ =>
                if (decide (Lin.isConst __x.fst = some 0) && isBit __x_1.snd.facts __x_1.fst) = true then
                  pure (SRes.val (SVal.lin (symAndBitKnown __x_1.snd (Lin.sub (Lin.const 1) rb) __x_1.fst).fst),
                    (symAndBitKnown __x_1.snd (Lin.sub (Lin.const 1) rb) __x_1.fst).snd)
                else if (decide (Lin.isConst __x_1.fst = some 0) && isBit __x_1.snd.facts __x.fst) = true then
                  pure (SRes.val (SVal.lin (symAndBitKnown __x_1.snd rb __x.fst).fst),
                    (symAndBitKnown __x_1.snd rb __x.fst).snd)
                else if (decide (Lin.isConst __x.fst = some 1) && isBit __x_1.snd.facts __x_1.fst) = true then
                  pure (SRes.val (SVal.lin (symOrBitKnown __x_1.snd rb __x_1.fst).fst),
                    (symOrBitKnown __x_1.snd rb __x_1.fst).snd)
                else if (decide (Lin.isConst __x_1.fst = some 1) && isBit __x_1.snd.facts __x.fst) = true then
                  pure (SRes.val (SVal.lin (symOrBitKnown __x_1.snd (Lin.sub (Lin.const 1) rb) __x.fst).fst),
                    (symOrBitKnown __x_1.snd (Lin.sub (Lin.const 1) rb) __x.fst).snd)
                else do
                  let lt ← isBelow __x_1.snd.facts rb (Lin.const 1)
                  pure (SRes.val (SVal.lin (if lt = true then __x_1.fst else __x.fst)), __x_1.snd)) it = .ok ((r, s'), rest) →
          s'.shape = s3.shape := by
        intro it ra0 rb0 hn
        obtain ⟨⟨xa, s4⟩, _, hxa, hn⟩ := V.bind_ok hn
        obtain ⟨⟨xb, s5⟩, _, hxb, hn⟩ := V.bind_ok hn
        simp only at hn
        have hm5 : s5.shape = s3.shape := (numberVWith_shape hdeep hxb).trans (numberVWith_shape hdeep hxa)
        have htail : ∀ {it'} (b1 b2 b3 b4 : Bool),
            (if b1 = true then
               pure (SRes.val (SVal.lin (symAndBitKnown s5 (Lin.sub (Lin.const 1) rb) xb).fst),
                 (symAndBitKnown s5 (Lin.sub (Lin.const 1) rb) xb).snd)
             else if b2 = true then
               pure (SRes.val (SVal.lin (symAndBitKnown s5 rb xa).fst),
                 (symAndBitKnown s5 rb xa).snd)
             else if b3 = true then
               pure (SRes.val (SVal.lin (symOrBitKnown s5 rb xb).fst),
                 (symOrBitKnown s5 rb xb).snd)
             else if b4 = true then
               pure (SRes.val (SVal.lin (symOrBitKnown s5 (Lin.sub (Lin.const 1) rb) xa).fst),
                 (symOrBitKnown s5 (Lin.sub (Lin.const 1) rb) xa).snd)
             else do
               let lt ← isBelow s5.facts rb (Lin.const 1)
               pure (SRes.val (SVal.lin (if lt = true then xb else xa)), s5)) it' = .ok ((r, s'), rest) →
            s'.shape = s5.shape := by
          intro it' b1 b2 b3 b4 ht
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at ht
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte] at ht
              cases b3
              · simp only [Bool.false_eq_true, ↓reduceIte] at ht
                cases b4
                · simp only [Bool.false_eq_true, ↓reduceIte] at ht
                  obtain ⟨_, _, _, ht⟩ := V.bind_ok ht; cases V.pure_ok ht; rfl
                · simp only [↓reduceIte] at ht
                  have hp := V.pure_ok ht; injection hp with hp _
                  have hs' : s' = (symOrBitKnown s5 (Lin.sub (Lin.const 1) rb) xa).2 := congrArg Prod.snd hp
                  rw [hs']; exact symOrBitKnown_shape _ _ _
              · simp only [↓reduceIte] at ht
                have hp := V.pure_ok ht; injection hp with hp _
                have hs' : s' = (symOrBitKnown s5 rb xb).2 := congrArg Prod.snd hp
                rw [hs']; exact symOrBitKnown_shape _ _ _
            · simp only [↓reduceIte] at ht
              have hp := V.pure_ok ht; injection hp with hp _
              have hs' : s' = (symAndBitKnown s5 rb xa).2 := congrArg Prod.snd hp
              rw [hs']; exact symAndBitKnown_shape _ _ _
          · simp only [↓reduceIte] at ht
            have hp := V.pure_ok ht; injection hp with hp _
            have hs' : s' = (symAndBitKnown s5 (Lin.sub (Lin.const 1) rb) xb).2 := congrArg Prod.snd hp
            rw [hs']; exact symAndBitKnown_shape _ _ _
        have hfin : s'.shape = s5.shape := by
          cases hka : Lin.isConst xa <;> cases hkb : Lin.isConst xb <;> simp only [hka, hkb] at hn
          · exact htail _ _ _ _ hn
          · exact htail _ _ _ _ hn
          · exact htail _ _ _ _ hn
          · cases V.pure_ok hn; rfl
        exact hfin.trans hm5
      have hfin : s'.shape = s3.shape := by
        cases ra with
        | bit xa =>
          cases rb' with
          | bit xb =>
            obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
          | val vb =>
            cases vb with
            | bool tb =>
              cases tb
              · have hp := V.pure_ok h; injection hp with hp _
                have hs' : s' = (symAndBitKnown s3 rb xa).2 := congrArg Prod.snd hp
                rw [hs']; exact symAndBitKnown_shape _ _ _
              · have hp := V.pure_ok h; injection hp with hp _
                have hs' : s' = (symOrBitKnown s3 (Lin.sub (Lin.const 1) rb) xa).2 := congrArg Prod.snd hp
                rw [hs']; exact symOrBitKnown_shape _ _ _
            | _ => simp only at h; exact hnum _ _ h
          | _ => simp only at h; exact hnum _ _ h
        | val va =>
          cases va with
          | bool ta =>
            cases rb' with
            | bit xb =>
              cases ta
              · have hp := V.pure_ok h; injection hp with hp _
                have hs' : s' = (symAndBitKnown s3 (Lin.sub (Lin.const 1) rb) xb).2 := congrArg Prod.snd hp
                rw [hs']; exact symAndBitKnown_shape _ _ _
              · have hp := V.pure_ok h; injection hp with hp _
                have hs' : s' = (symOrBitKnown s3 rb xb).2 := congrArg Prod.snd hp
                rw [hs']; exact symOrBitKnown_shape _ _ _
            | val vb =>
              cases vb with
              | bool tb => cases ta <;> cases tb <;> (cases V.pure_ok h; rfl)
              | _ => simp only at h; exact hnum _ _ h
            | _ => simp only at h; exact hnum _ _ h
          | word _ =>
            cases rb' with
            | val vb =>
              cases vb with
              | word _ => obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
              | _ => simp only at h; exact hnum _ _ h
            | _ => simp only at h; exact hnum _ _ h
          | counter _ =>
            cases rb' with
            | val vb =>
              cases vb with
              | counter _ => obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
              | _ => simp only at h; exact hnum _ _ h
            | _ => simp only at h; exact hnum _ _ h
          | _ => simp only at h; exact hnum _ _ h
        | _ => simp only at h; exact hnum _ _ h
      exact hfin.trans hm3
    | _ => exact (refuse_ok h).elim
  | .index a i, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨va, s1⟩, _, ha, h⟩ := V.bind_ok h
    obtain ⟨⟨vi, s2⟩, _, hi, h⟩ := V.bind_ok h
    obtain ⟨⟨o, s3⟩, _, ho, h⟩ := V.bind_ok h
    have hm3 : s3.shape = _ := (numberVWith_shape hdeep ho).trans
      ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hi).trans (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha))
    cases va with
    | val v => exact (indexV_shape hdeep h).trans hm3
    | tail c _ =>
      obtain ⟨⟨r, s4⟩, _, h1, h⟩ := V.bind_ok h
      cases r with
      | none => exact (refuse_ok h).elim
      | some v => exact ((indexV_shape hdeep h).trans (listV_shape hdeep h1)).trans hm3
    | _ => exact (refuse_ok h).elim
  | .call f args, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨vs, s1⟩, _, ha, h⟩ := V.bind_ok h
    cases vs with
    | list vs =>
      refine Eq.trans ?_ (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha)
      simp only at h
      vsplit at h
      · exact ownCall_shape h
      vsplit at h
      · vsplit at h
        · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
          cases V.pure_ok h1
          vsplit at h <;> first | exact scall_shape h | (cases V.pure_ok h; rfl)
        · obtain ⟨_, _, h1, h⟩ := V.bind_ok h
          vsplit at h <;> first | exact (scall_shape h).trans (hdeep.use h1) | (cases V.pure_ok h; exact hdeep.use h1)
      · cases hw : wholeThing ctx f vs with
        | some _ => simp only [hw] at h; exact thing_shape hdeep h
        | none => simp only [hw] at h; exact scall_shape h
    | _ => exact (refuse_ok h).elim
  | .list xs, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨vs, s1⟩, _, ha, h⟩ := V.bind_ok h
    cases vs with
    | list _ => cases V.pure_ok h; exact ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha
    | _ => exact (refuse_ok h).elim
  | .nil, _, _, _, _, _, _, _, h => rw [sevalWith] at h; cases V.pure_ok h; rfl
  | .cons a restE, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨v, s1⟩, _, ha, h⟩ := V.bind_ok h
    obtain ⟨⟨vs, s2⟩, _, hr, h⟩ := V.bind_ok h
    obtain ⟨⟨v', s3⟩, _, hv, h⟩ := V.bind_ok h
    cases vs with
    | list _ => cases V.pure_ok h; exact (argumentV_shape hdeep hv).trans ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hr).trans (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha))
    | _ => exact (refuse_ok h).elim
  | .letx x e restE, holdOk, env, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨v, s1⟩, _, he, h⟩ := V.bind_ok h
    have hm1 := ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl he
    cases v with
    | val vv =>
      cases vv with
      | bool _ => exact (refuse_ok h).elim
      | _ =>
        obtain ⟨⟨v', s2⟩, _, hv, h⟩ := V.bind_ok h
        obtain ⟨⟨r', s3⟩, _, hre, h⟩ := V.bind_ok h
        cases r' <;> try exact (refuse_ok h).elim
        all_goals (cases V.pure_ok h; exact ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hre).trans (argumentV_shape hdeep hv)).trans hm1)
    | _ =>
      obtain ⟨⟨v', s2⟩, _, hv, h⟩ := V.bind_ok h
      obtain ⟨⟨r', s3⟩, _, hre, h⟩ := V.bind_ok h
      cases r' <;> try exact (refuse_ok h).elim
      all_goals (cases V.pure_ok h; exact ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hre).trans (argumentV_shape hdeep hv)).trans hm1)
  | .each _ _ _ _, _, _, _, _, _, _, _, h => rw [sevalWith] at h; exact (refuse_ok h).elim
  | .slice a lo hi, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨va, s1⟩, _, ha, h⟩ := V.bind_ok h
    obtain ⟨⟨vlo, s2⟩, _, hlo, h⟩ := V.bind_ok h
    obtain ⟨⟨vhi, s3⟩, _, hhi, h⟩ := V.bind_ok h
    obtain ⟨⟨lo', s4⟩, _, hnlo, h⟩ := V.bind_ok h
    obtain ⟨⟨hi', s5⟩, _, hnhi, h⟩ := V.bind_ok h
    have hm5 : s5.shape = _ := (numberVWith_shape hdeep hnhi).trans ((numberVWith_shape hdeep hnlo).trans
      ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hhi).trans ((ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hlo).trans (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha))))
    cases va with
    | val v =>
      cases v with
      | region reg =>
        cases hr : ctx.contract.regions[reg]? with
        | none => simp only [hr] at h; exact (refuse_ok h).elim
        | some _ =>
          simp only [hr] at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          cases V.pure_ok h; exact hm5
      | slice reg off slen =>
        cases hr : ctx.contract.regions[reg]? with
        | none => simp only [hr] at h; exact (refuse_ok h).elim
        | some _ =>
          simp only [hr] at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          cases V.pure_ok h; exact hm5
      | _ => exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim
  | .withx a puts, _, _, _, _, _, _, _, h =>
    rw [sevalWith] at h
    obtain ⟨⟨va, s1⟩, _, ha, h⟩ := V.bind_ok h
    obtain ⟨⟨vp, s2⟩, _, hp, h⟩ := V.bind_ok h
    cases va with
    | val mv =>
      cases vp with
      | list ps =>
        cases hml : mutValLen ctx mv with
        | none => simp only [hml] at h; exact (refuse_ok h).elim
        | some n =>
          simp only [hml] at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h
          exact (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl hp).trans (ih _ (by simp only [SExpr.bin.sizeOf_spec, SExpr.ifx.sizeOf_spec, SExpr.index.sizeOf_spec, SExpr.call.sizeOf_spec, SExpr.list.sizeOf_spec, SExpr.cons.sizeOf_spec, SExpr.letx.sizeOf_spec, SExpr.slice.sizeOf_spec, SExpr.withx.sizeOf_spec]; omega) rfl ha)
      | _ => exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim

private theorem openCallWith_shape {ctx : Ctx} {deeper : Deeper}
    (hdeep : DeeperShape deeper)
    {s s' : Sym} {c : SCall} {o : Option Nat} {items rest : Items}
    (h : openCallWith ctx deeper s c items = .ok ((s', o), rest)) : s'.shape = s.shape := by
  unfold openCallWith at h
  cases hd : findDef ctx.defs c.f with
  | none => simp only [hd] at h; exact (refuse_ok h).elim
  | some d =>
    simp only [hd] at h
    by_cases hne : (d.params.length != c.args.length) = true
    · simp only [hne, ↓reduceIte] at h; exact (refuse_ok h).elim
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨r, s1⟩, _, he, h⟩ := V.bind_ok h
    have hm1 := sevalWith_shape hdeep he
    cases r with
    | tail c' hi => cases V.pure_ok h; exact hm1
    | val v =>
      cases v with
      | lin _ | word _ => cases V.pure_ok h; exact hm1
      | _ => exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim

theorem opener_shape {ctx : Ctx} : ∀ n, DeeperShape (opener ctx n)
  | 0 => ⟨fun h => by simp only [opener] at h; exact (refuse_ok h).elim, fun h => by simp only [opener] at h; exact (refuse_ok h).elim⟩
  | n + 1 => ⟨fun h => openCallWith_shape (opener_shape n) h, fun h => sevalWith_shape (opener_shape n) h⟩

/-- What `heldNew` gives is what `heldForWith` gives; it words its question alone differently. -/
theorem heldNew_ok {ctx : Ctx} {hi : Option Nat} {heldAs : Option Row} {s : Sym} {c : SCall} {r : Row × Sym} {items rest : Items}
    (h : heldNew ctx hi heldAs s c items = .ok (r, rest)) :
    heldForWith ctx (opener ctx DEEP) true hi HELD_FUEL [] s c true heldAs items = .ok (r, rest) :=
  asFresh_ok h

theorem heldNew_shape {ctx : Ctx} {hi : Option Nat} {heldAs : Option Row} {s s' : Sym} {c : SCall} {v : Row} {items rest : Items}
    (h : heldNew ctx hi heldAs s c items = .ok ((v, s'), rest)) : s'.shape = s.shape :=
  heldForWith_shape (opener_shape DEEP) HELD_FUEL (heldNew_ok h)

theorem openCall_shape {ctx : Ctx} {s s' : Sym} {c : SCall} {items rest : Items}
    (h : openCall ctx s c items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold openCall at h
  obtain ⟨⟨_, _⟩, _, eo, hp⟩ := V.bind_ok h
  cases V.pure_ok hp
  exact openCallWith_shape (opener_shape DEEP) eo

theorem seval_shape {ctx : Ctx} {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {r : SRes} {items rest : Items}
    (h : seval ctx env s e items = .ok ((r, s'), rest)) : s'.shape = s.shape :=
  sevalWith_shape (opener_shape DEEP) h

theorem sevalAssume_shape {ctx : Ctx} {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {r : SRes} {items rest : Items}
    (h : sevalAssume ctx env s e items = .ok ((r, s'), rest)) : s'.shape = s.shape :=
  sevalWith_shape (opener_shape DEEP) h

end Ode
