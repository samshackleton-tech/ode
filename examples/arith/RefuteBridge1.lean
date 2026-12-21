import RefuteDefs

/-!
# Contract-equation bridge, Part 1: Arithmetic and token/line parsing (`f6 .. f27`)

Proves `ValidCall ds fn` for the first 30 canonical definitions of contract
`fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca` under `Shape ds`.
-/

namespace RefuteBridge
open Ode RefuteMath

/-! ## Fast lookup-based helpers for `ValidCall` and `evalBody` -/

theorem Shape.find {ds : List Def} (sh : Shape ds) (d : Def) (hm : d ∈ expectedDefs) :
    findDef ds d.name = some d := sh d hm

theorem eb_g (f : String) {names : List String} {env : List (String × Val)}
    {gf : List Val → Option Val} {xs : List SExpr} {vs : List Val} {val : Val}
    (hlen : (f == "len") = false) (hmem : names.contains f = true)
    (hl : specTable.lookup f = some gf)
    (hargs : evalBodyArgs (only names) env (argList xs) = some vs)
    (hg : gf vs = some val) :
    evalBody (only names) env (c f xs) = some val :=
  eb_call hlen hargs (by simp only [only, hmem, ↓reduceIte, eb_lookup hl, hg])

theorem eb_ext_self (name : String) {F : Oracle} {env : List (String × Val)}
    {g : List Val → Option Val} {xs : List SExpr} {vs : List Val} {val : Val}
    (hlen : (name == "len") = false)
    (hargs : evalBodyArgs (ext F name g) env (argList xs) = some vs)
    (hg : g vs = some val) :
    evalBody (ext F name g) env (c name xs) = some val :=
  eb_call hlen hargs (by simp only [ext, ↓reduceIte, hg])

theorem eb_ext_g (f : String) {names : List String} {env : List (String × Val)}
    {self : String} {g gf : List Val → Option Val} {xs : List SExpr} {vs : List Val} {val : Val}
    (hlen : (f == "len") = false) (hne : f ≠ self) (hmem : names.contains f = true)
    (hl : specTable.lookup f = some gf)
    (hargs : evalBodyArgs (ext (only names) self g) env (argList xs) = some vs)
    (hg : gf vs = some val) :
    evalBody (ext (only names) self g) env (c f xs) = some val :=
  eb_call hlen hargs (by simp only [ext, hne, ↓reduceIte, only, hmem, eb_lookup hl, hg])

/-- Common `ValidCall` constructors using `specTable.lookup` + `onNat_elim`/`onBytes_elim`. -/
theorem mk_vc1N {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0] => onNat v0 fun a => some (.int (fn' a)) | _ => none)
    (h : ∀ (a : Nat) env args, Values ds env args [.int a] → Value ds env (.call fn args) (.int (fn' a))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0] =>
    dsimp only at hs
    obtain ⟨a, rfl, hs1⟩ := onNat_elim hs
    injection hs1 with hv; subst hv; exact h a env args hargs
  | [] | _ :: _ :: _ => contradiction

theorem mk_vc2N {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1] => onNat v0 fun a => onNat v1 fun b => some (.int (fn' a b)) | _ => none)
    (h : ∀ (a b : Nat) env args, Values ds env args [.int a, .int b] → Value ds env (.call fn args) (.int (fn' a b))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1] =>
    dsimp only at hs
    obtain ⟨a, rfl, hs1⟩ := onNat_elim hs
    obtain ⟨b, rfl, hs2⟩ := onNat_elim hs1
    injection hs2 with hv; subst hv; exact h a b env args hargs
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem mk_vc3N {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : Nat → Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1, v2] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c => some (.int (fn' a b c)) | _ => none)
    (h : ∀ (a b c : Nat) env args, Values ds env args [.int a, .int b, .int c] → Value ds env (.call fn args) (.int (fn' a b c))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only at hs
    obtain ⟨a, rfl, hs1⟩ := onNat_elim hs
    obtain ⟨b, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨c, rfl, hs3⟩ := onNat_elim hs2
    injection hs3 with hv; subst hv; exact h a b c env args hargs
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

theorem mk_vc4N {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : Nat → Nat → Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1, v2, v3] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c => onNat v3 fun d => some (.int (fn' a b c d)) | _ => none)
    (h : ∀ (a b c d : Nat) env args, Values ds env args [.int a, .int b, .int c, .int d] → Value ds env (.call fn args) (.int (fn' a b c d))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    dsimp only at hs
    obtain ⟨a, rfl, hs1⟩ := onNat_elim hs
    obtain ⟨b, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨c, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨d, rfl, hs4⟩ := onNat_elim hs3
    injection hs4 with hv; subst hv; exact h a b c d env args hargs
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem mk_vc6N {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : Nat → Nat → Nat → Nat → Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0,v1,v2,v3,v4,v5] => onNat v0 fun a => onNat v1 fun b => onNat v2 fun c => onNat v3 fun d => onNat v4 fun e => onNat v5 fun f => some (.int (fn' a b c d e f)) | _ => none)
    (h : ∀ (a b c d e f : Nat) env args, Values ds env args [.int a, .int b, .int c, .int d, .int e, .int f] → Value ds env (.call fn args) (.int (fn' a b c d e f))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    dsimp only at hs
    obtain ⟨a, rfl, hs1⟩ := onNat_elim hs
    obtain ⟨b, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨c, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨d, rfl, hs4⟩ := onNat_elim hs3
    obtain ⟨e, rfl, hs5⟩ := onNat_elim hs4
    obtain ⟨f, rfl, hs6⟩ := onNat_elim hs5
    injection hs6 with hv; subst hv; exact h a b c d e f env args hargs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem mk_vcBN {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : List Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1] => onBytes v0 fun s => onNat v1 fun a => some (.int (fn' s a)) | _ => none)
    (h : ∀ (s : List Nat) (a : Nat) env args, Values ds env args [.bytes s, .int a] → Value ds env (.call fn args) (.int (fn' s a))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1] =>
    dsimp only at hs
    obtain ⟨s, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨a, rfl, hs2⟩ := onNat_elim hs1
    injection hs2 with hv; subst hv; exact h s a env args hargs
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem mk_vcBNN {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : List Nat → Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1, v2] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => some (.int (fn' s a b)) | _ => none)
    (h : ∀ (s : List Nat) (a b : Nat) env args, Values ds env args [.bytes s, .int a, .int b] → Value ds env (.call fn args) (.int (fn' s a b))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only at hs
    obtain ⟨s, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨a, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨b, rfl, hs3⟩ := onNat_elim hs2
    injection hs3 with hv; subst hv; exact h s a b env args hargs
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

theorem mk_vcBNNN {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : List Nat → Nat → Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1, v2, v3] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c => some (.int (fn' s a b c)) | _ => none)
    (h : ∀ (s : List Nat) (a b c : Nat) env args, Values ds env args [.bytes s, .int a, .int b, .int c] → Value ds env (.call fn args) (.int (fn' s a b c))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    dsimp only at hs
    obtain ⟨s, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨a, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨b, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨c, rfl, hs4⟩ := onNat_elim hs3
    injection hs4 with hv; subst hv; exact h s a b c env args hargs
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => contradiction

theorem mk_vcBNNNN {ds : List Def} {fn : String} {gf : List Val → Option Val} {fn' : List Nat → Nat → Nat → Nat → Nat → Nat}
    (hl : specTable.lookup fn = some gf)
    (heq : ∀ vs, gf vs = match vs with | [v0, v1, v2, v3, v4] => onBytes v0 fun s => onNat v1 fun a => onNat v2 fun b => onNat v3 fun c => onNat v4 fun d => some (.int (fn' s a b c d)) | _ => none)
    (h : ∀ (s : List Nat) (a b c d : Nat) env args, Values ds env args [.bytes s, .int a, .int b, .int c, .int d] → Value ds env (.call fn args) (.int (fn' s a b c d))) :
    ValidCall ds fn := by
  intro vs val hs env args hargs
  rw [eb_lookup hl, heq] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    dsimp only at hs
    obtain ⟨s, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨a, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨b, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨c, rfl, hs4⟩ := onNat_elim hs3
    obtain ⟨d, rfl, hs5⟩ := onNat_elim hs4
    injection hs5 with hv; subst hv; exact h s a b c d env args hargs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => contradiction

macro "sp1" : tactic => `(tactic| (intro vs; match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl))
macro "sp2" : tactic => `(tactic| (intro vs; match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl))
macro "sp3" : tactic => `(tactic| (intro vs; match vs with | [_, _, _] => rfl | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl))
macro "sp4" : tactic => `(tactic| (intro vs; match vs with | [_, _, _, _] => rfl | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl))
macro "sp5" : tactic => `(tactic| (intro vs; match vs with | [_, _, _, _, _] => rfl | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl))
macro "sp6" : tactic => `(tactic| (intro vs; match vs with | [_, _, _, _, _, _] => rfl | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl))

theorem and_decide_false {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) :
    (decide P && decide Q) = false := by
  by_cases hp : P
  · have hq : ¬Q := fun q => h ⟨hp, q⟩
    simp [hp, hq]
  · simp [hp]

theorem or_decide_true {P Q : Prop} [Decidable P] [Decidable Q] (h : P ∨ Q) :
    (decide P || decide Q) = true := by
  rcases h with hp | hq
  · simp [hp]
  · simp [hq]

theorem or_decide_false {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∨ Q)) :
    (decide P || decide Q) = false := by
  have hp : ¬P := fun p => h (Or.inl p)
  have hq : ¬Q := fun q => h (Or.inr q)
  simp [hp, hq]

/-! ## Arithmetic definitions (`f6 .. f12`) -/

private theorem f6_gives {ds : List Def} (sh : Shape ds) :
    ∀ (k x d q r w : Nat) env args,
      Values ds env args [.int x, .int d, .int q, .int r, .int k, .int w] →
      Value ds env (.call "f6" args) (.int (div126Loop x d q r k w))
  | 0, x, d, q, r, w, env, args, hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f6 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f6, div126Loop]
    let env0 : List (String × Val) := [("a0", .int x), ("a1", .int d), ("a2", .int q), ("a3", .int r), ("a4", .int 0), ("a5", .int w)]
    have ha2 : evalBody emptyOracle env0 (v "a2") = some (.int q) := rfl
    have ha3 : evalBody emptyOracle env0 (v "a3") = some (.int r) := rfl
    have ha4 : evalBody emptyOracle env0 (v "a4") = some (.int 0) := rfl
    have ha5 : evalBody emptyOracle env0 (v "a5") = some (.int w) := rfl
    change evalBody emptyOracle env0 _ = _
    apply eb_ite_true (by simpa using eb_eq ha4 (eb_num 0))
    by_cases hw : w = 0
    · simp only [hw, ↓reduceIte]
      exact eb_ite_true (by simpa [hw] using eb_eq ha5 (eb_num 0)) ha2
    · simp only [hw, ↓reduceIte]
      exact eb_ite_false (by simpa [hw] using eb_eq ha5 (eb_num 0)) ha3
  | k + 1, x, d, q, r, w, env, args, hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f6 (by simp [expectedDefs])) rfl hargs _).mpr
    let g : List Val → Option Val := fun
      | [v0, v1, v2, v3, v4, v5] =>
          onNat v0 fun x' => onNat v1 fun d' => onNat v2 fun q' =>
          onNat v3 fun r' => onNat v4 fun k' => onNat v5 fun w' =>
            if k' = k then some (.int (div126Loop x' d' q' r' k w')) else none
      | _ => none
    let F := ext emptyOracle "f6" g
    have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' a' ha' => by
      match vs with
      | [v0, v1, v2, v3, v4, v5] =>
        dsimp only [g] at hg
        obtain ⟨x', rfl, hg1⟩ := onNat_elim hg
        obtain ⟨d', rfl, hg2⟩ := onNat_elim hg1
        obtain ⟨q', rfl, hg3⟩ := onNat_elim hg2
        obtain ⟨r', rfl, hg4⟩ := onNat_elim hg3
        obtain ⟨k', rfl, hg5⟩ := onNat_elim hg4
        obtain ⟨w', rfl, hg6⟩ := onNat_elim hg5
        split at hg6
        · rename_i hk; subst k'; injection hg6 with hv; subst hv
          exact f6_gives sh k x' d' q' r' w' e' a' ha'
        · contradiction
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        dsimp only [g] at hg; contradiction
    apply evalBody_sound hF
    dsimp only [def_f6, div126Loop]
    let env0 : List (String × Val) := [("a0", .int x), ("a1", .int d), ("a2", .int q), ("a3", .int r), ("a4", .int (k + 1)), ("a5", .int w)]
    have ha0 : evalBody F env0 (v "a0") = some (.int x) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int q) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int r) := rfl
    have ha4 : evalBody F env0 (v "a4") = some (.int (k + 1)) := rfl
    have ha5 : evalBody F env0 (v "a5") = some (.int w) := rfl
    change evalBody F env0 _ = _
    apply eb_ite_false (by simpa using eb_eq ha4 (eb_num 0))
    have he7 := eb_add (eb_mul (eb_num 2) ha3) (eb_div ha0 (eb_num B125) b125_pos)
    have he5 := eb_mul (eb_num 2) (eb_mod ha0 (eb_num B125) b125_pos)
    have he6 := eb_mod (eb_mul (eb_num 2) ha2) (eb_num B126) (by decide)
    have he4 := eb_sub ha4 (eb_num 1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.add_sub_cancel] at he4
    by_cases hge : 2 * r + x / B125 ≥ d
    · simp only [hge, ↓reduceIte]
      apply eb_ite_true (by simpa [hge] using eb_ge he7 ha1)
      exact eb_ext_self "f6" (by decide) (el_cons he5 (el_cons ha1 (el_cons (eb_add he6 (eb_num 1)) (el_cons (eb_sub he7 ha1 hge) (el_cons he4 (el_cons ha5 el_nil))))))
        (by simp only [g, onNat_nat, ↓reduceIte])
    · simp only [hge, ↓reduceIte]
      apply eb_ite_false (by simpa [hge] using eb_ge he7 ha1)
      exact eb_ext_self "f6" (by decide) (el_cons he5 (el_cons ha1 (el_cons he6 (el_cons he7 (el_cons he4 (el_cons ha5 el_nil))))))
        (by simp only [g, onNat_nat, ↓reduceIte])

theorem vc_f6 {ds : List Def} (sh : Shape ds) : ValidCall ds "f6" :=
  mk_vc6N (gf := g_f6) rfl (by sp6) fun x d q r k w env args hargs => f6_gives sh k x d q r w env args hargs

theorem vc_f5 {ds : List Def} (sh : Shape ds) : ValidCall ds "f5" :=
  mk_vc2N (gf := g_f5) (fn' := fun n d => div126Loop n d 0 0 126 0 % W64) rfl (by sp2) fun n d env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f5 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f6"]
    apply evalBody_sound (only_ok (names := ["f6"]) (by intro f hf; simp at hf; subst hf; exact vc_f6 sh))
    dsimp only [def_f5]
    let env0 : List (String × Val) := [("a0", .int n), ("a1", .int d)]
    have ha0 : evalBody F env0 (v "a0") = some (.int n) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    change evalBody F env0 _ = _
    have h6 := eb_g "f6" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 126) (el_cons (eb_num 0) el_nil))))))
      (by simp only [g_f6, onNat_nat]; rfl)
    exact eb_mod h6 (eb_num W64) (by decide)

theorem vc_f7 {ds : List Def} (sh : Shape ds) : ValidCall ds "f7" :=
  mk_vc2N (gf := g_f7) (fn' := fun n d => div126Loop n d 0 0 126 0 / W64) rfl (by sp2) fun n d env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f7 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f6"]
    apply evalBody_sound (only_ok (names := ["f6"]) (by intro f hf; simp at hf; subst hf; exact vc_f6 sh))
    dsimp only [def_f7]
    let env0 : List (String × Val) := [("a0", .int n), ("a1", .int d)]
    have ha0 : evalBody F env0 (v "a0") = some (.int n) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    change evalBody F env0 _ = _
    have h6 := eb_g "f6" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 126) (el_cons (eb_num 0) el_nil))))))
      (by simp only [g_f6, onNat_nat]; rfl)
    exact eb_div h6 (eb_num W64) (by decide)

theorem vc_f8 {ds : List Def} (sh : Shape ds) : ValidCall ds "f8" :=
  mk_vc2N (gf := g_f8) (fn' := fun n d => div126Loop n d 0 0 126 1 / W64) rfl (by sp2) fun n d env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f8 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f6"]
    apply evalBody_sound (only_ok (names := ["f6"]) (by intro f hf; simp at hf; subst hf; exact vc_f6 sh))
    dsimp only [def_f8]
    let env0 : List (String × Val) := [("a0", .int n), ("a1", .int d)]
    have ha0 : evalBody F env0 (v "a0") = some (.int n) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    change evalBody F env0 _ = _
    have h6 := eb_g "f6" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 126) (el_cons (eb_num 1) el_nil))))))
      (by simp only [g_f6, onNat_nat]; rfl)
    exact eb_div h6 (eb_num W64) (by decide)

theorem vc_f9 {ds : List Def} (sh : Shape ds) : ValidCall ds "f9" :=
  mk_vc2N (gf := g_f9) (fn' := fun n d => div126Loop n d 0 0 126 1 % W64) rfl (by sp2) fun n d env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f9 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f6"]
    apply evalBody_sound (only_ok (names := ["f6"]) (by intro f hf; simp at hf; subst hf; exact vc_f6 sh))
    dsimp only [def_f9]
    let env0 : List (String × Val) := [("a0", .int n), ("a1", .int d)]
    have ha0 : evalBody F env0 (v "a0") = some (.int n) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    change evalBody F env0 _ = _
    have h6 := eb_g "f6" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 126) (el_cons (eb_num 1) el_nil))))))
      (by simp only [g_f6, onNat_nat]; rfl)
    exact eb_mod h6 (eb_num W64) (by decide)

theorem vc_f4 {ds : List Def} (sh : Shape ds) : ValidCall ds "f4" :=
  mk_vc4N (gf := g_f4) rfl (by sp4) fun m d fm w env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f4 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f5", "f7", "f8", "f9"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f5 sh
      · exact vc_f7 sh
      · exact vc_f8 sh
      · exact vc_f9 sh
    apply evalBody_sound hF
    dsimp only [def_f4, s126DivNegW]
    let env0 : List (String × Val) := [("a0", .int m), ("a1", .int d), ("a2", .int fm), ("a3", .int w)]
    have ha0 : evalBody F env0 (v "a0") = some (.int m) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int fm) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int w) := rfl
    change evalBody F env0 _ = _
    have h7 := eb_g "f7" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f7, onNat_nat]; rfl)
    have h5 := eb_g "f5" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f5, onNat_nat]; rfl)
    have h8 := eb_g "f8" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f8, onNat_nat]; rfl)
    have h9 := eb_g "f9" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f9, onNat_nat]; rfl)
    have hlo_lt : div126Loop m d 0 0 126 0 % W64 < W64 := Nat.mod_lt _ (by decide)
    by_cases hqhi : div126Loop m d 0 0 126 0 / W64 ≥ W62
    · simp only [hqhi, ↓reduceIte]
      exact eb_ite_true (by simpa [hqhi] using eb_ge h7 (eb_num W62)) (eb_num 0)
    · simp only [hqhi, ↓reduceIte]
      apply eb_ite_false (by simpa [hqhi] using eb_ge h7 (eb_num W62))
      have hrem := eb_and (eb_eq h8 (eb_num 0)) (eb_eq h9 (eb_num 0))
      by_cases hr0 : div126Loop m d 0 0 126 1 / W64 = 0 ∧ div126Loop m d 0 0 126 1 % W64 = 0
      · simp only [hr0, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hr0] using hrem)
        by_cases hqlo : div126Loop m d 0 0 126 0 % W64 = 0
        · simp only [hqlo, ↓reduceIte]
          apply eb_ite_true (by simpa [hqlo] using eb_eq h5 (eb_num 0))
          by_cases hw : w = 0
          · simp only [hw, ↓reduceIte]
            exact eb_ite_true (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_sub (eb_num W62) h7 (by omega))
          · simp only [hw, ↓reduceIte]
            exact eb_ite_false (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_num 0)
        · simp only [hqlo, ↓reduceIte]
          apply eb_ite_false (by simpa [hqlo] using eb_eq h5 (eb_num 0))
          by_cases hw : w = 0
          · simp only [hw, ↓reduceIte]
            exact eb_ite_true (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_sub (eb_num (W62 - 1)) h7 (by omega))
          · simp only [hw, ↓reduceIte]
            exact eb_ite_false (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_sub (eb_num W64) h5 (by omega))
      · simp only [hr0, ↓reduceIte]
        rw [and_decide_false hr0] at hrem
        apply eb_ite_false hrem
        by_cases hfm : fm = 0
        · simp only [hfm, ↓reduceIte]
          exact eb_ite_true (by simpa [hfm] using eb_eq ha2 (eb_num 0)) (eb_num 0)
        · simp only [hfm, ↓reduceIte]
          apply eb_ite_false (by simpa [hfm] using eb_eq ha2 (eb_num 0))
          have hmax := eb_and (eb_eq h7 (eb_num (W62 - 1))) (eb_eq h5 (eb_num (W64 - 1)))
          by_cases hm2 : div126Loop m d 0 0 126 0 / W64 = W62 - 1 ∧ div126Loop m d 0 0 126 0 % W64 = W64 - 1
          · simp only [hm2, and_self, ↓reduceIte]
            exact eb_ite_true (by simpa [hm2] using hmax) (eb_num 0)
          · simp only [hm2, ↓reduceIte]
            rw [and_decide_false hm2] at hmax
            apply eb_ite_false hmax
            by_cases hw : w = 0
            · simp only [hw, ↓reduceIte]
              exact eb_ite_true (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_sub (eb_num (W62 - 1)) h7 (by omega))
            · simp only [hw, ↓reduceIte]
              exact eb_ite_false (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_sub (eb_num (W64 - 1)) h5 (by omega))

theorem vc_f3 {ds : List Def} (sh : Shape ds) : ValidCall ds "f3" :=
  mk_vc4N (gf := g_f3) rfl (by sp4) fun x d fm w env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f3 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f4", "f5", "f7", "f8", "f9"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact vc_f4 sh
      · exact vc_f5 sh
      · exact vc_f7 sh
      · exact vc_f8 sh
      · exact vc_f9 sh
    apply evalBody_sound hF
    dsimp only [def_f3, s126DivW]
    let env0 : List (String × Val) := [("a0", .int x), ("a1", .int d), ("a2", .int fm), ("a3", .int w)]
    have ha0 : evalBody F env0 (v "a0") = some (.int x) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int d) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int fm) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int w) := rfl
    change evalBody F env0 _ = _
    have hbad := eb_or (eb_or (eb_or (eb_eq ha0 (eb_num 0)) (eb_ge ha0 (eb_num B127)))
                              (eb_eq ha1 (eb_num 0))) (eb_ge ha1 (eb_num B126))
    by_cases h0 : x = 0 ∨ x ≥ B127 ∨ d = 0 ∨ d ≥ B126
    · simp only [h0, ↓reduceIte]
      have ht : (((decide (x = 0) || decide (B127 ≤ x)) || decide (d = 0)) || decide (B126 ≤ d)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbad; exact eb_ite_true hbad (eb_num 0)
    · simp only [h0, ↓reduceIte]
      have hf : (((decide (x = 0) || decide (B127 ≤ x)) || decide (d = 0)) || decide (B126 ≤ d)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbad; apply eb_ite_false hbad
      by_cases hge : x ≥ B126
      · simp only [hge, ↓reduceIte]
        apply eb_ite_true (by simpa [hge] using eb_ge ha0 (eb_num B126))
        have he0 := eb_sub ha0 (eb_num B126) hge
        have h7 := eb_g "f7" (by decide) (by decide) rfl (el_cons he0 (el_cons ha1 el_nil)) (by simp only [g_f7, onNat_nat]; rfl)
        have h5 := eb_g "f5" (by decide) (by decide) rfl (el_cons he0 (el_cons ha1 el_nil)) (by simp only [g_f5, onNat_nat]; rfl)
        have h8 := eb_g "f8" (by decide) (by decide) rfl (el_cons he0 (el_cons ha1 el_nil)) (by simp only [g_f8, onNat_nat]; rfl)
        have h9 := eb_g "f9" (by decide) (by decide) rfl (el_cons he0 (el_cons ha1 el_nil)) (by simp only [g_f9, onNat_nat]; rfl)
        by_cases hqhi : div126Loop (x - B126) d 0 0 126 0 / W64 ≥ W62
        · simp only [hqhi, ↓reduceIte]
          exact eb_ite_true (by simpa [hqhi] using eb_ge h7 (eb_num W62)) (eb_num 0)
        · simp only [hqhi, ↓reduceIte]
          apply eb_ite_false (by simpa [hqhi] using eb_ge h7 (eb_num W62))
          have hrem := eb_and (eb_eq ha2 (eb_num 0)) (eb_or (eb_ne h8 (eb_num 0)) (eb_ne h9 (eb_num 0)))
          by_cases hnr : fm = 0 ∧ (div126Loop (x - B126) d 0 0 126 1 / W64 ≠ 0 ∨ div126Loop (x - B126) d 0 0 126 1 % W64 ≠ 0)
          · simp only [hnr]
            have hrt : (decide (fm = 0) && (decide (div126Loop (x - B126) d 0 0 126 1 / W64 ≠ 0) || decide (div126Loop (x - B126) d 0 0 126 1 % W64 ≠ 0))) = true := by
              rw [decide_eq_true hnr.1, or_decide_true hnr.2]; rfl
            rw [hrt] at hrem; exact eb_ite_true hrem (eb_num 0)
          · simp only [hnr, ↓reduceIte]
            have hrf : (decide (fm = 0) && (decide (div126Loop (x - B126) d 0 0 126 1 / W64 ≠ 0) || decide (div126Loop (x - B126) d 0 0 126 1 % W64 ≠ 0))) = false := by
              by_cases hfm : fm = 0
              · have ho : ¬(div126Loop (x - B126) d 0 0 126 1 / W64 ≠ 0 ∨ div126Loop (x - B126) d 0 0 126 1 % W64 ≠ 0) :=
                  fun q => hnr ⟨hfm, q⟩
                rw [decide_eq_true hfm, or_decide_false ho]; rfl
              · simp [hfm]
            rw [hrf] at hrem; apply eb_ite_false hrem
            by_cases hw : w = 0
            · simp only [hw, ↓reduceIte]
              exact eb_ite_true (by simpa [hw] using eb_eq ha3 (eb_num 0)) (eb_add (eb_num W62) h7)
            · simp only [hw, ↓reduceIte]
              exact eb_ite_false (by simpa [hw] using eb_eq ha3 (eb_num 0)) h5
      · simp only [hge, ↓reduceIte]
        apply eb_ite_false (by simpa [hge] using eb_ge ha0 (eb_num B126))
        exact eb_g "f4" (by decide) (by decide) rfl
          (el_cons (eb_sub (eb_num B126) ha0 (by omega)) (el_cons ha1 (el_cons ha2 (el_cons ha3 el_nil))))
          (by simp only [g_f4, onNat_nat])

theorem vc_f11 {ds : List Def} (sh : Shape ds) : ValidCall ds "f11" :=
  mk_vc2N (gf := g_f11) rfl (by sp2) fun x y env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f11 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f11, s126Add]
    let env0 : List (String × Val) := [("a0", .int x), ("a1", .int y)]
    have ha0 : evalBody emptyOracle env0 (v "a0") = some (.int x) := rfl
    have ha1 : evalBody emptyOracle env0 (v "a1") = some (.int y) := rfl
    change evalBody emptyOracle env0 _ = _
    have hbad := eb_or (eb_or (eb_or (eb_eq ha0 (eb_num 0)) (eb_eq ha1 (eb_num 0)))
                              (eb_ge ha0 (eb_num B127))) (eb_ge ha1 (eb_num B127))
    by_cases h0 : x = 0 ∨ y = 0 ∨ x ≥ B127 ∨ y ≥ B127
    · simp only [h0, ↓reduceIte]
      have ht : (((decide (x = 0) || decide (y = 0)) || decide (B127 ≤ x)) || decide (B127 ≤ y)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbad; exact eb_ite_true hbad (eb_num 0)
    · simp only [h0, ↓reduceIte]
      have hf : (((decide (x = 0) || decide (y = 0)) || decide (B127 ≤ x)) || decide (B127 ≤ y)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbad; apply eb_ite_false hbad
      have hs := eb_add ha0 ha1
      by_cases hlo : x + y ≤ B126
      · simp only [hlo, ↓reduceIte]
        exact eb_ite_true (by simpa [hlo] using eb_le hs (eb_num B126)) (eb_num 0)
      · simp only [hlo, ↓reduceIte]
        apply eb_ite_false (by simpa [hlo] using eb_le hs (eb_num B126))
        by_cases hhi : x + y ≥ B126x3
        · simp only [hhi, ↓reduceIte]
          exact eb_ite_true (by simpa [hhi] using eb_ge hs (eb_num B126x3)) (eb_num 0)
        · simp only [hhi, ↓reduceIte]
          apply eb_ite_false (by simpa [hhi] using eb_ge hs (eb_num B126x3))
          exact eb_sub hs (eb_num B126) (by omega)

theorem vc_f10 {ds : List Def} (sh : Shape ds) : ValidCall ds "f10" :=
  mk_vc3N (gf := g_f10) rfl (by sp3) fun x y w env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f10 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f11"]
    apply evalBody_sound (only_ok (names := ["f11"]) (by intro f hf; simp at hf; subst hf; exact vc_f11 sh))
    dsimp only [def_f10, s126AddW]
    let env0 : List (String × Val) := [("a0", .int x), ("a1", .int y), ("a2", .int w)]
    have ha0 : evalBody F env0 (v "a0") = some (.int x) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int y) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int w) := rfl
    change evalBody F env0 _ = _
    have h11 := eb_g "f11" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f11, onNat_nat]; rfl)
    by_cases hw : w = 0
    · simp only [hw, ↓reduceIte]
      exact eb_ite_true (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_div h11 (eb_num W64) (by decide))
    · simp only [hw, ↓reduceIte]
      exact eb_ite_false (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_mod h11 (eb_num W64) (by decide))

private theorem f14_gives {ds : List Def} (sh : Shape ds) :
    ∀ (k a b acc : Nat) env args,
      Values ds env args [.int a, .int b, .int acc, .int k] →
      Value ds env (.call "f14" args) (.int (mul126Loop a b acc k))
  | 0, a, b, acc, env, args, hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f14 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f14, mul126Loop]
    let env0 : List (String × Val) := [("a0", .int a), ("a1", .int b), ("a2", .int acc), ("a3", .int 0)]
    have ha2 : evalBody emptyOracle env0 (v "a2") = some (.int acc) := rfl
    have ha3 : evalBody emptyOracle env0 (v "a3") = some (.int 0) := rfl
    change evalBody emptyOracle env0 _ = _
    exact eb_ite_true (by simpa using eb_eq ha3 (eb_num 0)) ha2
  | k + 1, a, b, acc, env, args, hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f14 (by simp [expectedDefs])) rfl hargs _).mpr
    let g : List Val → Option Val := fun
      | [v0, v1, v2, v3] =>
          onNat v0 fun a' => onNat v1 fun b' => onNat v2 fun acc' => onNat v3 fun k' =>
            if k' = k then some (.int (mul126Loop a' b' acc' k)) else none
      | _ => none
    let F := ext emptyOracle "f14" g
    have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
      match vs with
      | [v0, v1, v2, v3] =>
        dsimp only [g] at hg
        obtain ⟨a', rfl, hg1⟩ := onNat_elim hg
        obtain ⟨b', rfl, hg2⟩ := onNat_elim hg1
        obtain ⟨acc', rfl, hg3⟩ := onNat_elim hg2
        obtain ⟨k', rfl, hg4⟩ := onNat_elim hg3
        split at hg4
        · rename_i hk; subst k'; injection hg4 with hv; subst hv
          exact f14_gives sh k a' b' acc' e' args' ha'
        · contradiction
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
    apply evalBody_sound hF
    dsimp only [def_f14, mul126Loop]
    let env0 : List (String × Val) := [("a0", .int a), ("a1", .int b), ("a2", .int acc), ("a3", .int (k + 1))]
    have ha0 : evalBody F env0 (v "a0") = some (.int a) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int b) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int acc) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int (k + 1)) := rfl
    change evalBody F env0 _ = _
    apply eb_ite_false (by simpa using eb_eq ha3 (eb_num 0))
    by_cases hbig : acc ≥ B125
    · simp only [hbig, ↓reduceIte]
      exact eb_ite_true (by simpa [hbig] using eb_ge ha2 (eb_num B125)) (eb_num B126)
    · simp only [hbig, ↓reduceIte]
      apply eb_ite_false (by simpa [hbig] using eb_ge ha2 (eb_num B125))
      have he0 := eb_mul (eb_num 2) ha2
      have he4 := eb_mul (eb_num 2) (eb_mod ha1 (eb_num B125) b125_pos)
      have he2 := eb_sub ha3 (eb_num 1) (Nat.succ_le_succ (Nat.zero_le k))
      rw [Nat.add_sub_cancel] at he2
      have hbit := eb_eq (eb_div ha1 (eb_num B125) b125_pos) (eb_num 1)
      by_cases h1 : b / B125 = 1
      · simp only [h1, ↓reduceIte]
        apply eb_ite_true (by simpa [h1] using hbit)
        have he3 := eb_add he0 ha0
        by_cases hov : 2 * acc + a ≥ B126
        · simp only [hov, ↓reduceIte]
          exact eb_ite_true (by simpa [hov] using eb_ge he3 (eb_num B126)) (eb_num B126)
        · simp only [hov, ↓reduceIte]
          apply eb_ite_false (by simpa [hov] using eb_ge he3 (eb_num B126))
          exact eb_ext_self "f14" (by decide) (el_cons ha0 (el_cons he4 (el_cons he3 (el_cons he2 el_nil)))) (by simp only [g, onNat_nat, ↓reduceIte])
      · simp only [h1, ↓reduceIte]
        apply eb_ite_false (by simpa [h1] using hbit)
        exact eb_ext_self "f14" (by decide) (el_cons ha0 (el_cons he4 (el_cons he0 (el_cons he2 el_nil)))) (by simp only [g, onNat_nat, ↓reduceIte])

theorem vc_f14 {ds : List Def} (sh : Shape ds) : ValidCall ds "f14" :=
  mk_vc4N (gf := g_f14) rfl (by sp4) fun a b acc k env args hargs => f14_gives sh k a b acc env args hargs

theorem vc_f13 {ds : List Def} (sh : Shape ds) : ValidCall ds "f13" :=
  mk_vc2N (gf := g_f13) (fn' := fun a b => mul126Loop a b 0 126 % W64) rfl (by sp2) fun a b env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f13 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f14"]
    apply evalBody_sound (only_ok (names := ["f14"]) (by intro f hf; simp at hf; subst hf; exact vc_f14 sh))
    dsimp only [def_f13]
    let env0 : List (String × Val) := [("a0", .int a), ("a1", .int b)]
    have ha0 : evalBody F env0 (v "a0") = some (.int a) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int b) := rfl
    change evalBody F env0 _ = _
    have h14 := eb_g "f14" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 126) el_nil)))) (by simp only [g_f14, onNat_nat]; rfl)
    exact eb_mod h14 (eb_num W64) (by decide)

theorem vc_f15 {ds : List Def} (sh : Shape ds) : ValidCall ds "f15" :=
  mk_vc2N (gf := g_f15) (fn' := fun a b => mul126Loop a b 0 126 / W64) rfl (by sp2) fun a b env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f15 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f14"]
    apply evalBody_sound (only_ok (names := ["f14"]) (by intro f hf; simp at hf; subst hf; exact vc_f14 sh))
    dsimp only [def_f15]
    let env0 : List (String × Val) := [("a0", .int a), ("a1", .int b)]
    have ha0 : evalBody F env0 (v "a0") = some (.int a) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int b) := rfl
    change evalBody F env0 _ = _
    have h14 := eb_g "f14" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 126) el_nil)))) (by simp only [g_f14, onNat_nat]; rfl)
    exact eb_div h14 (eb_num W64) (by decide)

theorem vc_f12 {ds : List Def} (sh : Shape ds) : ValidCall ds "f12" :=
  mk_vc3N (gf := g_f12) rfl (by sp3) fun a x w env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f12 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f13", "f15"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl
      · exact vc_f13 sh
      · exact vc_f15 sh
    apply evalBody_sound hF
    dsimp only [def_f12, s126MulW]
    let env0 : List (String × Val) := [("a0", .int a), ("a1", .int x), ("a2", .int w)]
    have ha0 : evalBody F env0 (v "a0") = some (.int a) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int x) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int w) := rfl
    change evalBody F env0 _ = _
    have hbad := eb_or (eb_or (eb_or (eb_eq ha0 (eb_num 0)) (eb_ge ha0 (eb_num B126)))
                              (eb_eq ha1 (eb_num 0))) (eb_ge ha1 (eb_num B127))
    by_cases h0 : a = 0 ∨ a ≥ B126 ∨ x = 0 ∨ x ≥ B127
    · simp only [h0, ↓reduceIte]
      have ht : (((decide (a = 0) || decide (B126 ≤ a)) || decide (x = 0)) || decide (B127 ≤ x)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbad; exact eb_ite_true hbad (eb_num 0)
    · simp only [h0, ↓reduceIte]
      have hf : (((decide (a = 0) || decide (B126 ≤ a)) || decide (x = 0)) || decide (B127 ≤ x)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbad; apply eb_ite_false hbad
      by_cases hge : x ≥ B126
      · simp only [hge, ↓reduceIte]
        apply eb_ite_true (by simpa [hge] using eb_ge ha1 (eb_num B126))
        have he1 := eb_sub ha1 (eb_num B126) hge
        have h15 := eb_g "f15" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 el_nil)) (by simp only [g_f15, onNat_nat]; rfl)
        have h13 := eb_g "f13" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 el_nil)) (by simp only [g_f13, onNat_nat]; rfl)
        by_cases hmh : mul126Loop a (x - B126) 0 126 / W64 ≥ W62
        · simp only [hmh, ↓reduceIte]
          exact eb_ite_true (by simpa [hmh] using eb_ge h15 (eb_num W62)) (eb_num 0)
        · simp only [hmh, ↓reduceIte]
          apply eb_ite_false (by simpa [hmh] using eb_ge h15 (eb_num W62))
          by_cases hw : w = 0
          · simp only [hw, ↓reduceIte]
            exact eb_ite_true (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_add (eb_num W62) h15)
          · simp only [hw, ↓reduceIte]
            exact eb_ite_false (by simpa [hw] using eb_eq ha2 (eb_num 0)) h13
      · simp only [hge, ↓reduceIte]
        apply eb_ite_false (by simpa [hge] using eb_ge ha1 (eb_num B126))
        have he0 := eb_sub (eb_num B126) ha1 (by omega)
        have h15 := eb_g "f15" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 el_nil)) (by simp only [g_f15, onNat_nat]; rfl)
        have h13 := eb_g "f13" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 el_nil)) (by simp only [g_f13, onNat_nat]; rfl)
        have hml_lt : mul126Loop a (B126 - x) 0 126 % W64 < W64 := Nat.mod_lt _ (by decide)
        by_cases hmh : mul126Loop a (B126 - x) 0 126 / W64 ≥ W62
        · simp only [hmh, ↓reduceIte]
          exact eb_ite_true (by simpa [hmh] using eb_ge h15 (eb_num W62)) (eb_num 0)
        · simp only [hmh, ↓reduceIte]
          apply eb_ite_false (by simpa [hmh] using eb_ge h15 (eb_num W62))
          by_cases hml : mul126Loop a (B126 - x) 0 126 % W64 = 0
          · simp only [hml, ↓reduceIte]
            apply eb_ite_true (by simpa [hml] using eb_eq h13 (eb_num 0))
            by_cases hw : w = 0
            · simp only [hw, ↓reduceIte]
              exact eb_ite_true (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_sub (eb_num W62) h15 (by omega))
            · simp only [hw, ↓reduceIte]
              exact eb_ite_false (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_num 0)
          · simp only [hml, ↓reduceIte]
            apply eb_ite_false (by simpa [hml] using eb_eq h13 (eb_num 0))
            by_cases hw : w = 0
            · simp only [hw, ↓reduceIte]
              exact eb_ite_true (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_sub (eb_num (W62 - 1)) h15 (by omega))
            · simp only [hw, ↓reduceIte]
              exact eb_ite_false (by simpa [hw] using eb_eq ha2 (eb_num 0)) (eb_sub (eb_num W64) h13 (by omega))

end RefuteBridge
