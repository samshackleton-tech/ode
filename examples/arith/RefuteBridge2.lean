import RefuteBridge1

/-!
# Contract-equation bridge, Part 2: Line, token, integer, and field parsing (`f17 .. f27`)

Proves `ValidCall ds fn` for the 17 parsing definitions `f17, f18, f22, f21, f20,
f19, f16, f25, f24, f26, f23, f32, f31, f30, f29, f28, f27`.
-/

namespace RefuteBridge
open Ode RefuteMath

private theorem f17_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed] →
      Value ds env (.call "f17" args) (.int (tokEnd s p ed)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f17 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' =>
        if h : ed' - p' < ed - p then some (.int (tokEnd s' p' ed')) else none
    | _ => none
  let F := ext emptyOracle "f17" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f17_gives sh s' p' ed' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f17]; rw [tokEnd]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
  change evalBody F env0 _ = _
  have hstop := eb_or (eb_ge ha1 ha2) (eb_ge ha1 (eb_len ha0))
  by_cases hlt : p < ed ∧ p < s.length
  · simp only [hlt, and_self, ↓reduceDIte]
    have hf : (decide (ed ≤ p) || decide (s.length ≤ p)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hstop; apply eb_ite_false hstop
    have hidx := eb_idx_get ha0 ha1 hlt.2
    by_cases hsp : s[p]'hlt.2 = 32
    · simp only [hsp, ↓reduceIte]
      exact eb_ite_true (by simpa [hsp] using eb_eq hidx (eb_num 32)) ha1
    · simp only [hsp, ↓reduceIte]
      apply eb_ite_false (by simpa [hsp] using eb_eq hidx (eb_num 32))
      exact eb_ext_self "f17" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha2
termination_by ed - p

theorem vc_f17 {ds : List Def} (sh : Shape ds) : ValidCall ds "f17" :=
  mk_vcBNN (gf := g_f17) rfl (by sp3) fun s p ed _ _ hargs => f17_gives sh s p ed hargs

private theorem f18_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed] →
      Value ds env (.call "f18" args) (.int (skipSp s p ed)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f18 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' =>
        if h : ed' - p' < ed - p then some (.int (skipSp s' p' ed')) else none
    | _ => none
  let F := ext emptyOracle "f18" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f18_gives sh s' p' ed' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f18]; rw [skipSp]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
  change evalBody F env0 _ = _
  have hstop := eb_or (eb_ge ha1 ha2) (eb_ge ha1 (eb_len ha0))
  by_cases hlt : p < ed ∧ p < s.length
  · simp only [hlt, and_self, ↓reduceDIte]
    have hf : (decide (ed ≤ p) || decide (s.length ≤ p)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hstop; apply eb_ite_false hstop
    have hidx := eb_idx_get ha0 ha1 hlt.2
    by_cases hsp : s[p]'hlt.2 = 32
    · simp only [hsp, ↓reduceIte]
      apply eb_ite_true (by simpa [hsp] using eb_eq hidx (eb_num 32))
      exact eb_ext_self "f18" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
    · simp only [hsp, ↓reduceIte]
      exact eb_ite_false (by simpa [hsp] using eb_eq hidx (eb_num 32)) ha1
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha2
termination_by ed - p

theorem vc_f18 {ds : List Def} (sh : Shape ds) : ValidCall ds "f18" :=
  mk_vcBNN (gf := g_f18) rfl (by sp3) fun s p ed _ _ hargs => f18_gives sh s p ed hargs

theorem vc_f22 {ds : List Def} (sh : Shape ds) : ValidCall ds "f22" :=
  mk_vc1N (gf := g_f22) rfl (by sp1) fun ch env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f22 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f22, decDigit]
    let env0 : List (String × Val) := [("a0", .int ch)]
    have ha0 : evalBody emptyOracle env0 (v "a0") = some (.int ch) := rfl
    change evalBody emptyOracle env0 _ = _
    have hc := eb_and (eb_ge ha0 (eb_num 48)) (eb_le ha0 (eb_num 57))
    by_cases hd : 48 ≤ ch ∧ ch ≤ 57
    · simp only [hd, and_self, ↓reduceIte]
      exact eb_ite_true (by simpa [hd] using hc) (eb_sub ha0 (eb_num 48) hd.1)
    · simp only [hd, ↓reduceIte]
      rw [and_decide_false hd] at hc; exact eb_ite_false hc (eb_num 10)

private theorem f21_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed acc : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed, .int acc] →
      Value ds env (.call "f21" args) (.int (decMag s p ed acc)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f21 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' => onNat v3 fun acc' =>
        if h : ed' - p' < ed - p then some (.int (decMag s' p' ed' acc')) else none
    | _ => none
  let F := ext (only ["f22"]) "f21" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by simp at hf; subst hf; exact vc_f22 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨acc', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f21_gives sh s' p' ed' acc' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f21]; rw [decMag]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed), ("a3", .int acc)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int acc) := rfl
  change evalBody F env0 _ = _
  have hstop := eb_or (eb_ge ha1 ha2) (eb_ge ha1 (eb_len ha0))
  by_cases hlt : p < ed ∧ p < s.length
  · simp only [hlt, and_self, ↓reduceDIte]
    have hf : (decide (ed ≤ p) || decide (s.length ≤ p)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hstop; apply eb_ite_false hstop
    have hidx := eb_idx_get ha0 ha1 hlt.2
    have h22 := eb_ext_g "f22" (by decide) (by decide) (by decide) rfl (el_cons hidx el_nil) (by simp only [g_f22, onNat_nat]; rfl)
    by_cases hbad : decDigit (s[p]'hlt.2) ≥ 10
    · simp only [hbad, ↓reduceIte]
      exact eb_ite_true (by simpa [hbad] using eb_ge h22 (eb_num 10)) (eb_num B126)
    · simp only [hbad, ↓reduceIte]
      apply eb_ite_false (by simpa [hbad] using eb_ge h22 (eb_num 10))
      have he3 := eb_add (eb_mul (eb_num 10) ha3) h22
      by_cases hov : 10 * acc + decDigit (s[p]'hlt.2) ≥ B126
      · simp only [hov, ↓reduceIte]
        exact eb_ite_true (by simpa [hov] using eb_ge he3 (eb_num B126)) (eb_num B126)
      · simp only [hov, ↓reduceIte]
        apply eb_ite_false (by simpa [hov] using eb_ge he3 (eb_num B126))
        exact eb_ext_self "f21" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 (el_cons he3 el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha3
termination_by ed - p

theorem vc_f21 {ds : List Def} (sh : Shape ds) : ValidCall ds "f21" :=
  mk_vcBNNN (gf := g_f21) rfl (by sp4) fun s p ed acc _ _ hargs => f21_gives sh s p ed acc hargs

theorem vc_f20 {ds : List Def} (sh : Shape ds) : ValidCall ds "f20" :=
  mk_vcBNN (gf := g_f20) rfl (by sp3) fun s p ed env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f20 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f21"]
    apply evalBody_sound (only_ok (names := ["f21"]) fun f hf => by simp at hf; subst hf; exact vc_f21 sh)
    dsimp only [def_f20, parseNat126]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
    change evalBody F env0 _ = _
    have hbad := eb_or (eb_ge ha1 ha2) (eb_gt ha2 (eb_len ha0))
    by_cases h0 : p ≥ ed ∨ ed > s.length
    · simp only [h0, ↓reduceIte]
      rw [or_decide_true h0] at hbad; exact eb_ite_true hbad (eb_num B126)
    · simp only [h0, ↓reduceIte]
      rw [or_decide_false h0] at hbad; apply eb_ite_false hbad
      exact eb_g "f21" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_num 0) el_nil))))
        (by simp only [g_f21, onBytes_bytes, onNat_nat])

private theorem f19_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce k : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int k] →
      Value ds env (.call "f19" args) (.int (sFieldScan s p ce k)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f19 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun k' =>
        if h : ce' - p' < ce - p then some (.int (sFieldScan s' p' ce' k')) else none
    | _ => none
  let F := ext (only ["f17", "f18", "f20"]) "f19" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f17 sh
    · exact vc_f18 sh
    · exact vc_f20 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨k', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f19_gives sh s' p' ce' k' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f19]; rw [sFieldScan]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int k)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int k) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
  have h1 := eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0))
  by_cases hq : skipSp s p ce < p ∨ skipSp s p ce ≥ ce ∨ skipSp s p ce ≥ s.length
  · simp only [hq, ↓reduceDIte]
    have ht : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at h1; exact eb_ite_true h1 (eb_num B126)
  · simp only [hq, ↓reduceDIte]
    have hf : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at h1; apply eb_ite_false h1
    have he1 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num B126)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        apply eb_ite_true (by simpa [hk] using eb_eq ha3 (eb_num 0))
        exact eb_ext_g "f20" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f20, onBytes_bytes, onNat_nat])
      · simp only [hk, ↓reduceIte]
        apply eb_ite_false (by simpa [hk] using eb_eq ha3 (eb_num 0))
        exact eb_ext_self "f19" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_sub ha3 (eb_num 1) (by omega)) el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f19 {ds : List Def} (sh : Shape ds) : ValidCall ds "f19" :=
  mk_vcBNNN (gf := g_f19) rfl (by sp4) fun s p ce k _ _ hargs => f19_gives sh s p ce k hargs

theorem vc_f16 {ds : List Def} (sh : Shape ds) : ValidCall ds "f16" :=
  mk_vcBNNN (gf := g_f16) rfl (by sp4) fun s p ce k env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f16 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f17", "f18", "f19"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f17 sh
      · exact vc_f18 sh
      · exact vc_f19 sh
    apply evalBody_sound hF
    dsimp only [def_f16, sLineField]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int k)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int k) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f18" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
    have h1 := eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0))
    by_cases hq : skipSp s p ce < p ∨ skipSp s p ce ≥ ce ∨ skipSp s p ce ≥ s.length
    · simp only [hq, ↓reduceIte]
      have ht : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at h1; exact eb_ite_true h1 (eb_num B126)
    · simp only [hq, ↓reduceIte]
      have hf : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at h1; apply eb_ite_false h1
      have he1 := eb_g "f17" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 115))
      by_cases hs : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 115
      · simp only [hs, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hs] using htag)
        exact eb_g "f19" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons ha3 el_nil)))) (by simp only [g_f19, onBytes_bytes, onNat_nat, hs.1])
      · simp only [hs, ↓reduceIte]
        rw [and_decide_false hs] at htag; exact eb_ite_false htag (eb_num B126)

private theorem f25_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p] →
      Value ds env (.call "f25" args) (.int (lfAt s p)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f25 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1] => onBytes v0 fun s' => onNat v1 fun p' =>
        if h : s'.length - p' < s.length - p then some (.int (lfAt s' p')) else none
    | _ => none
  let F := ext emptyOracle "f25" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      split at hg2
      · rename_i hlt; injection hg2 with hv; subst hv; exact f25_gives sh s' p' ha'
      · contradiction
    | [] | [_] | _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f25]; rw [lfAt]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  change evalBody F env0 _ = _
  by_cases hlt : p < s.length
  · simp only [hlt, ↓reduceDIte]
    apply eb_ite_false (by simpa [show ¬(s.length ≤ p) by omega] using eb_ge ha1 (eb_len ha0))
    have hidx := eb_idx_get ha0 ha1 hlt
    by_cases hlf : s[p]'hlt = 10
    · simp only [hlf, ↓reduceIte]
      exact eb_ite_true (by simpa [hlf] using eb_eq hidx (eb_num 10)) ha1
    · simp only [hlf, ↓reduceIte]
      apply eb_ite_false (by simpa [hlf] using eb_eq hidx (eb_num 10))
      exact eb_ext_self "f25" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) el_nil))
        (by simp only [g, onBytes_bytes, onNat_nat, show s.length - (p + 1) < s.length - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    exact eb_ite_true (by simpa [show s.length ≤ p by omega] using eb_ge ha1 (eb_len ha0)) (eb_len ha0)
termination_by s.length - p

theorem vc_f25 {ds : List Def} (sh : Shape ds) : ValidCall ds "f25" :=
  mk_vcBN (gf := g_f25) rfl (by sp2) fun s p _ _ hargs => f25_gives sh s p hargs

theorem vc_f24 {ds : List Def} (sh : Shape ds) : ValidCall ds "f24" :=
  mk_vcBN (gf := g_f24) rfl (by sp2) fun s p env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f24 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f25"]
    apply evalBody_sound (only_ok (names := ["f25"]) fun f hf => by simp at hf; subst hf; exact vc_f25 sh)
    dsimp only [def_f24, lineNext]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
    by_cases hlt : lfAt s p < s.length
    · simp only [hlt, ↓reduceIte]
      exact eb_ite_true (by simpa [hlt] using eb_lt he0 (eb_len ha0)) (eb_add he0 (eb_num 1))
    · simp only [hlt, ↓reduceIte]
      exact eb_ite_false (by simpa [hlt] using eb_lt he0 (eb_len ha0)) (eb_len ha0)

theorem vc_f26 {ds : List Def} (sh : Shape ds) : ValidCall ds "f26" :=
  mk_vcBN (gf := g_f26) rfl (by sp2) fun s p env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f26 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f25"]
    apply evalBody_sound (only_ok (names := ["f25"]) fun f hf => by simp at hf; subst hf; exact vc_f25 sh)
    dsimp only [def_f26, lineCend]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
    have hc1 := eb_and (eb_lt he0 (eb_len ha0)) (eb_gt he0 ha1)
    by_cases h12 : lfAt s p < s.length ∧ lfAt s p > p
    · have he1 := eb_sub he0 (eb_num 1) (by omega)
      have hidx := eb_idx ha0 he1 (by omega)
      have hc := eb_and_true (by simpa [h12] using hc1) (eb_eq hidx (eb_num 13))
      by_cases hcr : byteAt s (lfAt s p - 1) = 13
      · simp only [h12, hcr, and_self, ↓reduceIte]
        exact eb_ite_true (by simpa [hcr] using hc) he1
      · simp only [h12, hcr, and_false, ↓reduceIte]
        exact eb_ite_false (by simpa [hcr] using hc) he0
    · have hnot : ¬(lfAt s p < s.length ∧ lfAt s p > p ∧ byteAt s (lfAt s p - 1) = 13) := fun q => h12 ⟨q.1, q.2.1⟩
      simp only [hnot, ↓reduceIte]
      rw [and_decide_false h12] at hc1
      exact eb_ite_false (eb_and_false hc1) he0

private theorem f23_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p k : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int k] →
      Value ds env (.call "f23" args) (.int (nthNbLine s p k)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f23 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun k' =>
        if h : s'.length - p' < s.length - p then some (.int (nthNbLine s' p' k')) else none
    | _ => none
  let F := ext (only ["f18", "f24", "f26"]) "f23" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f18 sh
    · exact vc_f24 sh
    · exact vc_f26 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨k', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f23_gives sh s' p' k' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f23]; rw [nthNbLine]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int k)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int k) := rfl
  change evalBody F env0 _ = _
  by_cases hp : p ≥ s.length
  · simp only [hp, ↓reduceDIte]
    exact eb_ite_true (by simpa [hp] using eb_ge ha1 (eb_len ha0)) (eb_len ha0)
  · simp only [hp, ↓reduceDIte]
    apply eb_ite_false (by simpa [hp] using eb_ge ha1 (eb_len ha0))
    have he0 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have he1 := eb_ext_g "f26" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
    have hbd := eb_or (eb_or (eb_or (eb_le he0 ha1) (eb_gt he0 (eb_len ha0))) (eb_lt he1 ha1)) (eb_gt he1 he0)
    by_cases h2 : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > lineNext s p
    · simp only [h2, ↓reduceDIte]
      have ht : (((decide (lineNext s p ≤ p) || decide (s.length < lineNext s p)) || decide (lineCend s p < p)) || decide (lineNext s p < lineCend s p)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbd; exact eb_ite_true hbd (eb_len ha0)
    · simp only [h2, ↓reduceDIte]
      have hf : (((decide (lineNext s p ≤ p) || decide (s.length < lineNext s p)) || decide (lineCend s p < p)) || decide (lineNext s p < lineCend s p)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbd; apply eb_ite_false hbd
      have he2 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons he1 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
      have hbl := eb_or (eb_lt he2 ha1) (eb_ge he2 he1)
      by_cases hq : skipSp s p (lineCend s p) < p ∨ skipSp s p (lineCend s p) ≥ lineCend s p
      · simp only [hq, ↓reduceIte]
        rw [or_decide_true hq] at hbl; apply eb_ite_true hbl
        exact eb_ext_self "f23" (by decide) (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil)))
          (by simp only [g, onBytes_bytes, onNat_nat, show s.length - lineNext s p < s.length - p by omega, ↓reduceDIte])
      · simp only [hq, ↓reduceIte]
        rw [or_decide_false hq] at hbl; apply eb_ite_false hbl
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]
          exact eb_ite_true (by simpa [hk] using eb_eq ha2 (eb_num 0)) ha1
        · simp only [hk, ↓reduceIte]
          apply eb_ite_false (by simpa [hk] using eb_eq ha2 (eb_num 0))
          exact eb_ext_self "f23" (by decide) (el_cons ha0 (el_cons he0 (el_cons (eb_sub ha2 (eb_num 1) (by omega)) el_nil)))
            (by simp only [g, onBytes_bytes, onNat_nat, show s.length - lineNext s p < s.length - p by omega, ↓reduceDIte])
termination_by s.length - p

theorem vc_f23 {ds : List Def} (sh : Shape ds) : ValidCall ds "f23" :=
  mk_vcBNN (gf := g_f23) rfl (by sp3) fun s p k _ _ hargs => f23_gives sh s p k hargs

theorem vc_f32 {ds : List Def} (sh : Shape ds) : ValidCall ds "f32" :=
  mk_vc1N (gf := g_f32) rfl (by sp1) fun ch env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f32 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f32, hexDigitVal]
    let env0 : List (String × Val) := [("a0", .int ch)]
    have ha0 : evalBody emptyOracle env0 (v "a0") = some (.int ch) := rfl
    change evalBody emptyOracle env0 _ = _
    have hc1 := eb_and (eb_ge ha0 (eb_num 48)) (eb_le ha0 (eb_num 57))
    by_cases h1 : 48 ≤ ch ∧ ch ≤ 57
    · simp only [h1, and_self, ↓reduceIte]
      exact eb_ite_true (by simpa [h1] using hc1) (eb_sub ha0 (eb_num 48) h1.1)
    · simp only [h1, ↓reduceIte]
      rw [and_decide_false h1] at hc1; apply eb_ite_false hc1
      have hc2 := eb_and (eb_ge ha0 (eb_num 65)) (eb_le ha0 (eb_num 70))
      by_cases h2 : 65 ≤ ch ∧ ch ≤ 70
      · simp only [h2, and_self, ↓reduceIte]
        exact eb_ite_true (by simpa [h2] using hc2) (eb_sub ha0 (eb_num 55) (by omega))
      · simp only [h2, ↓reduceIte]
        rw [and_decide_false h2] at hc2; apply eb_ite_false hc2
        have hc3 := eb_and (eb_ge ha0 (eb_num 97)) (eb_le ha0 (eb_num 102))
        by_cases h3 : 97 ≤ ch ∧ ch ≤ 102
        · simp only [h3, and_self, ↓reduceIte]
          exact eb_ite_true (by simpa [h3] using hc3) (eb_sub ha0 (eb_num 87) (by omega))
        · simp only [h3, ↓reduceIte]
          rw [and_decide_false h3] at hc3; exact eb_ite_false hc3 (eb_num 16)

private theorem f31_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed acc : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed, .int acc] →
      Value ds env (.call "f31" args) (.int (hexMag s p ed acc)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f31 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' => onNat v3 fun acc' =>
        if h : ed' - p' < ed - p then some (.int (hexMag s' p' ed' acc')) else none
    | _ => none
  let F := ext (only ["f32"]) "f31" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by simp at hf; subst hf; exact vc_f32 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨acc', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f31_gives sh s' p' ed' acc' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f31]; rw [hexMag]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed), ("a3", .int acc)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int acc) := rfl
  change evalBody F env0 _ = _
  have hstop := eb_or (eb_ge ha1 ha2) (eb_ge ha1 (eb_len ha0))
  by_cases hlt : p < ed ∧ p < s.length
  · simp only [hlt, and_self, ↓reduceDIte]
    have hf : (decide (ed ≤ p) || decide (s.length ≤ p)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hstop; apply eb_ite_false hstop
    have hidx := eb_idx_get ha0 ha1 hlt.2
    have h32 := eb_ext_g "f32" (by decide) (by decide) (by decide) rfl (el_cons hidx el_nil) (by simp only [g_f32, onNat_nat]; rfl)
    by_cases hbad : hexDigitVal (s[p]'hlt.2) ≥ 16
    · simp only [hbad, ↓reduceIte]
      exact eb_ite_true (by simpa [hbad] using eb_ge h32 (eb_num 16)) (eb_num B126)
    · simp only [hbad, ↓reduceIte]
      apply eb_ite_false (by simpa [hbad] using eb_ge h32 (eb_num 16))
      have he3 := eb_add (eb_mul (eb_num 16) ha3) h32
      by_cases hov : 16 * acc + hexDigitVal (s[p]'hlt.2) ≥ B126
      · simp only [hov, ↓reduceIte]
        exact eb_ite_true (by simpa [hov] using eb_ge he3 (eb_num B126)) (eb_num B126)
      · simp only [hov, ↓reduceIte]
        apply eb_ite_false (by simpa [hov] using eb_ge he3 (eb_num B126))
        exact eb_ext_self "f31" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 (el_cons he3 el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha3
termination_by ed - p

theorem vc_f31 {ds : List Def} (sh : Shape ds) : ValidCall ds "f31" :=
  mk_vcBNNN (gf := g_f31) rfl (by sp4) fun s p ed acc _ _ hargs => f31_gives sh s p ed acc hargs

theorem vc_f30 {ds : List Def} (sh : Shape ds) : ValidCall ds "f30" :=
  mk_vcBNN (gf := g_f30) rfl (by sp3) fun s p ed env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f30 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f21", "f31"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl
      · exact vc_f21 sh
      · exact vc_f31 sh
    apply evalBody_sound hF
    dsimp only [def_f30, parseRmag]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
    change evalBody F env0 _ = _
    have hbad := eb_or (eb_ge ha1 ha2) (eb_gt ha2 (eb_len ha0))
    by_cases h0 : p ≥ ed ∨ ed > s.length
    · simp only [h0, ↓reduceIte]
      rw [or_decide_true h0] at hbad; exact eb_ite_true hbad (eb_num B126)
    · simp only [h0, ↓reduceIte]
      rw [or_decide_false h0] at hbad; apply eb_ite_false hbad
      have he0 := eb_add ha1 (eb_num 2)
      by_cases hlen : p + 2 < ed
      · have h0b := eb_idx ha0 ha1 (by omega)
        have h1b := eb_idx ha0 (eb_add ha1 (eb_num 1)) (by omega)
        have hc := eb_and (eb_and (eb_lt he0 ha2) (eb_eq h0b (eb_num 48))) (eb_eq h1b (eb_num 120))
        by_cases hpx : byteAt s p = 48 ∧ byteAt s (p + 1) = 120
        · simp only [hlen, hpx, and_self, ↓reduceIte]
          apply eb_ite_true (by simpa [hlen, hpx] using hc)
          exact eb_g "f31" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f31, onBytes_bytes, onNat_nat])
        · have hnot : ¬(p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120) := fun q => hpx q.2
          simp only [hnot, ↓reduceIte]
          have hcf : ((decide (p + 2 < ed) && decide (byteAt s p = 48)) && decide (byteAt s (p + 1) = 120)) = false := by
            rw [decide_eq_true hlen, Bool.true_and]; exact and_decide_false hpx
          rw [hcf] at hc; apply eb_ite_false hc
          exact eb_g "f21" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f21, onBytes_bytes, onNat_nat])
      · have hnot : ¬(p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120) := fun q => hlen q.1
        simp only [hnot, ↓reduceIte]
        apply eb_ite_false (eb_and_false (eb_and_false (by simpa [hlen] using eb_lt he0 ha2)))
        exact eb_g "f21" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f21, onBytes_bytes, onNat_nat])

theorem vc_f29 {ds : List Def} (sh : Shape ds) : ValidCall ds "f29" :=
  mk_vcBNN (gf := g_f29) rfl (by sp3) fun s p ed env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f29 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f30"]
    apply evalBody_sound (only_ok (names := ["f30"]) fun f hf => by simp at hf; subst hf; exact vc_f30 sh)
    dsimp only [def_f29, parseS126]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
    change evalBody F env0 _ = _
    have hbad := eb_or (eb_ge ha1 ha2) (eb_gt ha2 (eb_len ha0))
    by_cases h0 : p ≥ ed ∨ ed > s.length
    · simp only [h0, ↓reduceIte]
      rw [or_decide_true h0] at hbad; exact eb_ite_true hbad (eb_num 0)
    · simp only [h0, ↓reduceIte]
      rw [or_decide_false h0] at hbad; apply eb_ite_false hbad
      have hidx := eb_idx ha0 ha1 (by omega)
      by_cases hneg : byteAt s p = 45
      · simp only [hneg, ↓reduceIte]
        apply eb_ite_true (by simpa [hneg] using eb_eq hidx (eb_num 45))
        have he2 := eb_g "f30" (by decide) (by decide) rfl (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil))) (by simp only [g_f30, onBytes_bytes, onNat_nat]; rfl)
        by_cases hm : parseRmag s (p + 1) ed ≥ B126
        · simp only [hm, ↓reduceIte]
          exact eb_ite_true (by simpa [hm] using eb_ge he2 (eb_num B126)) (eb_num 0)
        · simp only [hm, ↓reduceIte]
          apply eb_ite_false (by simpa [hm] using eb_ge he2 (eb_num B126))
          exact eb_sub (eb_num B126) he2 (by omega)
      · simp only [hneg, ↓reduceIte]
        apply eb_ite_false (by simpa [hneg] using eb_eq hidx (eb_num 45))
        have he1 := eb_g "f30" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f30, onBytes_bytes, onNat_nat]; rfl)
        by_cases hm : parseRmag s p ed ≥ B126
        · simp only [hm, ↓reduceIte]
          exact eb_ite_true (by simpa [hm] using eb_ge he1 (eb_num B126)) (eb_num 0)
        · simp only [hm, ↓reduceIte]
          apply eb_ite_false (by simpa [hm] using eb_ge he1 (eb_num B126))
          exact eb_add (eb_num B126) he1

private theorem f28_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce col : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int col] →
      Value ds env (.call "f28" args) (.int (rFieldScan s p ce col)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f28 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun c' =>
        if h : ce' - p' < ce - p then some (.int (rFieldScan s' p' ce' c')) else none
    | _ => none
  let F := ext (only ["f17", "f18", "f29"]) "f28" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f17 sh
    · exact vc_f18 sh
    · exact vc_f29 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨c', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f28_gives sh s' p' ce' c' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f28]; rw [rFieldScan]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int col)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int col) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
  have h1 := eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0))
  by_cases hq : skipSp s p ce < p ∨ skipSp s p ce ≥ ce ∨ skipSp s p ce ≥ s.length
  · simp only [hq, ↓reduceDIte]
    have ht : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at h1; exact eb_ite_true h1 (eb_num B126)
  · simp only [hq, ↓reduceDIte]
    have hf : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at h1; apply eb_ite_false h1
    have he1 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num 0)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      by_cases hc : col = 0
      · simp only [hc, ↓reduceIte]
        apply eb_ite_true (by simpa [hc] using eb_eq ha3 (eb_num 0))
        exact eb_ext_g "f29" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f29, onBytes_bytes, onNat_nat])
      · simp only [hc, ↓reduceIte]
        apply eb_ite_false (by simpa [hc] using eb_eq ha3 (eb_num 0))
        exact eb_ext_self "f28" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_sub ha3 (eb_num 1) (by omega)) el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f28 {ds : List Def} (sh : Shape ds) : ValidCall ds "f28" :=
  mk_vcBNNN (gf := g_f28) rfl (by sp4) fun s p ce col _ _ hargs => f28_gives sh s p ce col hargs

theorem vc_f27 {ds : List Def} (sh : Shape ds) : ValidCall ds "f27" :=
  mk_vcBNNN (gf := g_f27) rfl (by sp4) fun s p ce col env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f27 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f17", "f18", "f28"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f17 sh
      · exact vc_f18 sh
      · exact vc_f28 sh
    apply evalBody_sound hF
    dsimp only [def_f27, rLineCol]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int col)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int col) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f18" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
    have h1 := eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0))
    by_cases hq : skipSp s p ce < p ∨ skipSp s p ce ≥ ce ∨ skipSp s p ce ≥ s.length
    · simp only [hq, ↓reduceIte]
      have ht : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at h1; exact eb_ite_true h1 (eb_num 0)
    · simp only [hq, ↓reduceIte]
      have hf : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at h1; apply eb_ite_false h1
      have he1 := eb_g "f17" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 114))
      by_cases hr : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 114
      · simp only [hr, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hr] using htag)
        exact eb_g "f28" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons ha3 el_nil)))) (by simp only [g_f28, onBytes_bytes, onNat_nat, hr.1])
      · simp only [hr, ↓reduceIte]
        rw [and_decide_false hr] at htag; exact eb_ite_false htag (eb_num 0)

end RefuteBridge
