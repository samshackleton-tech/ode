import ArithExecBridge1

/-!
# Executable contract-equation bridge, Part 2: Token & line parsers (`f23 .. f48`)

Proves `ValidCall ds fn` for the 21 range-bounded token and line-parsing definitions of
`carol_arith_verify.acc` under `ArithExecBridge.Shape ds`.
-/

namespace ArithExecBridge
open Ode RefuteMath RefuteBridge ArithStream

private theorem f24_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed] →
      Value ds env (.call "f24" args) (.int (tokEnd s p ed)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f24 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' =>
        if h : ed' - p' < ed - p then some (.int (tokEnd s' p' ed')) else none
    | _ => none
  let F := ext emptyOracle "f24" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f24_gives sh s' p' ed' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f24]; rw [tokEnd]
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
      exact eb_ext_self "f24" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha2
termination_by ed - p

theorem vc_f24 {ds : List Def} (sh : Shape ds) : ValidCall ds "f24" :=
  mk_vcBNN (gf := g_f24) rfl (by sp3) fun s p ed _ _ hargs => f24_gives sh s p ed hargs

private theorem f25_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed] →
      Value ds env (.call "f25" args) (.int (skipSp s p ed)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f25 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' =>
        if h : ed' - p' < ed - p then some (.int (skipSp s' p' ed')) else none
    | _ => none
  let F := ext emptyOracle "f25" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f25_gives sh s' p' ed' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f25]; rw [skipSp]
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
      exact eb_ext_self "f25" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
    · simp only [hsp, ↓reduceIte]
      exact eb_ite_false (by simpa [hsp] using eb_eq hidx (eb_num 32)) ha1
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha2
termination_by ed - p

theorem vc_f25 {ds : List Def} (sh : Shape ds) : ValidCall ds "f25" :=
  mk_vcBNN (gf := g_f25) rfl (by sp3) fun s p ed _ _ hargs => f25_gives sh s p ed hargs

theorem vc_f29 {ds : List Def} (sh : Shape ds) : ValidCall ds "f29" :=
  mk_vc1N (gf := g_f29) rfl (by sp1) fun ch env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f29 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f29, decDigit]
    let env0 : List (String × Val) := [("a0", .int ch)]
    have ha0 : evalBody emptyOracle env0 (v "a0") = some (.int ch) := rfl
    change evalBody emptyOracle env0 _ = _
    have hc := eb_and (eb_ge ha0 (eb_num 48)) (eb_le ha0 (eb_num 57))
    by_cases hd : 48 ≤ ch ∧ ch ≤ 57
    · simp only [hd, and_self, ↓reduceIte]
      exact eb_ite_true (by simpa [hd] using hc) (eb_sub ha0 (eb_num 48) hd.1)
    · simp only [hd, ↓reduceIte]
      rw [and_decide_false hd] at hc; exact eb_ite_false hc (eb_num 10)

private theorem f28_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed acc : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed, .int acc] →
      Value ds env (.call "f28" args) (.int (decMag s p ed acc)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f28 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' => onNat v3 fun acc' =>
        if h : ed' - p' < ed - p then some (.int (decMag s' p' ed' acc')) else none
    | _ => none
  let F := ext (only ["f29"]) "f28" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by simp at hf; subst hf; exact vc_f29 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨acc', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f28_gives sh s' p' ed' acc' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f28]; rw [decMag]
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
    have h22 := eb_ext_g "f29" (by decide) (by decide) (by decide) rfl (el_cons hidx el_nil) (by simp only [g_f29, onNat_nat]; rfl)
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
        exact eb_ext_self "f28" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 (el_cons he3 el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha3
termination_by ed - p

theorem vc_f28 {ds : List Def} (sh : Shape ds) : ValidCall ds "f28" :=
  mk_vcBNNN (gf := g_f28) rfl (by sp4) fun s p ed acc _ _ hargs => f28_gives sh s p ed acc hargs

theorem vc_f27 {ds : List Def} (sh : Shape ds) : ValidCall ds "f27" :=
  mk_vcBNN (gf := g_f27) rfl (by sp3) fun s p ed env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f27 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f28"]
    apply evalBody_sound (only_ok (names := ["f28"]) fun f hf => by simp at hf; subst hf; exact vc_f28 sh)
    dsimp only [def_f27, parseNat126]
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
      exact eb_g "f28" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_num 0) el_nil))))
        (by simp only [g_f28, onBytes_bytes, onNat_nat])

private theorem f26_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce k : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int k] →
      Value ds env (.call "f26" args) (.int (sFieldScan s p ce k)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f26 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun k' =>
        if h : ce' - p' < ce - p then some (.int (sFieldScan s' p' ce' k')) else none
    | _ => none
  let F := ext (only ["f24", "f25", "f27"]) "f26" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f24 sh
    · exact vc_f25 sh
    · exact vc_f27 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨k', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f26_gives sh s' p' ce' k' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f26]; rw [sFieldScan]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int k)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int k) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num B126)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        apply eb_ite_true (by simpa [hk] using eb_eq ha3 (eb_num 0))
        exact eb_ext_g "f27" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f27, onBytes_bytes, onNat_nat])
      · simp only [hk, ↓reduceIte]
        apply eb_ite_false (by simpa [hk] using eb_eq ha3 (eb_num 0))
        exact eb_ext_self "f26" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_sub ha3 (eb_num 1) (by omega)) el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f26 {ds : List Def} (sh : Shape ds) : ValidCall ds "f26" :=
  mk_vcBNNN (gf := g_f26) rfl (by sp4) fun s p ce k _ _ hargs => f26_gives sh s p ce k hargs

theorem vc_f23 {ds : List Def} (sh : Shape ds) : ValidCall ds "f23" :=
  mk_vcBNNN (gf := g_f23) rfl (by sp4) fun s p ce k env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f23 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f24", "f25", "f26"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f24 sh
      · exact vc_f25 sh
      · exact vc_f26 sh
    apply evalBody_sound hF
    dsimp only [def_f23, sLineField]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int k)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int k) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
      have he1 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 115))
      by_cases hs : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 115
      · simp only [hs, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hs] using htag)
        exact eb_g "f26" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons ha3 el_nil)))) (by simp only [g_f26, onBytes_bytes, onNat_nat, hs.1])
      · simp only [hs, ↓reduceIte]
        rw [and_decide_false hs] at htag; exact eb_ite_false htag (eb_num B126)


theorem vc_f36 {ds : List Def} (sh : Shape ds) : ValidCall ds "f36" :=
  mk_vc1N (gf := g_f36) rfl (by sp1) fun ch env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f36 (by simp [expectedDefs])) rfl hargs _).mpr
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f36, hexDigitVal]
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

private theorem f35_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed acc : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed, .int acc] →
      Value ds env (.call "f35" args) (.int (hexMag s p ed acc)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f35 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' => onNat v3 fun acc' =>
        if h : ed' - p' < ed - p then some (.int (hexMag s' p' ed' acc')) else none
    | _ => none
  let F := ext (only ["f36"]) "f35" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by simp at hf; subst hf; exact vc_f36 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨acc', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f35_gives sh s' p' ed' acc' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f35]; rw [hexMag]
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
    have h32 := eb_ext_g "f36" (by decide) (by decide) (by decide) rfl (el_cons hidx el_nil) (by simp only [g_f36, onNat_nat]; rfl)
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
        exact eb_ext_self "f35" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 (el_cons he3 el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ed - (p + 1) < ed - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ed ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop ha3
termination_by ed - p

theorem vc_f35 {ds : List Def} (sh : Shape ds) : ValidCall ds "f35" :=
  mk_vcBNNN (gf := g_f35) rfl (by sp4) fun s p ed acc _ _ hargs => f35_gives sh s p ed acc hargs

theorem vc_f34 {ds : List Def} (sh : Shape ds) : ValidCall ds "f34" :=
  mk_vcBNN (gf := g_f34) rfl (by sp3) fun s p ed env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f34 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f28", "f35"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl
      · exact vc_f28 sh
      · exact vc_f35 sh
    apply evalBody_sound hF
    dsimp only [def_f34, parseRmag]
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
          exact eb_g "f35" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f35, onBytes_bytes, onNat_nat])
        · have hnot : ¬(p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120) := fun q => hpx q.2
          simp only [hnot, ↓reduceIte]
          have hcf : ((decide (p + 2 < ed) && decide (byteAt s p = 48)) && decide (byteAt s (p + 1) = 120)) = false := by
            rw [decide_eq_true hlen, Bool.true_and]; exact and_decide_false hpx
          rw [hcf] at hc; apply eb_ite_false hc
          exact eb_g "f28" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f28, onBytes_bytes, onNat_nat])
      · have hnot : ¬(p + 2 < ed ∧ byteAt s p = 48 ∧ byteAt s (p + 1) = 120) := fun q => hlen q.1
        simp only [hnot, ↓reduceIte]
        apply eb_ite_false (eb_and_false (eb_and_false (by simpa [hlen] using eb_lt he0 ha2)))
        exact eb_g "f28" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f28, onBytes_bytes, onNat_nat])

theorem vc_f33 {ds : List Def} (sh : Shape ds) : ValidCall ds "f33" :=
  mk_vcBNN (gf := g_f33) rfl (by sp3) fun s p ed env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f33 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f34"]
    apply evalBody_sound (only_ok (names := ["f34"]) fun f hf => by simp at hf; subst hf; exact vc_f34 sh)
    dsimp only [def_f33, parseS126]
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
        have he2 := eb_g "f34" (by decide) (by decide) rfl (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil))) (by simp only [g_f34, onBytes_bytes, onNat_nat]; rfl)
        by_cases hm : parseRmag s (p + 1) ed ≥ B126
        · simp only [hm, ↓reduceIte]
          exact eb_ite_true (by simpa [hm] using eb_ge he2 (eb_num B126)) (eb_num 0)
        · simp only [hm, ↓reduceIte]
          apply eb_ite_false (by simpa [hm] using eb_ge he2 (eb_num B126))
          exact eb_sub (eb_num B126) he2 (by omega)
      · simp only [hneg, ↓reduceIte]
        apply eb_ite_false (by simpa [hneg] using eb_eq hidx (eb_num 45))
        have he1 := eb_g "f34" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f34, onBytes_bytes, onNat_nat]; rfl)
        by_cases hm : parseRmag s p ed ≥ B126
        · simp only [hm, ↓reduceIte]
          exact eb_ite_true (by simpa [hm] using eb_ge he1 (eb_num B126)) (eb_num 0)
        · simp only [hm, ↓reduceIte]
          apply eb_ite_false (by simpa [hm] using eb_ge he1 (eb_num B126))
          exact eb_add (eb_num B126) he1

private theorem f32_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce col : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int col] →
      Value ds env (.call "f32" args) (.int (rFieldScan s p ce col)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f32 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun c' =>
        if h : ce' - p' < ce - p then some (.int (rFieldScan s' p' ce' c')) else none
    | _ => none
  let F := ext (only ["f24", "f25", "f33"]) "f32" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f24 sh
    · exact vc_f25 sh
    · exact vc_f33 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨c', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f32_gives sh s' p' ce' c' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f32]; rw [rFieldScan]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int col)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int col) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num 0)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      by_cases hc : col = 0
      · simp only [hc, ↓reduceIte]
        apply eb_ite_true (by simpa [hc] using eb_eq ha3 (eb_num 0))
        exact eb_ext_g "f33" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f33, onBytes_bytes, onNat_nat])
      · simp only [hc, ↓reduceIte]
        apply eb_ite_false (by simpa [hc] using eb_eq ha3 (eb_num 0))
        exact eb_ext_self "f32" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_sub ha3 (eb_num 1) (by omega)) el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f32 {ds : List Def} (sh : Shape ds) : ValidCall ds "f32" :=
  mk_vcBNNN (gf := g_f32) rfl (by sp4) fun s p ce col _ _ hargs => f32_gives sh s p ce col hargs

theorem vc_f31 {ds : List Def} (sh : Shape ds) : ValidCall ds "f31" :=
  mk_vcBNNN (gf := g_f31) rfl (by sp4) fun s p ce col env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f31 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f24", "f25", "f32"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f24 sh
      · exact vc_f25 sh
      · exact vc_f32 sh
    apply evalBody_sound hF
    dsimp only [def_f31, rLineCol]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int col)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int col) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
      have he1 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 114))
      by_cases hr : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 114
      · simp only [hr, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hr] using htag)
        exact eb_g "f32" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons ha3 el_nil)))) (by simp only [g_f32, onBytes_bytes, onNat_nat, hr.1])
      · simp only [hr, ↓reduceIte]
        rw [and_decide_false hr] at htag; exact eb_ite_false htag (eb_num 0)

theorem vc_f40 {ds : List Def} (sh : Shape ds) : ValidCall ds "f40" :=
  mk_vcBNN (gf := g_f40) rfl (by sp3) fun s p ce env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f40 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f24", "f25"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl
      · exact vc_f24 sh
      · exact vc_f25 sh
    apply evalBody_sound hF
    dsimp only [def_f40, qLineValid]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
      have he1 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 113))
      by_cases hqt : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 113
      · simp only [hqt, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hqt] using htag)
        have htail := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat, hqt.1]; rfl)
        by_cases htr : skipSp s (skipSp s p ce + 1) ce ≥ ce
        · simp only [htr, ↓reduceIte]
          exact eb_ite_true (by simpa [htr] using eb_ge htail ha2) (eb_num 1)
        · simp only [htr, ↓reduceIte]
          exact eb_ite_false (by simpa [htr] using eb_ge htail ha2) (eb_num 0)
      · simp only [hqt, ↓reduceIte]
        rw [and_decide_false hqt] at htag; exact eb_ite_false htag (eb_num 0)

private theorem f42_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce seen : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int seen] →
      Value ds env (.call "f42" args) (.int (sFieldsCount s p ce seen)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f42 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun seen' =>
        if h : ce' - p' < ce - p then some (.int (sFieldsCount s' p' ce' seen')) else none
    | _ => none
  let F := ext (only ["f24", "f25", "f27"]) "f42" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f24 sh
    · exact vc_f25 sh
    · exact vc_f27 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨seen', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f42_gives sh s' p' ce' seen' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f42]; rw [sFieldsCount]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int seen)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int seen) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
  have h1 := eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0))
  by_cases hq : skipSp s p ce < p ∨ skipSp s p ce ≥ ce ∨ skipSp s p ce ≥ s.length
  · simp only [hq, ↓reduceDIte]
    have ht : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at h1; exact eb_ite_true h1 ha3
  · simp only [hq, ↓reduceDIte]
    have hf : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at h1; apply eb_ite_false h1
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num 0)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      have h20 := eb_ext_g "f27" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f27, onBytes_bytes, onNat_nat]; rfl)
      by_cases hnat : parseNat126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) ≥ B126
      · simp only [hnat, ↓reduceIte]
        exact eb_ite_true (by simpa [hnat] using eb_ge h20 (eb_num B126)) (eb_num 0)
      · simp only [hnat, ↓reduceIte]
        apply eb_ite_false (by simpa [hnat] using eb_ge h20 (eb_num B126))
        exact eb_ext_self "f42" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_add ha3 (eb_num 1)) el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f42 {ds : List Def} (sh : Shape ds) : ValidCall ds "f42" :=
  mk_vcBNNN (gf := g_f42) rfl (by sp4) fun s p ce seen _ _ hargs => f42_gives sh s p ce seen hargs

theorem vc_f41 {ds : List Def} (sh : Shape ds) : ValidCall ds "f41" :=
  mk_vcBNNN (gf := g_f41) rfl (by sp4) fun s p ce rl env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f41 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f24", "f25", "f26", "f42"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f24 sh
      · exact vc_f25 sh
      · exact vc_f26 sh
      · exact vc_f42 sh
    apply evalBody_sound hF
    dsimp only [def_f41, sLineValid]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int rl)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int rl) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
      have he1 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_or (eb_ne he1 (eb_add he0 (eb_num 1))) (eb_ne hidx (eb_num 115))
      by_cases hnt : tokEnd s (skipSp s p ce) ce ≠ skipSp s p ce + 1 ∨ byteAt s (skipSp s p ce) ≠ 115
      · simp only [hnt, ↓reduceIte]
        rw [or_decide_true hnt] at htag; exact eb_ite_true htag (eb_num 0)
      · simp only [hnt, ↓reduceIte]
        rw [or_decide_false hnt] at htag; apply eb_ite_false htag
        have h38 := eb_g "f42" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f42, onBytes_bytes, onNat_nat]; rfl)
        by_cases hc5 : sFieldsCount s (tokEnd s (skipSp s p ce) ce) ce 0 = 5
        · rw [ite_eq_right_iff.mpr fun h0 => absurd hc5 h0]
          apply eb_ite_false (by simpa [hc5] using eb_ne h38 (eb_num 5))
          have hf0 := eb_g "f26" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
          by_cases h0 : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 0 ≥ rl
          · simp only [h0, ↓reduceIte]; exact eb_ite_true (by simpa [h0] using eb_ge hf0 ha3) (eb_num 0)
          · simp only [h0, ↓reduceIte]; apply eb_ite_false (by simpa [h0] using eb_ge hf0 ha3)
            have hf1 := eb_g "f26" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 1) el_nil)))) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
            by_cases h1' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 1 = 0
            · simp only [h1', ↓reduceIte]; exact eb_ite_true (by simpa [h1'] using eb_eq hf1 (eb_num 0)) (eb_num 0)
            · simp only [h1', ↓reduceIte]; apply eb_ite_false (by simpa [h1'] using eb_eq hf1 (eb_num 0))
              have hf2 := eb_g "f26" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 2) el_nil)))) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
              by_cases h2' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 2 ≥ rl
              · simp only [h2', ↓reduceIte]; exact eb_ite_true (by simpa [h2'] using eb_ge hf2 ha3) (eb_num 0)
              · simp only [h2', ↓reduceIte]; apply eb_ite_false (by simpa [h2'] using eb_ge hf2 ha3)
                have hf3 := eb_g "f26" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 3) el_nil)))) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
                by_cases h3' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 3 = 0
                · simp only [h3', ↓reduceIte]; exact eb_ite_true (by simpa [h3'] using eb_eq hf3 (eb_num 0)) (eb_num 0)
                · simp only [h3', ↓reduceIte]; apply eb_ite_false (by simpa [h3'] using eb_eq hf3 (eb_num 0))
                  have hf4 := eb_g "f26" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 4) el_nil)))) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
                  by_cases h4' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 4 = 0
                  · simp only [h4', ↓reduceIte]; exact eb_ite_true (by simpa [h4'] using eb_eq hf4 (eb_num 0)) (eb_num 0)
                  · simp only [h4', ↓reduceIte]; exact eb_ite_false (by simpa [h4'] using eb_eq hf4 (eb_num 0)) (eb_num 1)
        · rw [ite_eq_left_iff.mpr fun h0 => absurd hc5 h0]
          exact eb_ite_true (by simpa [hc5] using eb_ne h38 (eb_num 5)) (eb_num 0)

private theorem f44_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce seen lz : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int seen, .int lz] →
      Value ds env (.call "f44" args) (.int (rFieldsCount s p ce seen lz)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f44 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun seen' => onNat v4 fun lz' =>
        if h : ce' - p' < ce - p then some (.int (rFieldsCount s' p' ce' seen' lz')) else none
    | _ => none
  let F := ext (only ["f24", "f25", "f33"]) "f44" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f24 sh
    · exact vc_f25 sh
    · exact vc_f33 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨seen', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨lz', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f44_gives sh s' p' ce' seen' lz' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f44]; rw [rFieldsCount]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int seen), ("a4", .int lz)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int seen) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int lz) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
  have h1 := eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0))
  by_cases hq : skipSp s p ce < p ∨ skipSp s p ce ≥ ce ∨ skipSp s p ce ≥ s.length
  · simp only [hq, ↓reduceDIte]
    have ht : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at h1; apply eb_ite_true h1
    by_cases hs0 : seen = 0
    · simp only [hs0, ↓reduceIte]
      exact eb_ite_true (by simpa [hs0] using eb_eq ha3 (eb_num 0)) (eb_num 0)
    · simp only [hs0, ↓reduceIte]
      apply eb_ite_false (by simpa [hs0] using eb_eq ha3 (eb_num 0))
      have htz := eb_and (eb_ge ha3 (eb_num 2)) (eb_eq ha4 (eb_num 1))
      by_cases htr : seen ≥ 2 ∧ lz = 1
      · simp only [htr, and_self, ↓reduceIte]
        exact eb_ite_true (by simpa [htr] using htz) (eb_num 0)
      · simp only [htr, ↓reduceIte]
        rw [and_decide_false htr] at htz; exact eb_ite_false htz ha3
  · simp only [hq, ↓reduceDIte]
    have hf : ((decide (skipSp s p ce < p) || decide (ce ≤ skipSp s p ce)) || decide (s.length ≤ skipSp s p ce)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at h1; apply eb_ite_false h1
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num 0)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      have he2 := eb_ext_g "f33" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f33, onBytes_bytes, onNat_nat]; rfl)
      by_cases hv0 : parseS126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) = 0
      · simp only [hv0, ↓reduceIte]
        exact eb_ite_true (by simpa [hv0] using eb_eq he2 (eb_num 0)) (eb_num 0)
      · simp only [hv0, ↓reduceIte]
        apply eb_ite_false (by simpa [hv0] using eb_eq he2 (eb_num 0))
        have hlz : evalBody F env0 (ite_ (b "==" (c "f33" [v "a0", c "f25" [v "a0", v "a1", v "a2"], c "f24" [v "a0", c "f25" [v "a0", v "a1", v "a2"], v "a2"]]) (n B126)) (n 1) (n 0)) =
            some (.int (((if parseS126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) = B126 then 1 else 0) : Nat) : Int)) := by
          by_cases hzb : parseS126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) = B126
          · simp only [hzb, ↓reduceIte]; exact eb_ite_true (by simpa [hzb] using eb_eq he2 (eb_num B126)) (eb_num 1)
          · simp only [hzb, ↓reduceIte]; exact eb_ite_false (by simpa [hzb] using eb_eq he2 (eb_num B126)) (eb_num 0)
        exact eb_ext_self "f44" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_add ha3 (eb_num 1)) (el_cons hlz el_nil)))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f44 {ds : List Def} (sh : Shape ds) : ValidCall ds "f44" :=
  mk_vcBNNNN (gf := g_f44) rfl (by sp5) fun s p ce seen lz _ _ hargs => f44_gives sh s p ce seen lz hargs

theorem vc_f43 {ds : List Def} (sh : Shape ds) : ValidCall ds "f43" :=
  mk_vcBNN (gf := g_f43) rfl (by sp3) fun s p ce env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f43 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f24", "f25", "f44"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f24 sh
      · exact vc_f25 sh
      · exact vc_f44 sh
    apply evalBody_sound hF
    dsimp only [def_f43, rLineCols]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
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
      have he1 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have hidx := eb_idx ha0 he0 (by omega)
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 114))
      by_cases hr : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 114
      · simp only [hr, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hr] using htag)
        exact eb_g "f44" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 0) (el_cons (eb_num 0) el_nil))))) (by simp only [g_f44, onBytes_bytes, onNat_nat, hr.1])
      · simp only [hr, ↓reduceIte]
        rw [and_decide_false hr] at htag; exact eb_ite_false htag (eb_num 0)

/-! ## Row equality, premise lookup, ASCII check (`f47, f46, f41, f48`) -/

private theorem f47_gives {ds : List Def} (sh : Shape ds) (a : List Nat) (pa ca : Nat) (b : List Nat) (pb cb : Nat) :
    ∀ {env args}, Values ds env args [.bytes a, .int pa, .int ca, .bytes b, .int pb, .int cb] →
      Value ds env (.call "f47" args) (.int (rFieldsEq a pa ca b pb cb)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f47 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5] => onBytes v0 fun a' => onNat v1 fun pa' => onNat v2 fun ca' =>
        onBytes v3 fun b' => onNat v4 fun pb' => onNat v5 fun cb' =>
          if h : ca' - pa' < ca - pa then some (.int (rFieldsEq a' pa' ca' b' pb' cb')) else none
    | _ => none
  let F := ext (only ["f24", "f25", "f33"]) "f47" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f24 sh
    · exact vc_f25 sh
    · exact vc_f33 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5] =>
      dsimp only [g] at hg
      obtain ⟨a', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨pa', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ca', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨b', rfl, hg4⟩ := onBytes_elim hg3
      obtain ⟨pb', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨cb', rfl, hg6⟩ := onNat_elim hg5
      split at hg6
      · rename_i hlt; injection hg6 with hv; subst hv; exact f47_gives sh a' pa' ca' b' pb' cb' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f47]; rw [rFieldsEq]
  let env0 : List (String × Val) := [("a0", .bytes a), ("a1", .int pa), ("a2", .int ca), ("a3", .bytes b), ("a4", .int pb), ("a5", .int cb)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes a) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pa) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ca) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.bytes b) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int pb) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int cb) := rfl
  change evalBody F env0 _ = _
  have he1 := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
  have he0 := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl (el_cons ha3 (el_cons ha4 (el_cons ha5 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
  have hqa := eb_or (eb_or (eb_lt he1 ha1) (eb_ge he1 ha2)) (eb_ge he1 (eb_len ha0))
  have hqb := eb_or (eb_or (eb_lt he0 ha4) (eb_ge he0 ha5)) (eb_ge he0 (eb_len ha3))
  by_cases h1 : skipSp a pa ca < pa ∨ skipSp a pa ca ≥ ca ∨ skipSp a pa ca ≥ a.length
  · simp only [h1, ↓reduceDIte]
    have ht : ((decide (skipSp a pa ca < pa) || decide (ca ≤ skipSp a pa ca)) || decide (a.length ≤ skipSp a pa ca)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hqa; apply eb_ite_true hqa
    by_cases h2 : skipSp b pb cb < pb ∨ skipSp b pb cb ≥ cb ∨ skipSp b pb cb ≥ b.length
    · simp only [h2, ↓reduceIte]
      have ht2 : ((decide (skipSp b pb cb < pb) || decide (cb ≤ skipSp b pb cb)) || decide (b.length ≤ skipSp b pb cb)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht2] at hqb; exact eb_ite_true hqb (eb_num 1)
    · simp only [h2, ↓reduceIte]
      have hf2 : ((decide (skipSp b pb cb < pb) || decide (cb ≤ skipSp b pb cb)) || decide (b.length ≤ skipSp b pb cb)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf2] at hqb; exact eb_ite_false hqb (eb_num 0)
  · simp only [h1, ↓reduceDIte]
    have hf : ((decide (skipSp a pa ca < pa) || decide (ca ≤ skipSp a pa ca)) || decide (a.length ≤ skipSp a pa ca)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hqa; apply eb_ite_false hqa
    by_cases h2 : skipSp b pb cb < pb ∨ skipSp b pb cb ≥ cb ∨ skipSp b pb cb ≥ b.length
    · simp only [h2, ↓reduceIte]
      have ht2 : ((decide (skipSp b pb cb < pb) || decide (cb ≤ skipSp b pb cb)) || decide (b.length ≤ skipSp b pb cb)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht2] at hqb; exact eb_ite_true hqb (eb_num 0)
    · simp only [h2, ↓reduceIte]
      have hf2 : ((decide (skipSp b pb cb < pb) || decide (cb ≤ skipSp b pb cb)) || decide (b.length ≤ skipSp b pb cb)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf2] at hqb; apply eb_ite_false hqb
      have he4 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have he5 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha3 (el_cons he0 (el_cons ha5 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have htb := eb_or (eb_or (eb_or (eb_le he4 he1) (eb_gt he4 ha2)) (eb_le he5 he0)) (eb_gt he5 ha5)
      by_cases ht : tokEnd a (skipSp a pa ca) ca ≤ skipSp a pa ca ∨ tokEnd a (skipSp a pa ca) ca > ca ∨
                    tokEnd b (skipSp b pb cb) cb ≤ skipSp b pb cb ∨ tokEnd b (skipSp b pb cb) cb > cb
      · simp only [ht, ↓reduceDIte]
        have htt : (((decide (tokEnd a (skipSp a pa ca) ca ≤ skipSp a pa ca) || decide (ca < tokEnd a (skipSp a pa ca) ca)) ||
                     decide (tokEnd b (skipSp b pb cb) cb ≤ skipSp b pb cb)) || decide (cb < tokEnd b (skipSp b pb cb) cb)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [htt] at htb; exact eb_ite_true htb (eb_num 0)
      · simp only [ht, ↓reduceDIte]
        have htf : (((decide (tokEnd a (skipSp a pa ca) ca ≤ skipSp a pa ca) || decide (ca < tokEnd a (skipSp a pa ca) ca)) ||
                     decide (tokEnd b (skipSp b pb cb) cb ≤ skipSp b pb cb)) || decide (cb < tokEnd b (skipSp b pb cb) cb)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [htf] at htb; apply eb_ite_false htb
        have he7 := eb_ext_g "f33" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons he4 el_nil))) (by simp only [g_f33, onBytes_bytes, onNat_nat]; rfl)
        have hv2 := eb_ext_g "f33" (by decide) (by decide) (by decide) rfl (el_cons ha3 (el_cons he0 (el_cons he5 el_nil))) (by simp only [g_f33, onBytes_bytes, onNat_nat]; rfl)
        have hne := eb_or (eb_eq he7 (eb_num 0)) (eb_ne he7 hv2)
        by_cases hbad : parseS126 a (skipSp a pa ca) (tokEnd a (skipSp a pa ca) ca) = 0 ∨
                        parseS126 a (skipSp a pa ca) (tokEnd a (skipSp a pa ca) ca) ≠ parseS126 b (skipSp b pb cb) (tokEnd b (skipSp b pb cb) cb)
        · simp only [hbad, ↓reduceIte]
          rw [or_decide_true hbad] at hne; exact eb_ite_true hne (eb_num 0)
        · simp only [hbad, ↓reduceIte]
          rw [or_decide_false hbad] at hne; apply eb_ite_false hne
          exact eb_ext_self "f47" (by decide) (el_cons ha0 (el_cons he4 (el_cons ha2 (el_cons ha3 (el_cons he5 (el_cons ha5 el_nil))))))
            (by simp only [g, onBytes_bytes, onNat_nat, show ca - tokEnd a (skipSp a pa ca) ca < ca - pa by omega, ↓reduceDIte])
termination_by ca - pa

theorem vc_f47 {ds : List Def} (sh : Shape ds) : ValidCall ds "f47" := by
  intro vs val hs env args hargs
  rw [eb_lookup (show specTable.lookup "f47" = some g_f47 by rfl)] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    dsimp only [g_f47] at hs
    obtain ⟨a, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨pa, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨ca, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨b, rfl, hs4⟩ := onBytes_elim hs3
    obtain ⟨pb, rfl, hs5⟩ := onNat_elim hs4
    obtain ⟨cb, rfl, hs6⟩ := onNat_elim hs5
    injection hs6 with hv; subst hv; exact f47_gives sh a pa ca b pb cb hargs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f47] at hs; contradiction

theorem vc_f46 {ds : List Def} (sh : Shape ds) : ValidCall ds "f46" := by
  intro vs val hs env args hargs
  rw [eb_lookup (show specTable.lookup "f46" = some g_f46 by rfl)] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    dsimp only [g_f46] at hs
    obtain ⟨a, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨pa, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨ca, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨b, rfl, hs4⟩ := onBytes_elim hs3
    obtain ⟨pb, rfl, hs5⟩ := onNat_elim hs4
    obtain ⟨cb, rfl, hs6⟩ := onNat_elim hs5
    injection hs6 with hv; subst hv
    apply (Value.call (by decide) (by decide) (sh.find def_f46 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f24", "f25", "f47"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f24 sh
      · exact vc_f25 sh
      · exact vc_f47 sh
    apply evalBody_sound hF
    dsimp only [def_f46, rLinesEq]
    let env0 : List (String × Val) := [("a0", .bytes a), ("a1", .int pa), ("a2", .int ca), ("a3", .bytes b), ("a4", .int pb), ("a5", .int cb)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes a) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int pa) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ca) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.bytes b) := rfl
    have ha4 : evalBody F env0 (v "a4") = some (.int pb) := rfl
    have ha5 : evalBody F env0 (v "a5") = some (.int cb) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
    have he1 := eb_g "f25" (by decide) (by decide) rfl (el_cons ha3 (el_cons ha4 (el_cons ha5 el_nil))) (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
    have hq := eb_or (eb_or (eb_or (eb_or (eb_or (eb_lt he0 ha1) (eb_ge he0 ha2)) (eb_ge he0 (eb_len ha0)))
                                   (eb_lt he1 ha4)) (eb_ge he1 ha5)) (eb_ge he1 (eb_len ha3))
    by_cases h0 : skipSp a pa ca < pa ∨ skipSp a pa ca ≥ ca ∨ skipSp a pa ca ≥ a.length ∨
                  skipSp b pb cb < pb ∨ skipSp b pb cb ≥ cb ∨ skipSp b pb cb ≥ b.length
    · simp only [h0, ↓reduceIte]
      have ht : (((((decide (skipSp a pa ca < pa) || decide (ca ≤ skipSp a pa ca)) || decide (a.length ≤ skipSp a pa ca)) ||
                   decide (skipSp b pb cb < pb)) || decide (cb ≤ skipSp b pb cb)) || decide (b.length ≤ skipSp b pb cb)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hq; exact eb_ite_true hq (eb_num 0)
    · simp only [h0, ↓reduceIte]
      have hf : (((((decide (skipSp a pa ca < pa) || decide (ca ≤ skipSp a pa ca)) || decide (a.length ≤ skipSp a pa ca)) ||
                   decide (skipSp b pb cb < pb)) || decide (cb ≤ skipSp b pb cb)) || decide (b.length ≤ skipSp b pb cb)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hq; apply eb_ite_false hq
      have he2 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have he3 := eb_g "f24" (by decide) (by decide) rfl (el_cons ha3 (el_cons he1 (el_cons ha5 el_nil))) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
      have hia := eb_idx ha0 he0 (by omega)
      have hib := eb_idx ha3 he1 (by omega)
      have htag := eb_and (eb_and (eb_and (eb_eq he2 (eb_add he0 (eb_num 1))) (eb_eq hia (eb_num 114)))
                                  (eb_eq he3 (eb_add he1 (eb_num 1)))) (eb_eq hib (eb_num 114))
      by_cases hrr : tokEnd a (skipSp a pa ca) ca = skipSp a pa ca + 1 ∧ byteAt a (skipSp a pa ca) = 114 ∧
                     tokEnd b (skipSp b pb cb) cb = skipSp b pb cb + 1 ∧ byteAt b (skipSp b pb cb) = 114
      · simp only [hrr, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hrr] using htag)
        exact eb_g "f47" (by decide) (by decide) rfl (el_cons ha0 (el_cons he2 (el_cons ha2 (el_cons ha3 (el_cons he3 (el_cons ha5 el_nil))))))
          (by simp only [g_f47, onBytes_bytes, onNat_nat, hrr.1, hrr.2.2.1])
      · simp only [hrr, ↓reduceIte]
        have htf : (((decide (tokEnd a (skipSp a pa ca) ca = skipSp a pa ca + 1) && decide (byteAt a (skipSp a pa ca) = 114)) &&
                     decide (tokEnd b (skipSp b pb cb) cb = skipSp b pb cb + 1)) && decide (byteAt b (skipSp b pb cb) = 114)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [htf] at htag; exact eb_ite_false htag (eb_num 0)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f46] at hs; contradiction


private theorem f48_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce] →
      Value ds env (.call "f48" args) (.int (lineAsciiOk s p ce)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f48 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' =>
        if h : ce' - p' < ce - p then some (.int (lineAsciiOk s' p' ce')) else none
    | _ => none
  let F := ext emptyOracle "f48" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f48_gives sh s' p' ce' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f48]; rw [lineAsciiOk]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  change evalBody F env0 _ = _
  have hstop := eb_or (eb_ge ha1 ha2) (eb_ge ha1 (eb_len ha0))
  by_cases hlt : p < ce ∧ p < s.length
  · simp only [hlt, and_self, ↓reduceDIte]
    have hf : (decide (ce ≤ p) || decide (s.length ≤ p)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hstop; apply eb_ite_false hstop
    have he0 := eb_idx_get ha0 ha1 hlt.2
    have hbad := eb_or (eb_lt he0 (eb_num 32)) (eb_ge he0 (eb_num 127))
    by_cases hb : s[p]'hlt.2 < 32 ∨ s[p]'hlt.2 ≥ 127
    · simp only [hb, ↓reduceIte]
      rw [or_decide_true hb] at hbad; exact eb_ite_true hbad (eb_num 0)
    · simp only [hb, ↓reduceIte]
      rw [or_decide_false hb] at hbad; apply eb_ite_false hbad
      exact eb_ext_self "f48" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat, show ce - (p + 1) < ce - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ce ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop (eb_num 1)
termination_by ce - p

theorem vc_f48 {ds : List Def} (sh : Shape ds) : ValidCall ds "f48" :=
  mk_vcBNN (gf := g_f48) rfl (by sp3) fun s p ce _ _ hargs => f48_gives sh s p ce hargs

/-! ## Top-level scanners and entry equation (`f35, f45, f0`) -/


end ArithExecBridge
