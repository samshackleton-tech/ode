import ArithExecBridge2

/-!
# Executable contract-equation bridge, Part 3: Range-bounded verification & stream framing

Proves `ValidCall ds fn` for the 17 remaining definitions of `carol_arith_verify.acc`
(`f3, f2, f5, f6, f4, f30, f45, f49, f9, f38, f37, f8, f39, f7, f1, f0, verdict_line`)
and the top-level theorem `verdict_gives` connecting `verdict_line(f0(stdin))` to
`ArithStream.verdictLine (ArithStream.streamTag s)`.
-/

namespace ArithExecBridge
open Ode RefuteMath RefuteBridge ArithStream

private theorem s126AddW_recomb (x y : Nat) :
    s126AddW x y 0 * W64 + s126AddW x y 1 = s126Add x y := by
  unfold s126AddW
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega]
  rw [Nat.mul_comm]; exact Nat.div_add_mod (s126Add x y) W64

/-! ## Range line & separator helpers (`f3, f2, f5, f6, f4`) -/

private theorem f3_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed : Nat) (hed : ed ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed] →
      Value ds env (.call "f3" args) (.int (lfAtR s p ed)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f3 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' =>
        if _ : ed' ≤ s'.length ∧ ed' - p' < ed - p then some (.int (lfAtR s' p' ed')) else none
    | _ => none
  let F := ext emptyOracle "f3" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f3_gives sh s' p' ed' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f3]; rw [lfAtR]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
  change evalBody F env0 _ = _
  by_cases hge : p ≥ ed
  · simp only [hge, ↓reduceIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha1 ha2)
    exact ha2
  · simp only [hge, ↓reduceIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha1 ha2)
    have hlt : p < s.length := by omega
    have hix := eb_idx_get ha0 ha1 hlt
    rw [byteAt_eq_getElem s p hlt]
    by_cases hnl : s[p] = 10
    · simp only [hnl, ↓reduceIte]
      apply eb_ite_true (by simpa [hnl] using eb_eq hix (eb_num 10))
      exact ha1
    · simp only [hnl, ↓reduceIte]
      apply eb_ite_false (by simpa [hnl] using eb_eq hix (eb_num 10))
      exact eb_ext_self "f3" (by decide)
        (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hed, by omega⟩])
termination_by ed - p

theorem vc_f3 {ds : List Def} (sh : Shape ds) : ValidCall ds "f3" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f3) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only [g_f3] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨ed, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hed; injection h3 with hv; subst hv; exact f3_gives sh s p ed hed hargs
    · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g_f3] at hs; contradiction

theorem vc_f2 {ds : List Def} (sh : Shape ds) : ValidCall ds "f2" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f2) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only [g_f2] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨ed, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hed; injection h3 with hv; subst hv
      apply (Value.call (by decide) (by decide) (sh.find def_f2 (by simp [expectedDefs])) rfl hargs _).mpr
      let F := only ["f3"]
      apply evalBody_sound (only_ok (names := ["f3"]) (by intro f hf; simp at hf; subst hf; exact vc_f3 sh))
      dsimp only [def_f2, lineNextR]
      let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
      have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
      have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
      have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
      change evalBody F env0 _ = _
      have hlf := eb_g "f3" (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
        (by simp only [g_f3, onBytes_bytes, onNat_nat, hed, ↓reduceIte]; rfl)
      by_cases hlt : lfAtR s p ed < ed
      · simp only [hlt, ↓reduceIte]
        apply eb_ite_true (by simpa [hlt] using eb_lt hlf ha2)
        exact eb_add hlf (eb_num 1)
      · simp only [hlt, ↓reduceIte]
        apply eb_ite_false (by simpa [hlt] using eb_lt hlf ha2)
        exact ha2
    · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g_f2] at hs; contradiction

theorem vc_f5 {ds : List Def} (sh : Shape ds) : ValidCall ds "f5" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f5) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    dsimp only [g_f5] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨ce, rfl, h3⟩ := onNat_elim h2
    obtain ⟨ch, rfl, h4⟩ := onNat_elim h3
    injection h4 with hv; subst hv
    apply (Value.call (by decide) (by decide) (sh.find def_f5 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := emptyOracle
    apply evalBody_sound (emptyOracle_ok ds)
    dsimp only [def_f5, isSepLine]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int ch)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int ch) := rfl
    change evalBody F env0 _ = _
    have hp3 := eb_add ha1 (eb_num 3)
    have hce := eb_eq ha2 hp3
    have hle := eb_le hp3 (eb_len ha0)
    by_cases h1 : ce = p + 3
    · by_cases h2 : p + 3 ≤ s.length
      · have h0 : p < s.length := by omega
        have h1' : p + 1 < s.length := by omega
        have h2' : p + 2 < s.length := by omega
        have hb0 := eb_eq (eb_idx_get ha0 ha1 h0) ha3
        have hb1 := eb_eq (eb_idx_get ha0 (eb_add ha1 (eb_num 1)) h1') ha3
        have hb2 := eb_eq (eb_idx_get ha0 (eb_add ha1 (eb_num 2)) h2') ha3
        rw [byteAt_eq_getElem s p h0, byteAt_eq_getElem s (p + 1) h1', byteAt_eq_getElem s (p + 2) h2']
        have h12 : evalBody F env0 (andx (b "==" (v "a2") (b "+" (v "a1") (n 3))) (b "<=" (b "+" (v "a1") (n 3)) (lenx (v "a0")))) = some (.bool true) := by
          simpa [h1, h2] using eb_and hce hle
        have hall := eb_and (eb_and (eb_and h12 hb0) hb1) hb2
        by_cases hmatch : s[p] = ch ∧ s[p + 1] = ch ∧ s[p + 2] = ch
        · have hc : ce = p + 3 ∧ p + 3 ≤ s.length ∧ s[p] = ch ∧ s[p + 1] = ch ∧ s[p + 2] = ch :=
            ⟨h1, h2, hmatch.1, hmatch.2.1, hmatch.2.2⟩
          simp only [hc, ↓reduceIte]
          apply eb_ite_true (by simpa [hmatch.1, hmatch.2.1, hmatch.2.2] using hall)
          exact eb_num 1
        · have hc : ¬ (ce = p + 3 ∧ p + 3 ≤ s.length ∧ s[p] = ch ∧ s[p + 1] = ch ∧ s[p + 2] = ch) :=
            fun h => hmatch ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
          simp only [hc, ↓reduceIte]
          have hfalse : ((decide (s[p] = ch) && decide (s[p + 1] = ch)) && decide (s[p + 2] = ch)) = false := by
            by_cases a : s[p] = ch <;> by_cases b_ : s[p + 1] = ch <;> by_cases c_ : s[p + 2] = ch <;> simp_all
          apply eb_ite_false (by simpa [hfalse] using hall)
          exact eb_num 0
      · have hc : ¬ (ce = p + 3 ∧ p + 3 ≤ s.length ∧ byteAt s p = ch ∧ byteAt s (p + 1) = ch ∧ byteAt s (p + 2) = ch) :=
          fun h => h2 h.2.1
        simp only [hc, ↓reduceIte]
        have h12 : evalBody F env0 (andx (b "==" (v "a2") (b "+" (v "a1") (n 3))) (b "<=" (b "+" (v "a1") (n 3)) (lenx (v "a0")))) = some (.bool false) := by
          simpa [h1, h2] using eb_and hce hle
        apply eb_ite_false (eb_and_false (eb_and_false (eb_and_false h12)))
        exact eb_num 0
    · have hc : ¬ (ce = p + 3 ∧ p + 3 ≤ s.length ∧ byteAt s p = ch ∧ byteAt s (p + 1) = ch ∧ byteAt s (p + 2) = ch) :=
        fun h => h1 h.1
      simp only [hc, ↓reduceIte]
      have h12 : evalBody F env0 (andx (b "==" (v "a2") (b "+" (v "a1") (n 3))) (b "<=" (b "+" (v "a1") (n 3)) (lenx (v "a0")))) = some (.bool false) := by
        simpa [h1] using eb_and_false (by simpa [h1] using hce)
      apply eb_ite_false (eb_and_false (eb_and_false (eb_and_false h12)))
      exact eb_num 0
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f5] at hs; contradiction

theorem vc_f6 {ds : List Def} (sh : Shape ds) : ValidCall ds "f6" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f6) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only [g_f6] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨ed, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hed; injection h3 with hv; subst hv
      apply (Value.call (by decide) (by decide) (sh.find def_f6 (by simp [expectedDefs])) rfl hargs _).mpr
      let F := only ["f3"]
      apply evalBody_sound (only_ok (names := ["f3"]) (by intro f hf; simp at hf; subst hf; exact vc_f3 sh))
      dsimp only [def_f6, lineCendR]
      let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed)]
      have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
      have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
      have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
      change evalBody F env0 _ = _
      have hlf := eb_g "f3" (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
        (by simp only [g_f3, onBytes_bytes, onNat_nat, hed, ↓reduceIte]; rfl)
      by_cases h12 : lfAtR s p ed < ed ∧ lfAtR s p ed > p
      · have hm1 : 1 ≤ lfAtR s p ed := by omega
        have hlt : lfAtR s p ed - 1 < s.length := by omega
        have hsub := eb_sub hlf (eb_num 1) hm1
        have hix := eb_idx_get ha0 hsub hlt
        rw [byteAt_eq_getElem s (lfAtR s p ed - 1) hlt]
        have h12e : evalBody F env0 (andx (b "<" (c "f3" [v "a0", v "a1", v "a2"]) (v "a2")) (b ">" (c "f3" [v "a0", v "a1", v "a2"]) (v "a1"))) = some (.bool true) := by
          simpa [h12.1, h12.2] using eb_and (eb_lt hlf ha2) (eb_gt hlf ha1)
        by_cases hcr : s[lfAtR s p ed - 1] = 13
        · have hc : lfAtR s p ed < ed ∧ lfAtR s p ed > p ∧ s[lfAtR s p ed - 1] = 13 := ⟨h12.1, h12.2, hcr⟩
          simp only [hc, ↓reduceIte]
          apply eb_ite_true (by simpa [hcr] using eb_and h12e (eb_eq hix (eb_num 13)))
          exact hsub
        · have hc : ¬ (lfAtR s p ed < ed ∧ lfAtR s p ed > p ∧ s[lfAtR s p ed - 1] = 13) := fun h => hcr h.2.2
          simp only [hc, ↓reduceIte]
          apply eb_ite_false (by simpa [hcr] using eb_and h12e (eb_eq hix (eb_num 13)))
          exact hlf
      · have hc : ¬ (lfAtR s p ed < ed ∧ lfAtR s p ed > p ∧ byteAt s (lfAtR s p ed - 1) = 13) :=
          fun h => h12 ⟨h.1, h.2.1⟩
        simp only [hc, ↓reduceIte]
        have h12f : evalBody F env0 (andx (b "<" (c "f3" [v "a0", v "a1", v "a2"]) (v "a2")) (b ">" (c "f3" [v "a0", v "a1", v "a2"]) (v "a1"))) = some (.bool false) := by
          have hf := and_decide_false h12
          simpa [hf] using eb_and (eb_lt hlf ha2) (eb_gt hlf ha1)
        apply eb_ite_false (eb_and_false h12f)
        exact hlf
    · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g_f6] at hs; contradiction

private theorem f4_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ed ch : Nat) (hed : ed ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ed, .int ch] →
      Value ds env (.call "f4" args) (.int (findSepR s p ed ch)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f4 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ed' => onNat v3 fun ch' =>
        if _ : ed' ≤ s'.length ∧ ed' - p' < ed - p then some (.int (findSepR s' p' ed' ch')) else none
    | _ => none
  let F := ext (only ["f2", "f5", "f6"]) "f4" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f2 sh
    · exact vc_f5 sh
    · exact vc_f6 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ed', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨ch', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f4_gives sh s' p' ed' ch' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f4]; rw [findSepR]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ed), ("a3", .int ch)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ed) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int ch) := rfl
  change evalBody F env0 _ = _
  by_cases hge : p ≥ ed
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha1 ha2)
    exact ha2
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha1 ha2)
    have hnx := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f2, onBytes_bytes, onNat_nat, hed, ↓reduceIte]; rfl)
    have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f6, onBytes_bytes, onNat_nat, hed, ↓reduceIte]; rfl)
    have hbad := eb_or (eb_or (eb_or (eb_le hnx ha1) (eb_gt hnx ha2)) (eb_lt hce ha1)) (eb_gt hce hnx)
    by_cases hb : lineNextR s p ed ≤ p ∨ lineNextR s p ed > ed ∨ lineCendR s p ed < p ∨ lineCendR s p ed > lineNextR s p ed
    · simp only [hb, ↓reduceDIte]
      have hbt : (((decide (lineNextR s p ed ≤ p) || decide (lineNextR s p ed > ed)) || decide (lineCendR s p ed < p)) || decide (lineCendR s p ed > lineNextR s p ed)) = true := by
        rcases hb with h | h | h | h <;> simp [h]
      apply eb_ite_true (by simpa [hbt] using hbad)
      exact ha2
    · simp only [hb, ↓reduceDIte]
      have hb1 : ¬ (lineNextR s p ed ≤ p) := fun h => hb (Or.inl h)
      have hb2 : ¬ (lineNextR s p ed > ed) := fun h => hb (Or.inr (Or.inl h))
      have hb3 : ¬ (lineCendR s p ed < p) := fun h => hb (Or.inr (Or.inr (Or.inl h)))
      have hb4 : ¬ (lineCendR s p ed > lineNextR s p ed) := fun h => hb (Or.inr (Or.inr (Or.inr h)))
      have hbf : (((decide (lineNextR s p ed ≤ p) || decide (lineNextR s p ed > ed)) || decide (lineCendR s p ed < p)) || decide (lineCendR s p ed > lineNextR s p ed)) = false := by
        simp [hb1, hb2, hb3, hb4]
      apply eb_ite_false (by simpa [hbf] using hbad)
      have hsep := eb_ext_g "f5" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons hce (el_cons ha3 el_nil))))
        (by simp only [g_f5, onBytes_bytes, onNat_nat]; rfl)
      by_cases hhit : isSepLine s p (lineCendR s p ed) ch = 1
      · simp only [hhit, ↓reduceIte]
        apply eb_ite_true (by simpa [hhit] using eb_eq hsep (eb_num 1))
        exact ha1
      · simp only [hhit, ↓reduceIte]
        apply eb_ite_false (by simpa [hhit] using eb_eq hsep (eb_num 1))
        exact eb_ext_self "f4" (by decide)
          (el_cons ha0 (el_cons hnx (el_cons ha2 (el_cons ha3 el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hed, by omega⟩])
termination_by ed - p

theorem vc_f4 {ds : List Def} (sh : Shape ds) : ValidCall ds "f4" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f4) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    dsimp only [g_f4] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨ed, rfl, h3⟩ := onNat_elim h2
    obtain ⟨ch, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hed; injection h4 with hv; subst hv; exact f4_gives sh s p ed ch hed hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f4] at hs; contradiction

/-! ## Range line lookup & column evaluation (`f30, f9, f38, f37, f8`) -/

private theorem f30_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p pHi k : Nat) (hph : pHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int pHi, .int k] →
      Value ds env (.call "f30" args) (.int (nthNbLineR s p pHi k)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f30 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun pHi' => onNat v3 fun k' =>
        if _ : pHi' ≤ s'.length ∧ pHi' - p' < pHi - p then some (.int (nthNbLineR s' p' pHi' k')) else none
    | _ => none
  let F := ext (only ["f2", "f6", "f25"]) "f30" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f2 sh
    · exact vc_f6 sh
    · exact vc_f25 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨pHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨k', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f30_gives sh s' p' pHi' k' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f30]; rw [nthNbLineR]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int pHi), ("a3", .int k)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int pHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int k) := rfl
  change evalBody F env0 _ = _
  by_cases hge : p ≥ pHi
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha1 ha2)
    exact ha2
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha1 ha2)
    have hnx := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f2, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f6, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    have hbad := eb_or (eb_or (eb_or (eb_le hnx ha1) (eb_gt hnx ha2)) (eb_lt hce ha1)) (eb_gt hce hnx)
    by_cases hb : lineNextR s p pHi ≤ p ∨ lineNextR s p pHi > pHi ∨ lineCendR s p pHi < p ∨ lineCendR s p pHi > lineNextR s p pHi
    · simp only [hb, ↓reduceDIte]
      have hbt : (((decide (lineNextR s p pHi ≤ p) || decide (lineNextR s p pHi > pHi)) || decide (lineCendR s p pHi < p)) || decide (lineCendR s p pHi > lineNextR s p pHi)) = true := by
        rcases hb with h | h | h | h <;> simp [h]
      apply eb_ite_true (by simpa [hbt] using hbad)
      exact ha2
    · simp only [hb, ↓reduceDIte]
      have hb1 : ¬ (lineNextR s p pHi ≤ p) := fun h => hb (Or.inl h)
      have hb2 : ¬ (lineNextR s p pHi > pHi) := fun h => hb (Or.inr (Or.inl h))
      have hb3 : ¬ (lineCendR s p pHi < p) := fun h => hb (Or.inr (Or.inr (Or.inl h)))
      have hb4 : ¬ (lineCendR s p pHi > lineNextR s p pHi) := fun h => hb (Or.inr (Or.inr (Or.inr h)))
      have hbf : (((decide (lineNextR s p pHi ≤ p) || decide (lineNextR s p pHi > pHi)) || decide (lineCendR s p pHi < p)) || decide (lineCendR s p pHi > lineNextR s p pHi)) = false := by
        simp [hb1, hb2, hb3, hb4]
      apply eb_ite_false (by simpa [hbf] using hbad)
      have hq := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons hce el_nil)))
        (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
      have hbl := eb_or (eb_lt hq ha1) (eb_ge hq hce)
      by_cases hblank : skipSp s p (lineCendR s p pHi) < p ∨ skipSp s p (lineCendR s p pHi) ≥ lineCendR s p pHi
      · simp only [hblank, ↓reduceIte]
        apply eb_ite_true (by simpa [or_decide_true hblank] using hbl)
        exact eb_ext_self "f30" (by decide)
          (el_cons ha0 (el_cons hnx (el_cons ha2 (el_cons ha3 el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
      · simp only [hblank, ↓reduceIte]
        apply eb_ite_false (by simpa [or_decide_false hblank] using hbl)
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]
          apply eb_ite_true (by simpa [hk0] using eb_eq ha3 (eb_num 0))
          exact ha1
        · simp only [hk0, ↓reduceIte]
          apply eb_ite_false (by simpa [hk0] using eb_eq ha3 (eb_num 0))
          exact eb_ext_self "f30" (by decide)
            (el_cons ha0 (el_cons hnx (el_cons ha2 (el_cons (eb_sub ha3 (eb_num 1) (by omega)) el_nil))))
            (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
termination_by pHi - p

theorem vc_f30 {ds : List Def} (sh : Shape ds) : ValidCall ds "f30" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f30) rfl] at hs
  match vs with
  | [v0, v1, v2, v3] =>
    dsimp only [g_f30] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨pHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨k, rfl, h4⟩ := onNat_elim h3
    split at h4
    · rename_i hph; injection h4 with hv; subst hv; exact f30_gives sh s p pHi k hph hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f30] at hs; contradiction

private theorem f9_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (pLo pHi ns col row w : Nat) (hph : pHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int pLo, .int pHi, .int ns, .int col, .int row, .int w] →
      Value ds env (.call "f9" args) (.int (evalColWR s pLo pHi ns col row w)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f9 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun s' => onNat v1 fun pLo' => onNat v2 fun pHi' => onNat v3 fun ns' =>
        onNat v4 fun col' => onNat v5 fun row' => onNat v6 fun w' =>
          if _ : pHi' ≤ s'.length ∧ row' < row then some (.int (evalColWR s' pLo' pHi' ns' col' row' w')) else none
    | _ => none
  let F := ext (only ["f6", "f10", "f17", "f19", "f23", "f30", "f31"]) "f9" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vc_f6 sh
    · exact vc_f10 sh
    · exact vc_f17 sh
    · exact vc_f19 sh
    · exact vc_f23 sh
    · exact vc_f30 sh
    · exact vc_f31 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨pLo', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨pHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨ns', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨col', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨row', rfl, hg6⟩ := onNat_elim hg5
      obtain ⟨w', rfl, hg7⟩ := onNat_elim hg6
      split at hg7
      · rename_i hlt; injection hg7 with hv; subst hv; exact f9_gives sh s' pLo' pHi' ns' col' row' w' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f9]; rw [evalColWR]
  let env0 : List (String × Val) :=
    [("a0", .bytes s), ("a1", .int pLo), ("a2", .int pHi), ("a3", .int ns),
     ("a4", .int col), ("a5", .int row), ("a6", .int w)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pLo) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int pHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int ns) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int col) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int row) := rfl
  have ha6 : evalBody F env0 (v "a6") = some (.int w) := rfl
  change evalBody F env0 _ = _
  have hlp := eb_ext_g "f30" (by decide) (by decide) (by decide) rfl
    (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha5 el_nil))))
    (by simp only [g_f30, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
  by_cases hlge : nthNbLineR s pLo pHi row ≥ pHi
  · simp only [hlge, ↓reduceIte]
    apply eb_ite_true (by simpa [hlge] using eb_ge hlp ha2)
    exact eb_num 0
  · simp only [hlge, ↓reduceIte]
    apply eb_ite_false (by simpa [hlge] using eb_ge hlp ha2)
    have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons hlp (el_cons ha2 el_nil)))
      (by simp only [g_f6, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    have hcbad := eb_or (eb_lt hce hlp) (eb_gt hce ha2)
    by_cases hcb : lineCendR s (nthNbLineR s pLo pHi row) pHi < nthNbLineR s pLo pHi row ∨
                   lineCendR s (nthNbLineR s pLo pHi row) pHi > pHi
    · simp only [hcb, ↓reduceIte]
      apply eb_ite_true (by simpa [or_decide_true hcb] using hcbad)
      exact eb_num 0
    · simp only [hcb, ↓reduceIte]
      apply eb_ite_false (by simpa [or_decide_false hcb] using hcbad)
      by_cases hst : row < ns
      · simp only [hst, ↓reduceIte]
        apply eb_ite_true (by simpa [hst] using eb_lt ha5 ha3)
        have hrc := eb_ext_g "f31" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons hlp (el_cons hce (el_cons ha4 el_nil))))
          (by simp only [g_f31, onBytes_bytes, onNat_nat]; rfl)
        by_cases hw : w = 0
        · simp only [hw, ↓reduceIte]
          apply eb_ite_true (by simpa [hw] using eb_eq ha6 (eb_num 0))
          exact eb_div hrc (eb_num W64) (by decide)
        · simp only [hw, ↓reduceIte]
          apply eb_ite_false (by simpa [hw] using eb_eq ha6 (eb_num 0))
          exact eb_mod hrc (eb_num W64) (by decide)
      · simp only [hst, ↓reduceIte]
        apply eb_ite_false (by simpa [hst] using eb_lt ha5 ha3)
        have hfi := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 0) el_nil))))
          (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
        by_cases hfi_ge : sLineField s (nthNbLineR s pLo pHi row) (lineCendR s (nthNbLineR s pLo pHi row) pHi) 0 ≥ row
        · simp only [hfi_ge, ↓reduceDIte]
          apply eb_ite_true (by simpa [hfi_ge] using eb_ge hfi ha5)
          exact eb_num 0
        · simp only [hfi_ge, ↓reduceDIte]
          apply eb_ite_false (by simpa [hfi_ge] using eb_ge hfi ha5)
          have hfa := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
            (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 1) el_nil))))
            (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
          by_cases hfa0 : sLineField s (nthNbLineR s pLo pHi row) (lineCendR s (nthNbLineR s pLo pHi row) pHi) 1 = 0
          · simp only [hfa0, ↓reduceIte]
            apply eb_ite_true (by simpa [hfa0] using eb_eq hfa (eb_num 0))
            exact eb_num 0
          · simp only [hfa0, ↓reduceIte]
            apply eb_ite_false (by simpa [hfa0] using eb_eq hfa (eb_num 0))
            have hfj := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
              (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 2) el_nil))))
              (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
            by_cases hfj_ge : sLineField s (nthNbLineR s pLo pHi row) (lineCendR s (nthNbLineR s pLo pHi row) pHi) 2 ≥ row
            · simp only [hfj_ge, ↓reduceDIte]
              apply eb_ite_true (by simpa [hfj_ge] using eb_ge hfj ha5)
              exact eb_num 0
            · simp only [hfj_ge, ↓reduceDIte]
              apply eb_ite_false (by simpa [hfj_ge] using eb_ge hfj ha5)
              have hfb := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
                (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 3) el_nil))))
                (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
              by_cases hfb0 : sLineField s (nthNbLineR s pLo pHi row) (lineCendR s (nthNbLineR s pLo pHi row) pHi) 3 = 0
              · simp only [hfb0, ↓reduceIte]
                apply eb_ite_true (by simpa [hfb0] using eb_eq hfb (eb_num 0))
                exact eb_num 0
              · simp only [hfb0, ↓reduceIte]
                apply eb_ite_false (by simpa [hfb0] using eb_eq hfb (eb_num 0))
                have hfd := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
                  (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 4) el_nil))))
                  (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
                by_cases hfd0 : sLineField s (nthNbLineR s pLo pHi row) (lineCendR s (nthNbLineR s pLo pHi row) pHi) 4 = 0
                · simp only [hfd0, ↓reduceIte]
                  apply eb_ite_true (by simpa [hfd0] using eb_eq hfd (eb_num 0))
                  exact eb_num 0
                · simp only [hfd0, ↓reduceIte]
                  apply eb_ite_false (by simpa [hfd0] using eb_eq hfd (eb_num 0))
                  have hvi0 := eb_ext_self "f9" (by decide)
                    (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons hfi (el_cons (eb_num 0) el_nil)))))))
                    (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
                  have hvi1 := eb_ext_self "f9" (by decide)
                    (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons hfi (el_cons (eb_num 1) el_nil)))))))
                    (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
                  have hvi := eb_add (eb_mul hvi0 (eb_num W64)) hvi1
                  have hvj0 := eb_ext_self "f9" (by decide)
                    (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons hfj (el_cons (eb_num 0) el_nil)))))))
                    (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
                  have hvj1 := eb_ext_self "f9" (by decide)
                    (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons hfj (el_cons (eb_num 1) el_nil)))))))
                    (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
                  have hvj := eb_add (eb_mul hvj0 (eb_num W64)) hvj1
                  have hmi0 := eb_ext_g "f19" (by decide) (by decide) (by decide) rfl
                    (el_cons hfa (el_cons hvi (el_cons (eb_num 0) el_nil)))
                    (by simp only [g_f19, onNat_nat]; rfl)
                  have hmi1 := eb_ext_g "f19" (by decide) (by decide) (by decide) rfl
                    (el_cons hfa (el_cons hvi (el_cons (eb_num 1) el_nil)))
                    (by simp only [g_f19, onNat_nat]; rfl)
                  have hmi := eb_add (eb_mul hmi0 (eb_num W64)) hmi1
                  have hmj0 := eb_ext_g "f19" (by decide) (by decide) (by decide) rfl
                    (el_cons hfb (el_cons hvj (el_cons (eb_num 0) el_nil)))
                    (by simp only [g_f19, onNat_nat]; rfl)
                  have hmj1 := eb_ext_g "f19" (by decide) (by decide) (by decide) rfl
                    (el_cons hfb (el_cons hvj (el_cons (eb_num 1) el_nil)))
                    (by simp only [g_f19, onNat_nat]; rfl)
                  have hmj := eb_add (eb_mul hmj0 (eb_num W64)) hmj1
                  have hsm0 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl
                    (el_cons hmi (el_cons hmj (el_cons (eb_num 0) el_nil)))
                    (by simp only [g_f17, onNat_nat]; rfl)
                  have hsm1 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl
                    (el_cons hmi (el_cons hmj (el_cons (eb_num 1) el_nil)))
                    (by simp only [g_f17, onNat_nat]; rfl)
                  have hsm := eb_add (eb_mul hsm0 (eb_num W64)) hsm1
                  rw [s126AddW_recomb] at hsm
                  have hfm : evalBody F env0 (ite_ (b "==" (v "a4") (n 0)) (n 1) (n 0)) =
                      some (.int ((if col = 0 then 1 else 0 : Nat) : Int)) := by
                    by_cases hc0 : col = 0
                    · simp only [hc0, ↓reduceIte]; exact eb_ite_true (by simpa [hc0] using eb_eq ha4 (eb_num 0)) (eb_num 1)
                    · simp only [hc0, ↓reduceIte]; exact eb_ite_false (by simpa [hc0] using eb_eq ha4 (eb_num 0)) (eb_num 0)
                  exact eb_ext_g "f10" (by decide) (by decide) (by decide) rfl
                    (el_cons hsm (el_cons hfd (el_cons hfm (el_cons ha6 el_nil))))
                    (by simp only [g_f10, onNat_nat]; rfl)
termination_by row

theorem vc_f9 {ds : List Def} (sh : Shape ds) : ValidCall ds "f9" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f9) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    dsimp only [g_f9] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨pLo, rfl, h2⟩ := onNat_elim h1
    obtain ⟨pHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨ns, rfl, h4⟩ := onNat_elim h3
    obtain ⟨col, rfl, h5⟩ := onNat_elim h4
    obtain ⟨row, rfl, h6⟩ := onNat_elim h5
    obtain ⟨w, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hph; injection h7 with hv; subst hv; exact f9_gives sh s pLo pHi ns col row w hph hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f9] at hs; contradiction

private theorem f38_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (pLo pHi tgt sr tot : Nat) (hph : pHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int pLo, .int pHi, .int tgt, .int sr, .int tot] →
      Value ds env (.call "f38" args) (.int (rowUsedAfterR s pLo pHi tgt sr tot)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f38 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5] =>
        onBytes v0 fun s' => onNat v1 fun pLo' => onNat v2 fun pHi' => onNat v3 fun tgt' => onNat v4 fun sr' => onNat v5 fun tot' =>
          if _ : pHi' ≤ s'.length ∧ tot' - sr' < tot - sr then some (.int (rowUsedAfterR s' pLo' pHi' tgt' sr' tot')) else none
    | _ => none
  let F := ext (only ["f6", "f23", "f30"]) "f38" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f6 sh
    · exact vc_f23 sh
    · exact vc_f30 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨pLo', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨pHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨tgt', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨sr', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨tot', rfl, hg6⟩ := onNat_elim hg5
      split at hg6
      · rename_i hlt; injection hg6 with hv; subst hv; exact f38_gives sh s' pLo' pHi' tgt' sr' tot' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f38]; rw [rowUsedAfterR]
  let env0 : List (String × Val) :=
    [("a0", .bytes s), ("a1", .int pLo), ("a2", .int pHi), ("a3", .int tgt), ("a4", .int sr), ("a5", .int tot)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pLo) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int pHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int tgt) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int sr) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int tot) := rfl
  change evalBody F env0 _ = _
  by_cases hge : sr ≥ tot
  · simp only [hge, ↓reduceIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha4 ha5)
    exact eb_num 0
  · simp only [hge, ↓reduceIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha4 ha5)
    have hlp := eb_ext_g "f30" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha4 el_nil))))
      (by simp only [g_f30, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    by_cases hlge : nthNbLineR s pLo pHi sr ≥ pHi
    · simp only [hlge, ↓reduceIte]
      apply eb_ite_true (by simpa [hlge] using eb_ge hlp ha2)
      exact eb_num 0
    · simp only [hlge, ↓reduceIte]
      apply eb_ite_false (by simpa [hlge] using eb_ge hlp ha2)
      have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons hlp (el_cons ha2 el_nil)))
        (by simp only [g_f6, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
      have hcbad := eb_or (eb_lt hce hlp) (eb_gt hce ha2)
      by_cases hcb : lineCendR s (nthNbLineR s pLo pHi sr) pHi < nthNbLineR s pLo pHi sr ∨
                     lineCendR s (nthNbLineR s pLo pHi sr) pHi > pHi
      · simp only [hcb, ↓reduceIte]
        apply eb_ite_true (by simpa [or_decide_true hcb] using hcbad)
        exact eb_num 0
      · simp only [hcb, ↓reduceIte]
        apply eb_ite_false (by simpa [or_decide_false hcb] using hcbad)
        have hfi := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 0) el_nil))))
          (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
        have hfj := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons hlp (el_cons hce (el_cons (eb_num 2) el_nil))))
          (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
        by_cases h1 : sLineField s (nthNbLineR s pLo pHi sr) (lineCendR s (nthNbLineR s pLo pHi sr) pHi) 0 = tgt
        · simp only [h1, true_or, ↓reduceIte]
          exact eb_ite_true (by simpa [h1] using eb_eq hfi ha3) (eb_num 1)
        · simp only [h1, false_or]
          apply eb_ite_false (by simpa [h1] using eb_eq hfi ha3)
          by_cases h2 : sLineField s (nthNbLineR s pLo pHi sr) (lineCendR s (nthNbLineR s pLo pHi sr) pHi) 2 = tgt
          · simp only [h2, ↓reduceIte]
            exact eb_ite_true (by simpa [h2] using eb_eq hfj ha3) (eb_num 1)
          · simp only [h2, ↓reduceIte]
            apply eb_ite_false (by simpa [h2] using eb_eq hfj ha3)
            exact eb_ext_self "f38" (by decide)
              (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons (eb_add ha4 (eb_num 1)) (el_cons ha5 el_nil))))))
              (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
termination_by tot - sr

theorem vc_f38 {ds : List Def} (sh : Shape ds) : ValidCall ds "f38" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f38) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    dsimp only [g_f38] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨pLo, rfl, h2⟩ := onNat_elim h1
    obtain ⟨pHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨tgt, rfl, h4⟩ := onNat_elim h3
    obtain ⟨sr, rfl, h5⟩ := onNat_elim h4
    obtain ⟨tot, rfl, h6⟩ := onNat_elim h5
    split at h6
    · rename_i hph; injection h6 with hv; subst hv; exact f38_gives sh s pLo pHi tgt sr tot hph hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f38] at hs; contradiction

private theorem f37_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (pLo pHi ns col r tot : Nat) (hph : pHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int pLo, .int pHi, .int ns, .int col, .int r, .int tot] →
      Value ds env (.call "f37" args) (.int (checkSinksColR s pLo pHi ns col r tot)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f37 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun s' => onNat v1 fun pLo' => onNat v2 fun pHi' => onNat v3 fun ns' =>
        onNat v4 fun col' => onNat v5 fun r' => onNat v6 fun tot' =>
          if _ : pHi' ≤ s'.length ∧ tot' - r' < tot - r then some (.int (checkSinksColR s' pLo' pHi' ns' col' r' tot')) else none
    | _ => none
  let F := ext (only ["f9", "f38"]) "f37" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl
    · exact vc_f9 sh
    · exact vc_f38 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨pLo', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨pHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨ns', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨col', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨r', rfl, hg6⟩ := onNat_elim hg5
      obtain ⟨tot', rfl, hg7⟩ := onNat_elim hg6
      split at hg7
      · rename_i hlt; injection hg7 with hv; subst hv; exact f37_gives sh s' pLo' pHi' ns' col' r' tot' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f37]; rw [checkSinksColR]
  let env0 : List (String × Val) :=
    [("a0", .bytes s), ("a1", .int pLo), ("a2", .int pHi), ("a3", .int ns),
     ("a4", .int col), ("a5", .int r), ("a6", .int tot)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pLo) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int pHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int ns) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int col) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int r) := rfl
  have ha6 : evalBody F env0 (v "a6") = some (.int tot) := rfl
  change evalBody F env0 _ = _
  have hr1 := eb_add ha5 (eb_num 1)
  by_cases hge : r + 1 ≥ tot
  · simp only [hge, ↓reduceIte]
    apply eb_ite_true (by simpa [hge] using eb_ge hr1 ha6)
    exact eb_num 1
  · simp only [hge, ↓reduceIte]
    apply eb_ite_false (by simpa [hge] using eb_ge hr1 ha6)
    have hused := eb_ext_g "f38" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha5 (el_cons hr1 (el_cons ha6 el_nil))))))
      (by simp only [g_f38, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    by_cases hu : rowUsedAfterR s pLo pHi r (r + 1) tot = 1
    · simp only [hu, ↓reduceIte]
      apply eb_ite_true (by simpa [hu] using eb_eq hused (eb_num 1))
      exact eb_ext_self "f37" (by decide)
        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons hr1 (el_cons ha6 el_nil)))))))
        (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
    · simp only [hu, ↓reduceIte]
      apply eb_ite_false (by simpa [hu] using eb_eq hused (eb_num 1))
      have he0 := eb_ext_g "f9" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons ha5 (el_cons (eb_num 0) el_nil)))))))
        (by simp only [g_f9, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
      have he1 := eb_ext_g "f9" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons ha5 (el_cons (eb_num 1) el_nil)))))))
        (by simp only [g_f9, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
      have hz := eb_and (eb_eq he0 (eb_num 0)) (eb_eq he1 (eb_num 0))
      by_cases hzz : evalColWR s pLo pHi ns col r 0 = 0 ∧ evalColWR s pLo pHi ns col r 1 = 0
      · simp only [hzz, ↓reduceIte]
        apply eb_ite_true (by simpa [hzz.1, hzz.2] using hz)
        exact eb_num 0
      · simp only [hzz, ↓reduceIte]
        apply eb_ite_false (by simpa [and_decide_false hzz] using hz)
        exact eb_ext_self "f37" (by decide)
          (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons hr1 (el_cons ha6 el_nil)))))))
          (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
termination_by tot - r

theorem vc_f37 {ds : List Def} (sh : Shape ds) : ValidCall ds "f37" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f37) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    dsimp only [g_f37] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨pLo, rfl, h2⟩ := onNat_elim h1
    obtain ⟨pHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨ns, rfl, h4⟩ := onNat_elim h3
    obtain ⟨col, rfl, h5⟩ := onNat_elim h4
    obtain ⟨r, rfl, h6⟩ := onNat_elim h5
    obtain ⟨tot, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hph; injection h7 with hv; subst hv; exact f37_gives sh s pLo pHi ns col r tot hph hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f37] at hs; contradiction

private theorem f8_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (pLo pHi ns tot col mc : Nat) (hph : pHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int pLo, .int pHi, .int ns, .int tot, .int col, .int mc] →
      Value ds env (.call "f8" args) (.int (checkColsR s pLo pHi ns tot col mc)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f8 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5, v6] =>
        onBytes v0 fun s' => onNat v1 fun pLo' => onNat v2 fun pHi' => onNat v3 fun ns' =>
        onNat v4 fun tot' => onNat v5 fun col' => onNat v6 fun mc' =>
          if _ : pHi' ≤ s'.length ∧ mc' - col' < mc - col then some (.int (checkColsR s' pLo' pHi' ns' tot' col' mc')) else none
    | _ => none
  let F := ext (only ["f9", "f37"]) "f8" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl
    · exact vc_f9 sh
    · exact vc_f37 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨pLo', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨pHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨ns', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨tot', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨col', rfl, hg6⟩ := onNat_elim hg5
      obtain ⟨mc', rfl, hg7⟩ := onNat_elim hg6
      split at hg7
      · rename_i hlt; injection hg7 with hv; subst hv; exact f8_gives sh s' pLo' pHi' ns' tot' col' mc' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f8]; rw [checkColsR]
  let env0 : List (String × Val) :=
    [("a0", .bytes s), ("a1", .int pLo), ("a2", .int pHi), ("a3", .int ns),
     ("a4", .int tot), ("a5", .int col), ("a6", .int mc)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pLo) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int pHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int ns) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int tot) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int col) := rfl
  have ha6 : evalBody F env0 (v "a6") = some (.int mc) := rfl
  change evalBody F env0 _ = _
  by_cases hge : col ≥ mc
  · simp only [hge, ↓reduceIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha5 ha6)
    exact eb_num 1
  · simp only [hge, ↓reduceIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha5 ha6)
    by_cases ht0 : tot = 0
    · simp only [ht0, ↓reduceIte]
      apply eb_ite_true (by simpa [ht0] using eb_eq ha4 (eb_num 0))
      exact eb_num 0
    · simp only [ht0, ↓reduceIte]
      apply eb_ite_false (by simpa [ht0] using eb_eq ha4 (eb_num 0))
      have hsk := eb_ext_g "f37" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha5 (el_cons ha3 (el_cons ha4 el_nil)))))))
        (by simp only [g_f37, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
      by_cases hsk0 : checkSinksColR s pLo pHi ns col ns tot = 0
      · simp only [hsk0, ↓reduceIte]
        apply eb_ite_true (by simpa [hsk0] using eb_eq hsk (eb_num 0))
        exact eb_num 0
      · simp only [hsk0, ↓reduceIte]
        apply eb_ite_false (by simpa [hsk0] using eb_eq hsk (eb_num 0))
        have htm1 := eb_sub ha4 (eb_num 1) (by omega)
        have hvh := eb_ext_g "f9" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha5 (el_cons htm1 (el_cons (eb_num 0) el_nil)))))))
          (by simp only [g_f9, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
        have hvl := eb_ext_g "f9" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha5 (el_cons htm1 (el_cons (eb_num 1) el_nil)))))))
          (by simp only [g_f9, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
        by_cases hc0 : col = 0
        · simp only [hc0, ↓reduceIte]
          apply eb_ite_true (by simpa [hc0] using eb_eq ha5 (eb_num 0))
          have hbad := eb_or (eb_and (eb_eq hvh (eb_num 0)) (eb_eq hvl (eb_num 0))) (eb_ge hvh (eb_num W62))
          by_cases hb : (evalColWR s pLo pHi ns 0 (tot - 1) 0 = 0 ∧ evalColWR s pLo pHi ns 0 (tot - 1) 1 = 0) ∨
                        evalColWR s pLo pHi ns 0 (tot - 1) 0 ≥ W62
          · simp only [hb, ↓reduceIte]
            have hbt : ((decide (evalColWR s pLo pHi ns 0 (tot - 1) 0 = 0) &&
                         decide (evalColWR s pLo pHi ns 0 (tot - 1) 1 = 0)) ||
                        decide (W62 ≤ evalColWR s pLo pHi ns 0 (tot - 1) 0)) = true := by
              rcases hb with ⟨h1, h2⟩ | h3
              · simp [h1, h2]
              · simp [h3]
            apply eb_ite_true (by simpa [hc0, hbt] using hbad)
            exact eb_num 0
          · simp only [hb, ↓reduceIte]
            have hbf : ((decide (evalColWR s pLo pHi ns 0 (tot - 1) 0 = 0) &&
                         decide (evalColWR s pLo pHi ns 0 (tot - 1) 1 = 0)) ||
                        decide (W62 ≤ evalColWR s pLo pHi ns 0 (tot - 1) 0)) = false := by
              have h1 : ¬ (evalColWR s pLo pHi ns 0 (tot - 1) 0 = 0 ∧ evalColWR s pLo pHi ns 0 (tot - 1) 1 = 0) :=
                fun h => hb (Or.inl h)
              have h2 : ¬ (W62 ≤ evalColWR s pLo pHi ns 0 (tot - 1) 0) :=
                fun h => hb (Or.inr h)
              simp [and_decide_false h1, h2]
            apply eb_ite_false (by simpa [hc0, hbf] using hbad)
            exact eb_ext_self "f8" (by decide)
              (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons (eb_add ha5 (eb_num 1)) (el_cons ha6 el_nil)))))))
              (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩, hc0])
        · simp only [hc0, ↓reduceIte]
          apply eb_ite_false (by simpa [hc0] using eb_eq ha5 (eb_num 0))
          have hbad := eb_or (eb_ne hvh (eb_num W62)) (eb_ne hvl (eb_num 0))
          by_cases hb : evalColWR s pLo pHi ns col (tot - 1) 0 ≠ W62 ∨ evalColWR s pLo pHi ns col (tot - 1) 1 ≠ 0
          · simp only [hb, ↓reduceIte]
            have hbt : (!decide (evalColWR s pLo pHi ns col (tot - 1) 0 = W62) || !decide (evalColWR s pLo pHi ns col (tot - 1) 1 = 0)) = true := by
              rcases hb with h1 | h2
              · simp [h1]
              · simp [h2]
            apply eb_ite_true (by simpa [hbt] using hbad)
            exact eb_num 0
          · simp only [hb, ↓reduceIte]
            have h1 : evalColWR s pLo pHi ns col (tot - 1) 0 = W62 := Decidable.byContradiction fun h => hb (Or.inl h)
            have h2 : evalColWR s pLo pHi ns col (tot - 1) 1 = 0 := Decidable.byContradiction fun h => hb (Or.inr h)
            have hbf : (!decide (evalColWR s pLo pHi ns col (tot - 1) 0 = W62) || !decide (evalColWR s pLo pHi ns col (tot - 1) 1 = 0)) = false := by
              simp [h1, h2]
            apply eb_ite_false (by simpa [hbf] using hbad)
            exact eb_ext_self "f8" (by decide)
              (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons (eb_add ha5 (eb_num 1)) (el_cons ha6 el_nil)))))))
              (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hph, by omega⟩])
termination_by mc - col

theorem vc_f8 {ds : List Def} (sh : Shape ds) : ValidCall ds "f8" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f8) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6] =>
    dsimp only [g_f8] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨pLo, rfl, h2⟩ := onNat_elim h1
    obtain ⟨pHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨ns, rfl, h4⟩ := onNat_elim h3
    obtain ⟨tot, rfl, h5⟩ := onNat_elim h4
    obtain ⟨col, rfl, h6⟩ := onNat_elim h5
    obtain ⟨mc, rfl, h7⟩ := onNat_elim h6
    split at h7
    · rename_i hph; injection h7 with hv; subst hv; exact f8_gives sh s pLo pHi ns tot col mc hph hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f8] at hs; contradiction

/-! ## Range scanning & stream composition (`f45, f49, f39, f7, f1, f0, verdict_line`) -/

private theorem f45_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (gp gHi rp re : Nat) (hgh : gHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int gp, .int gHi, .int rp, .int re] →
      Value ds env (.call "f45" args) (.int (rowInGivenR s gp gHi rp re)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f45 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] =>
        onBytes v0 fun s' => onNat v1 fun gp' => onNat v2 fun gHi' => onNat v3 fun rp' => onNat v4 fun re' =>
          if _ : gHi' ≤ s'.length ∧ gHi' - gp' < gHi - gp then some (.int (rowInGivenR s' gp' gHi' rp' re')) else none
    | _ => none
  let F := ext (only ["f2", "f6", "f25", "f46"]) "f45" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl
    · exact vc_f2 sh
    · exact vc_f6 sh
    · exact vc_f25 sh
    · exact vc_f46 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨gp', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨gHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨rp', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨re', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f45_gives sh s' gp' gHi' rp' re' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f45]; rw [rowInGivenR]
  let env0 : List (String × Val) :=
    [("a0", .bytes s), ("a1", .int gp), ("a2", .int gHi), ("a3", .int rp), ("a4", .int re)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int gp) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int gHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int rp) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int re) := rfl
  change evalBody F env0 _ = _
  by_cases hge : gp ≥ gHi
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha1 ha2)
    exact eb_num 0
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha1 ha2)
    have hnx := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f2, onBytes_bytes, onNat_nat, hgh, ↓reduceIte]; rfl)
    have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f6, onBytes_bytes, onNat_nat, hgh, ↓reduceIte]; rfl)
    have hbad := eb_or (eb_or (eb_or (eb_le hnx ha1) (eb_gt hnx ha2)) (eb_lt hce ha1)) (eb_gt hce hnx)
    by_cases hb : lineNextR s gp gHi ≤ gp ∨ lineNextR s gp gHi > gHi ∨ lineCendR s gp gHi < gp ∨ lineCendR s gp gHi > lineNextR s gp gHi
    · simp only [hb, ↓reduceDIte]
      have hbt : (((decide (lineNextR s gp gHi ≤ gp) || decide (lineNextR s gp gHi > gHi)) || decide (lineCendR s gp gHi < gp)) || decide (lineCendR s gp gHi > lineNextR s gp gHi)) = true := by
        rcases hb with h | h | h | h <;> simp [h]
      apply eb_ite_true (by simpa [hbt] using hbad)
      exact eb_num 0
    · simp only [hb, ↓reduceDIte]
      have hb1 : ¬ (lineNextR s gp gHi ≤ gp) := fun h => hb (Or.inl h)
      have hb2 : ¬ (lineNextR s gp gHi > gHi) := fun h => hb (Or.inr (Or.inl h))
      have hb3 : ¬ (lineCendR s gp gHi < gp) := fun h => hb (Or.inr (Or.inr (Or.inl h)))
      have hb4 : ¬ (lineCendR s gp gHi > lineNextR s gp gHi) := fun h => hb (Or.inr (Or.inr (Or.inr h)))
      have hbf : (((decide (lineNextR s gp gHi ≤ gp) || decide (lineNextR s gp gHi > gHi)) || decide (lineCendR s gp gHi < gp)) || decide (lineCendR s gp gHi > lineNextR s gp gHi)) = false := by
        simp [hb1, hb2, hb3, hb4]
      apply eb_ite_false (by simpa [hbf] using hbad)
      have hq := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons hce el_nil)))
        (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
      have heq := eb_ext_g "f46" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons hce (el_cons ha0 (el_cons ha3 (el_cons ha4 el_nil))))))
        (by simp only [g_f46, onBytes_bytes, onNat_nat]; rfl)
      have hhit := eb_and (eb_lt hq hce) (eb_eq heq (eb_num 1))
      by_cases hm : skipSp s gp (lineCendR s gp gHi) < lineCendR s gp gHi ∧
                    rLinesEq s gp (lineCendR s gp gHi) s rp re = 1
      · simp only [hm, ↓reduceIte]
        apply eb_ite_true (by simpa [hm.1, hm.2] using hhit)
        exact eb_num 1
      · simp only [hm, ↓reduceIte]
        apply eb_ite_false (by simpa [and_decide_false hm] using hhit)
        exact eb_ext_self "f45" (by decide)
          (el_cons ha0 (el_cons hnx (el_cons ha2 (el_cons ha3 (el_cons ha4 el_nil)))))
          (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, by omega⟩])
termination_by gHi - gp

theorem vc_f45 {ds : List Def} (sh : Shape ds) : ValidCall ds "f45" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f45) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    dsimp only [g_f45] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨gp, rfl, h2⟩ := onNat_elim h1
    obtain ⟨gHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨rp, rfl, h4⟩ := onNat_elim h3
    obtain ⟨re, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hgh; injection h5 with hv; subst hv; exact f45_gives sh s gp gHi rp re hgh hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f45] at hs; contradiction

private theorem f49_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (p gHi : Nat) (hgh : gHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int gHi] →
      Value ds env (.call "f49" args) (.int (givenValidR s p gHi)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f49 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun gHi' =>
        if _ : gHi' ≤ s'.length ∧ gHi' - p' < gHi - p then some (.int (givenValidR s' p' gHi')) else none
    | _ => none
  let F := ext (only ["f2", "f6", "f25", "f43", "f48"]) "f49" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact vc_f2 sh
    · exact vc_f6 sh
    · exact vc_f25 sh
    · exact vc_f43 sh
    · exact vc_f48 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨gHi', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f49_gives sh s' p' gHi' hlt.1 ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f49]; rw [givenValidR]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int gHi)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int gHi) := rfl
  change evalBody F env0 _ = _
  by_cases hge : p ≥ gHi
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha1 ha2)
    exact eb_num 1
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha1 ha2)
    have hnx := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f2, onBytes_bytes, onNat_nat, hgh, ↓reduceIte]; rfl)
    have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
      (by simp only [g_f6, onBytes_bytes, onNat_nat, hgh, ↓reduceIte]; rfl)
    have hbad := eb_or (eb_or (eb_or (eb_le hnx ha1) (eb_gt hnx ha2)) (eb_lt hce ha1)) (eb_gt hce hnx)
    by_cases hb : lineNextR s p gHi ≤ p ∨ lineNextR s p gHi > gHi ∨ lineCendR s p gHi < p ∨ lineCendR s p gHi > lineNextR s p gHi
    · simp only [hb, ↓reduceDIte]
      have hbt : (((decide (lineNextR s p gHi ≤ p) || decide (lineNextR s p gHi > gHi)) || decide (lineCendR s p gHi < p)) || decide (lineCendR s p gHi > lineNextR s p gHi)) = true := by
        rcases hb with h | h | h | h <;> simp [h]
      apply eb_ite_true (by simpa [hbt] using hbad)
      exact eb_num 0
    · simp only [hb, ↓reduceDIte]
      have hb1 : ¬ (lineNextR s p gHi ≤ p) := fun h => hb (Or.inl h)
      have hb2 : ¬ (lineNextR s p gHi > gHi) := fun h => hb (Or.inr (Or.inl h))
      have hb3 : ¬ (lineCendR s p gHi < p) := fun h => hb (Or.inr (Or.inr (Or.inl h)))
      have hb4 : ¬ (lineCendR s p gHi > lineNextR s p gHi) := fun h => hb (Or.inr (Or.inr (Or.inr h)))
      have hbf : (((decide (lineNextR s p gHi ≤ p) || decide (lineNextR s p gHi > gHi)) || decide (lineCendR s p gHi < p)) || decide (lineCendR s p gHi > lineNextR s p gHi)) = false := by
        simp [hb1, hb2, hb3, hb4]
      apply eb_ite_false (by simpa [hbf] using hbad)
      have hasc := eb_ext_g "f48" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons hce el_nil)))
        (by simp only [g_f48, onBytes_bytes, onNat_nat]; rfl)
      by_cases ha0_ : lineAsciiOk s p (lineCendR s p gHi) = 0
      · simp only [ha0_, ↓reduceIte]
        apply eb_ite_true (by simpa [ha0_] using eb_eq hasc (eb_num 0))
        exact eb_num 0
      · simp only [ha0_, ↓reduceIte]
        apply eb_ite_false (by simpa [ha0_] using eb_eq hasc (eb_num 0))
        have hq := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons ha1 (el_cons hce el_nil)))
          (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
        by_cases hqc : skipSp s p (lineCendR s p gHi) ≥ lineCendR s p gHi
        · simp only [hqc, ↓reduceIte]
          apply eb_ite_true (by simpa [hqc] using eb_ge hq hce)
          exact eb_ext_self "f49" (by decide)
            (el_cons ha0 (el_cons hnx (el_cons ha2 el_nil)))
            (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, by omega⟩])
        · simp only [hqc, ↓reduceIte]
          apply eb_ite_false (by simpa [hqc] using eb_ge hq hce)
          have hrc := eb_ext_g "f43" (by decide) (by decide) (by decide) rfl
            (el_cons ha0 (el_cons ha1 (el_cons hce el_nil)))
            (by simp only [g_f43, onBytes_bytes, onNat_nat]; rfl)
          by_cases hrc0 : rLineCols s p (lineCendR s p gHi) = 0
          · simp only [hrc0, ↓reduceIte]
            apply eb_ite_true (by simpa [hrc0] using eb_eq hrc (eb_num 0))
            exact eb_num 0
          · simp only [hrc0, ↓reduceIte]
            apply eb_ite_false (by simpa [hrc0] using eb_eq hrc (eb_num 0))
            exact eb_ext_self "f49" (by decide)
              (el_cons ha0 (el_cons hnx (el_cons ha2 el_nil)))
              (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, by omega⟩])
termination_by gHi - p

theorem vc_f49 {ds : List Def} (sh : Shape ds) : ValidCall ds "f49" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f49) rfl] at hs
  match vs with
  | [v0, v1, v2] =>
    dsimp only [g_f49] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨p, rfl, h2⟩ := onNat_elim h1
    obtain ⟨gHi, rfl, h3⟩ := onNat_elim h2
    split at h3
    · rename_i hgh; injection h3 with hv; subst hv; exact f49_gives sh s p gHi hgh hargs
    · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g_f49] at hs; contradiction

private theorem f39_gives {ds : List Def} (sh : Shape ds)
    (s : List Nat) (gLo gHi p pHi ph ns nt mc w : Nat) (hgh : gHi ≤ s.length) (hph : pHi ≤ s.length) :
    ∀ {env args}, Values ds env args [.bytes s, .int gLo, .int gHi, .int p, .int pHi, .int ph, .int ns, .int nt, .int mc, .int w] →
      Value ds env (.call "f39" args) (.int (proofScanR s gLo gHi p pHi ph ns nt mc w)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f39 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
        onBytes v0 fun s' => onNat v1 fun gLo' => onNat v2 fun gHi' => onNat v3 fun p' => onNat v4 fun pHi' =>
        onNat v5 fun ph' => onNat v6 fun ns' => onNat v7 fun nt' => onNat v8 fun mc' => onNat v9 fun w' =>
          if _ : gHi' ≤ s'.length ∧ pHi' ≤ s'.length ∧ pHi' - p' < pHi - p then
            some (.int (proofScanR s' gLo' gHi' p' pHi' ph' ns' nt' mc' w'))
          else none
    | _ => none
  let F := ext (only ["f2", "f6", "f24", "f25", "f40", "f41", "f43", "f45", "f48"]) "f39" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vc_f2 sh
    · exact vc_f6 sh
    · exact vc_f24 sh
    · exact vc_f25 sh
    · exact vc_f40 sh
    · exact vc_f41 sh
    · exact vc_f43 sh
    · exact vc_f45 sh
    · exact vc_f48 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨gLo', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨gHi', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨p', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨pHi', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨ph', rfl, hg6⟩ := onNat_elim hg5
      obtain ⟨ns', rfl, hg7⟩ := onNat_elim hg6
      obtain ⟨nt', rfl, hg8⟩ := onNat_elim hg7
      obtain ⟨mc', rfl, hg9⟩ := onNat_elim hg8
      obtain ⟨w', rfl, hg10⟩ := onNat_elim hg9
      split at hg10
      · rename_i hlt; injection hg10 with hv; subst hv
        exact f39_gives sh s' gLo' gHi' p' pHi' ph' ns' nt' mc' w' hlt.1 hlt.2.1 ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f39]; rw [proofScanR]
  let env0 : List (String × Val) :=
    [("a0", .bytes s), ("a1", .int gLo), ("a2", .int gHi), ("a3", .int p), ("a4", .int pHi),
     ("a5", .int ph), ("a6", .int ns), ("a7", .int nt), ("a8", .int mc), ("a9", .int w)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int gLo) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int gHi) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int p) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int pHi) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int ph) := rfl
  have ha6 : evalBody F env0 (v "a6") = some (.int ns) := rfl
  have ha7 : evalBody F env0 (v "a7") = some (.int nt) := rfl
  have ha8 : evalBody F env0 (v "a8") = some (.int mc) := rfl
  have ha9 : evalBody F env0 (v "a9") = some (.int w) := rfl
  change evalBody F env0 _ = _
  have hsum := eb_add ha6 ha7
  by_cases hge : p ≥ pHi
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha3 ha4)
    have hfin := eb_and (eb_and (eb_eq ha5 (eb_num 2)) (eb_ge ha6 (eb_num 1))) (eb_le hsum (eb_num 256))
    by_cases hf : ph = 2 ∧ ns ≥ 1 ∧ ns + nt ≤ 256
    · simp only [hf, and_self, ↓reduceIte]
      have ht : ((decide (ph = 2) && decide (1 ≤ ns)) && decide (ns + nt ≤ 256)) = true := by
        simp [hf.1, hf.2.1, hf.2.2]
      apply eb_ite_true (by simpa [ht] using hfin)
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte]; exact eb_ite_true (by simpa [hw0] using eb_eq ha9 (eb_num 0)) (eb_num 1)
      · simp only [hw0, ↓reduceIte]; apply eb_ite_false (by simpa [hw0] using eb_eq ha9 (eb_num 0))
        by_cases hw1 : w = 1
        · simp only [hw1, ↓reduceIte]; exact eb_ite_true (by simpa [hw1] using eb_eq ha9 (eb_num 1)) ha6
        · simp only [hw1, ↓reduceIte]; apply eb_ite_false (by simpa [hw1] using eb_eq ha9 (eb_num 1))
          by_cases hw2 : w = 2
          · simp only [hw2, ↓reduceIte]; exact eb_ite_true (by simpa [hw2] using eb_eq ha9 (eb_num 2)) ha7
          · simp only [hw2, ↓reduceIte]; exact eb_ite_false (by simpa [hw2] using eb_eq ha9 (eb_num 2)) ha8
    · simp only [hf, ↓reduceIte]
      have hff : ((decide (ph = 2) && decide (1 ≤ ns)) && decide (ns + nt ≤ 256)) = false := by
        by_cases a : ph = 2 <;> by_cases b_ : 1 ≤ ns <;> by_cases c_ : ns + nt ≤ 256 <;> simp_all
      apply eb_ite_false (by simpa [hff] using hfin)
      exact eb_num 0
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha3 ha4)
    have hnx := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha3 (el_cons ha4 el_nil)))
      (by simp only [g_f2, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    have hce := eb_ext_g "f6" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha3 (el_cons ha4 el_nil)))
      (by simp only [g_f6, onBytes_bytes, onNat_nat, hph, ↓reduceIte]; rfl)
    have hbad := eb_or (eb_or (eb_or (eb_le hnx ha3) (eb_gt hnx ha4)) (eb_lt hce ha3)) (eb_gt hce hnx)
    by_cases hb : lineNextR s p pHi ≤ p ∨ lineNextR s p pHi > pHi ∨ lineCendR s p pHi < p ∨ lineCendR s p pHi > lineNextR s p pHi
    · simp only [hb, ↓reduceDIte]
      have hbt : (((decide (lineNextR s p pHi ≤ p) || decide (lineNextR s p pHi > pHi)) || decide (lineCendR s p pHi < p)) || decide (lineCendR s p pHi > lineNextR s p pHi)) = true := by
        rcases hb with h | h | h | h <;> simp [h]
      apply eb_ite_true (by simpa [hbt] using hbad)
      exact eb_num 0
    · simp only [hb, ↓reduceDIte]
      have hb1 : ¬ (lineNextR s p pHi ≤ p) := fun h => hb (Or.inl h)
      have hb2 : ¬ (lineNextR s p pHi > pHi) := fun h => hb (Or.inr (Or.inl h))
      have hb3 : ¬ (lineCendR s p pHi < p) := fun h => hb (Or.inr (Or.inr (Or.inl h)))
      have hb4 : ¬ (lineCendR s p pHi > lineNextR s p pHi) := fun h => hb (Or.inr (Or.inr (Or.inr h)))
      have hbf : (((decide (lineNextR s p pHi ≤ p) || decide (lineNextR s p pHi > pHi)) || decide (lineCendR s p pHi < p)) || decide (lineCendR s p pHi > lineNextR s p pHi)) = false := by
        simp [hb1, hb2, hb3, hb4]
      apply eb_ite_false (by simpa [hbf] using hbad)
      have hasc := eb_ext_g "f48" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha3 (el_cons hce el_nil)))
        (by simp only [g_f48, onBytes_bytes, onNat_nat]; rfl)
      by_cases ha0_ : lineAsciiOk s p (lineCendR s p pHi) = 0
      · simp only [ha0_, ↓reduceIte]
        apply eb_ite_true (by simpa [ha0_] using eb_eq hasc (eb_num 0))
        exact eb_num 0
      · simp only [ha0_, ↓reduceIte]
        apply eb_ite_false (by simpa [ha0_] using eb_eq hasc (eb_num 0))
        have hq := eb_ext_g "f25" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons ha3 (el_cons hce el_nil)))
          (by simp only [g_f25, onBytes_bytes, onNat_nat]; rfl)
        have hbl := eb_or (eb_lt hq ha3) (eb_ge hq hce)
        by_cases hblank : skipSp s p (lineCendR s p pHi) < p ∨ skipSp s p (lineCendR s p pHi) ≥ lineCendR s p pHi
        · simp only [hblank, ↓reduceIte]
          apply eb_ite_true (by simpa [or_decide_true hblank] using hbl)
          exact eb_ext_self "f39" (by decide)
            (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons hnx (el_cons ha4 (el_cons ha5 (el_cons ha6 (el_cons ha7 (el_cons ha8 (el_cons ha9 el_nil))))))))))
            (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, hph, by omega⟩])
        · simp only [hblank, ↓reduceIte]
          apply eb_ite_false (by simpa [or_decide_false hblank] using hbl)
          by_cases hph2 : ph = 2
          · simp only [hph2, ↓reduceIte]
            apply eb_ite_true (by simpa [hph2] using eb_eq ha5 (eb_num 2))
            exact eb_num 0
          · simp only [hph2, ↓reduceIte]
            apply eb_ite_false (by simpa [hph2] using eb_eq ha5 (eb_num 2))
            have hte := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl
              (el_cons ha0 (el_cons hq (el_cons hce el_nil)))
              (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
            by_cases hte1 : tokEnd s (skipSp s p (lineCendR s p pHi)) (lineCendR s p pHi) ≠ skipSp s p (lineCendR s p pHi) + 1
            · rw [if_pos hte1]
              have hne_t : decide (tokEnd s (skipSp s p (lineCendR s p pHi)) (lineCendR s p pHi) ≠ skipSp s p (lineCendR s p pHi) + 1) = true :=
                decide_eq_true hte1
              apply eb_ite_true (by rw [← hne_t]; exact eb_ne hte (eb_add hq (eb_num 1)))
              exact eb_num 0
            · rw [if_neg hte1]
              have hne_f : decide (tokEnd s (skipSp s p (lineCendR s p pHi)) (lineCendR s p pHi) ≠ skipSp s p (lineCendR s p pHi) + 1) = false :=
                decide_eq_false hte1
              apply eb_ite_false (by rw [← hne_f]; exact eb_ne hte (eb_add hq (eb_num 1)))
              have hqlt : skipSp s p (lineCendR s p pHi) < s.length := by omega
              have hix := eb_idx_get ha0 hq hqlt
              rw [byteAt_eq_getElem s (skipSp s p (lineCendR s p pHi)) hqlt]
              by_cases hr : s[skipSp s p (lineCendR s p pHi)] = 114
              · simp only [hr, ↓reduceIte]
                apply eb_ite_true (by simpa [hr] using eb_eq hix (eb_num 114))
                have hrb := eb_or (eb_ne ha5 (eb_num 0)) (eb_ge hsum (eb_num 256))
                by_cases hrb_ : ph ≠ 0 ∨ ns + nt ≥ 256
                · simp only [hrb_, ↓reduceIte]
                  have hbt : (!decide (ph = 0) || decide (256 ≤ ns + nt)) = true := by
                    rcases hrb_ with h1 | h2
                    · simp [h1]
                    · simp [h2]
                  apply eb_ite_true (by simpa [hbt] using hrb)
                  exact eb_num 0
                · simp only [hrb_, ↓reduceIte]
                  have h1 : ph = 0 := Decidable.byContradiction fun h => hrb_ (Or.inl h)
                  have h2 : ¬ (256 ≤ ns + nt) := fun h => hrb_ (Or.inr h)
                  have hbf : (!decide (ph = 0) || decide (256 ≤ ns + nt)) = false := by simp [h1, h2]
                  apply eb_ite_false (by simpa [hbf] using hrb)
                  have hrc := eb_ext_g "f43" (by decide) (by decide) (by decide) rfl
                    (el_cons ha0 (el_cons ha3 (el_cons hce el_nil)))
                    (by simp only [g_f43, onBytes_bytes, onNat_nat]; rfl)
                  by_cases hrc0 : rLineCols s p (lineCendR s p pHi) = 0
                  · simp only [hrc0, ↓reduceIte]
                    apply eb_ite_true (by simpa [hrc0] using eb_eq hrc (eb_num 0))
                    exact eb_num 0
                  · simp only [hrc0, ↓reduceIte]
                    apply eb_ite_false (by simpa [hrc0] using eb_eq hrc (eb_num 0))
                    have hrig := eb_ext_g "f45" (by decide) (by decide) (by decide) rfl
                      (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons hce el_nil)))))
                      (by simp only [g_f45, onBytes_bytes, onNat_nat, hgh, ↓reduceIte]; rfl)
                    by_cases hrig0 : rowInGivenR s gLo gHi p (lineCendR s p pHi) = 0
                    · simp only [hrig0, ↓reduceIte]
                      apply eb_ite_true (by simpa [hrig0] using eb_eq hrig (eb_num 0))
                      exact eb_num 0
                    · simp only [hrig0, ↓reduceIte]
                      apply eb_ite_false (by simpa [hrig0] using eb_eq hrig (eb_num 0))
                      have hmc : evalBody F env0 (ite_ (b ">" (c "f43" [v "a0", v "a3", c "f6" [v "a0", v "a3", v "a4"]]) (v "a8"))
                          (c "f43" [v "a0", v "a3", c "f6" [v "a0", v "a3", v "a4"]]) (v "a8")) =
                          some (.int ((if rLineCols s p (lineCendR s p pHi) > mc then rLineCols s p (lineCendR s p pHi) else mc : Nat) : Int)) := by
                        by_cases hgt : rLineCols s p (lineCendR s p pHi) > mc
                        · simp only [hgt, ↓reduceIte]; exact eb_ite_true (by simpa [hgt] using eb_gt hrc ha8) hrc
                        · simp only [hgt, ↓reduceIte]; exact eb_ite_false (by simpa [hgt] using eb_gt hrc ha8) ha8
                      exact eb_ext_self "f39" (by decide)
                        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons hnx (el_cons ha4 (el_cons (eb_num 0) (el_cons (eb_add ha6 (eb_num 1)) (el_cons ha7 (el_cons hmc (el_cons ha9 el_nil))))))))))
                        (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, hph, by omega⟩])
              · simp only [hr, ↓reduceIte]
                apply eb_ite_false (by simpa [hr] using eb_eq hix (eb_num 114))
                by_cases hs_ : s[skipSp s p (lineCendR s p pHi)] = 115
                · simp only [hs_, ↓reduceIte]
                  apply eb_ite_true (by simpa [hs_] using eb_eq hix (eb_num 115))
                  have hsb := eb_or (eb_eq ha6 (eb_num 0)) (eb_ge hsum (eb_num 256))
                  by_cases hsb_ : ns = 0 ∨ ns + nt ≥ 256
                  · simp only [hsb_, ↓reduceIte]
                    apply eb_ite_true (by simpa [or_decide_true hsb_] using hsb)
                    exact eb_num 0
                  · simp only [hsb_, ↓reduceIte]
                    apply eb_ite_false (by simpa [or_decide_false hsb_] using hsb)
                    have hsv := eb_ext_g "f41" (by decide) (by decide) (by decide) rfl
                      (el_cons ha0 (el_cons ha3 (el_cons hce (el_cons hsum el_nil))))
                      (by simp only [g_f41, onBytes_bytes, onNat_nat]; rfl)
                    by_cases hsv0 : sLineValid s p (lineCendR s p pHi) (ns + nt) = 0
                    · simp only [hsv0, ↓reduceIte]
                      apply eb_ite_true (by simpa [hsv0] using eb_eq hsv (eb_num 0))
                      exact eb_num 0
                    · simp only [hsv0, ↓reduceIte]
                      apply eb_ite_false (by simpa [hsv0] using eb_eq hsv (eb_num 0))
                      exact eb_ext_self "f39" (by decide)
                        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons hnx (el_cons ha4 (el_cons (eb_num 1) (el_cons ha6 (el_cons (eb_add ha7 (eb_num 1)) (el_cons ha8 (el_cons ha9 el_nil))))))))))
                        (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, hph, by omega⟩])
                · simp only [hs_, ↓reduceIte]
                  apply eb_ite_false (by simpa [hs_] using eb_eq hix (eb_num 115))
                  by_cases hq113 : s[skipSp s p (lineCendR s p pHi)] = 113
                  · simp only [hq113, ↓reduceIte]
                    apply eb_ite_true (by simpa [hq113] using eb_eq hix (eb_num 113))
                    have hqv := eb_ext_g "f40" (by decide) (by decide) (by decide) rfl
                      (el_cons ha0 (el_cons ha3 (el_cons hce el_nil)))
                      (by simp only [g_f40, onBytes_bytes, onNat_nat]; rfl)
                    have hqb := eb_or (eb_eq ha6 (eb_num 0)) (eb_eq hqv (eb_num 0))
                    by_cases hqb_ : ns = 0 ∨ qLineValid s p (lineCendR s p pHi) = 0
                    · simp only [hqb_, ↓reduceIte]
                      apply eb_ite_true (by simpa [or_decide_true hqb_] using hqb)
                      exact eb_num 0
                    · simp only [hqb_, ↓reduceIte]
                      apply eb_ite_false (by simpa [or_decide_false hqb_] using hqb)
                      exact eb_ext_self "f39" (by decide)
                        (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons hnx (el_cons ha4 (el_cons (eb_num 2) (el_cons ha6 (el_cons ha7 (el_cons ha8 (el_cons ha9 el_nil))))))))))
                        (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos ⟨hgh, hph, by omega⟩])
                  · simp only [hq113, ↓reduceIte]
                    apply eb_ite_false (by simpa [hq113] using eb_eq hix (eb_num 113))
                    exact eb_num 0
termination_by pHi - p

theorem vc_f39 {ds : List Def} (sh : Shape ds) : ValidCall ds "f39" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f39) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] =>
    dsimp only [g_f39] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨gLo, rfl, h2⟩ := onNat_elim h1
    obtain ⟨gHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨p, rfl, h4⟩ := onNat_elim h3
    obtain ⟨pHi, rfl, h5⟩ := onNat_elim h4
    obtain ⟨ph, rfl, h6⟩ := onNat_elim h5
    obtain ⟨ns, rfl, h7⟩ := onNat_elim h6
    obtain ⟨nt, rfl, h8⟩ := onNat_elim h7
    obtain ⟨mc, rfl, h9⟩ := onNat_elim h8
    obtain ⟨w, rfl, h10⟩ := onNat_elim h9
    split at h10
    · rename_i hgp; injection h10 with hv; subst hv
      exact f39_gives sh s gLo gHi p pHi ph ns nt mc w hgp.1 hgp.2 hargs
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f39] at hs; contradiction

theorem vc_f7 {ds : List Def} (sh : Shape ds) : ValidCall ds "f7" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f7) rfl] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    dsimp only [g_f7] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨gLo, rfl, h2⟩ := onNat_elim h1
    obtain ⟨gHi, rfl, h3⟩ := onNat_elim h2
    obtain ⟨pLo, rfl, h4⟩ := onNat_elim h3
    obtain ⟨pHi, rfl, h5⟩ := onNat_elim h4
    split at h5
    · rename_i hgp; injection h5 with hv; subst hv
      apply (Value.call (by decide) (by decide) (sh.find def_f7 (by simp [expectedDefs])) rfl hargs _).mpr
      let F := only ["f8", "f39", "f49"]
      have hF : OracleOk ds F := only_ok fun f hf => by
        simp at hf; rcases hf with rfl | rfl | rfl
        · exact vc_f8 sh
        · exact vc_f39 sh
        · exact vc_f49 sh
      apply evalBody_sound hF
      dsimp only [def_f7, refutesRange]
      let env0 : List (String × Val) :=
        [("a0", .bytes s), ("a1", .int gLo), ("a2", .int gHi), ("a3", .int pLo), ("a4", .int pHi)]
      have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
      have ha1 : evalBody F env0 (v "a1") = some (.int gLo) := rfl
      have ha2 : evalBody F env0 (v "a2") = some (.int gHi) := rfl
      have ha3 : evalBody F env0 (v "a3") = some (.int pLo) := rfl
      have ha4 : evalBody F env0 (v "a4") = some (.int pHi) := rfl
      change evalBody F env0 _ = _
      have hgv := eb_g "f49" (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil)))
        (by simp only [g_f49, onBytes_bytes, onNat_nat, hgp.1, ↓reduceIte]; rfl)
      by_cases hgv0 : givenValidR s gLo gHi = 0
      · simp only [hgv0, ↓reduceIte]
        apply eb_ite_true (by simpa [hgv0] using eb_eq hgv (eb_num 0))
        exact eb_num 0
      · simp only [hgv0, ↓reduceIte]
        apply eb_ite_false (by simpa [hgv0] using eb_eq hgv (eb_num 0))
        have hps0 := eb_g "f39" (by decide) (by decide) rfl
          (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) el_nil))))))))))
          (by simp only [g_f39, onBytes_bytes, onNat_nat, hgp.1, hgp.2, and_self, ↓reduceIte]; rfl)
        by_cases hp0 : proofScanR s gLo gHi pLo pHi 0 0 0 0 0 = 0
        · simp only [hp0, ↓reduceIte]
          apply eb_ite_true (by simpa [hp0] using eb_eq hps0 (eb_num 0))
          exact eb_num 0
        · simp only [hp0, ↓reduceIte]
          apply eb_ite_false (by simpa [hp0] using eb_eq hps0 (eb_num 0))
          have hns := eb_g "f39" (by decide) (by decide) rfl
            (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 1) el_nil))))))))))
            (by simp only [g_f39, onBytes_bytes, onNat_nat, hgp.1, hgp.2, and_self, ↓reduceIte]; rfl)
          have hnt := eb_g "f39" (by decide) (by decide) rfl
            (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 2) el_nil))))))))))
            (by simp only [g_f39, onBytes_bytes, onNat_nat, hgp.1, hgp.2, and_self, ↓reduceIte]; rfl)
          have hmc := eb_g "f39" (by decide) (by decide) rfl
            (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons ha4 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 3) el_nil))))))))))
            (by simp only [g_f39, onBytes_bytes, onNat_nat, hgp.1, hgp.2, and_self, ↓reduceIte]; rfl)
          have htot := eb_add hns hnt
          have hbd := eb_or (eb_or (eb_or (eb_gt hns (eb_num 256)) (eb_gt hnt (eb_num 256))) (eb_gt htot (eb_num 256))) (eb_gt hmc (eb_num 1048576))
          let ns := proofScanR s gLo gHi pLo pHi 0 0 0 0 1
          let nt := proofScanR s gLo gHi pLo pHi 0 0 0 0 2
          let mc := proofScanR s gLo gHi pLo pHi 0 0 0 0 3
          by_cases hlim : ns > 256 ∨ nt > 256 ∨ ns + nt > 256 ∨ mc > 1048576
          · rw [if_pos hlim]
            have hbt : (((decide (256 < ns) || decide (256 < nt)) || decide (256 < ns + nt)) || decide (1048576 < mc)) = true := by
              rcases hlim with h | h | h | h <;> simp [h]
            apply eb_ite_true (by rw [← hbt]; exact hbd)
            exact eb_num 0
          · rw [if_neg hlim]
            have hl1 : ¬ (256 < ns) := fun h => hlim (Or.inl h)
            have hl2 : ¬ (256 < nt) := fun h => hlim (Or.inr (Or.inl h))
            have hl3 : ¬ (256 < ns + nt) := fun h => hlim (Or.inr (Or.inr (Or.inl h)))
            have hl4 : ¬ (1048576 < mc) := fun h => hlim (Or.inr (Or.inr (Or.inr h)))
            have hbf : (((decide (256 < ns) || decide (256 < nt)) || decide (256 < ns + nt)) || decide (1048576 < mc)) = false := by
              simp [hl1, hl2, hl3, hl4]
            apply eb_ite_false (by rw [← hbf]; exact hbd)
            exact eb_g "f8" (by decide) (by decide) rfl
              (el_cons ha0 (el_cons ha3 (el_cons ha4 (el_cons hns (el_cons htot (el_cons (eb_num 0) (el_cons hmc el_nil)))))))
              (by simp only [g_f8, onBytes_bytes, onNat_nat, hgp.2, ↓reduceIte])
    · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f7] at hs; contradiction

private theorem f1_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (pos : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int pos] →
      Value ds env (.call "f1" args) (.int (streamRefutesAt s pos)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f1 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1] => onBytes v0 fun s' => onNat v1 fun pos' =>
        if _ : s'.length - pos' < s.length - pos then some (.int (streamRefutesAt s' pos')) else none
    | _ => none
  let F := ext (only ["f2", "f4", "f7"]) "f1" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f2 sh
    · exact vc_f4 sh
    · exact vc_f7 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨pos', rfl, hg2⟩ := onNat_elim hg1
      split at hg2
      · rename_i hlt; injection hg2 with hv; subst hv; exact f1_gives sh s' pos' ha'
      · contradiction
    | [] | [_] | _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f1]; rw [streamRefutesAt]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int pos)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pos) := rfl
  have hlen := eb_len ha0
  change evalBody F env0 _ = _
  by_cases hge : pos ≥ s.length
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_true (by simpa [hge] using eb_ge ha1 hlen)
    exact eb_num 0
  · simp only [hge, ↓reduceDIte]
    apply eb_ite_false (by simpa [hge] using eb_ge ha1 hlen)
    have hsep := eb_ext_g "f4" (by decide) (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons hlen (el_cons (eb_num 45) el_nil))))
      (by simp only [g_f4, onBytes_bytes, onNat_nat, Nat.le_refl, ↓reduceIte]; rfl)
    have hsep_b := eb_or (eb_lt hsep ha1) (eb_ge hsep hlen)
    by_cases hsb : findSepR s pos s.length 45 < pos ∨ findSepR s pos s.length 45 ≥ s.length
    · simp only [hsb, ↓reduceDIte]
      apply eb_ite_true (by simpa [or_decide_true hsb] using hsep_b)
      exact eb_num 0
    · simp only [hsb, ↓reduceDIte]
      apply eb_ite_false (by simpa [or_decide_false hsb] using hsep_b)
      have hplo := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
        (el_cons ha0 (el_cons hsep (el_cons hlen el_nil)))
        (by simp only [g_f2, onBytes_bytes, onNat_nat, Nat.le_refl, ↓reduceIte]; rfl)
      have hplo_b := eb_or (eb_le hplo hsep) (eb_gt hplo hlen)
      by_cases hpb : lineNextR s (findSepR s pos s.length 45) s.length ≤ findSepR s pos s.length 45 ∨
                     lineNextR s (findSepR s pos s.length 45) s.length > s.length
      · simp only [hpb, ↓reduceDIte]
        apply eb_ite_true (by simpa [or_decide_true hpb] using hplo_b)
        exact eb_num 0
      · simp only [hpb, ↓reduceDIte]
        apply eb_ite_false (by simpa [or_decide_false hpb] using hplo_b)
        have heq := eb_ext_g "f4" (by decide) (by decide) (by decide) rfl
          (el_cons ha0 (el_cons hplo (el_cons hlen (el_cons (eb_num 61) el_nil))))
          (by simp only [g_f4, onBytes_bytes, onNat_nat, Nat.le_refl, ↓reduceIte]; rfl)
        have heq_b := eb_or (eb_lt heq hplo) (eb_gt heq hlen)
        by_cases heb : findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61 <
                         lineNextR s (findSepR s pos s.length 45) s.length ∨
                       findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61 > s.length
        · simp only [heb, ↓reduceDIte]
          apply eb_ite_true (by simpa [or_decide_true heb] using heq_b)
          exact eb_num 0
        · simp only [heb, ↓reduceDIte]
          apply eb_ite_false (by simpa [or_decide_false heb] using heq_b)
          have hgh : findSepR s pos s.length 45 ≤ s.length := by omega
          have hph : findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61 ≤ s.length := by omega
          have hrr := eb_ext_g "f7" (by decide) (by decide) (by decide) rfl
            (el_cons ha0 (el_cons ha1 (el_cons hsep (el_cons hplo (el_cons heq el_nil)))))
            (by simp only [g_f7, onBytes_bytes, onNat_nat, hgh, hph, and_self, ↓reduceIte]; rfl)
          by_cases hrr0 : refutesRange s pos (findSepR s pos s.length 45)
                            (lineNextR s (findSepR s pos s.length 45) s.length)
                            (findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61) = 0
          · simp only [hrr0, ↓reduceIte]
            apply eb_ite_true (by simpa [hrr0] using eb_eq hrr (eb_num 0))
            exact eb_num 0
          · simp only [hrr0, ↓reduceIte]
            apply eb_ite_false (by simpa [hrr0] using eb_eq hrr (eb_num 0))
            by_cases hend : findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61 ≥ s.length
            · simp only [hend, ↓reduceDIte]
              apply eb_ite_true (by simpa [hend] using eb_ge heq hlen)
              exact eb_num 1
            · simp only [hend, ↓reduceDIte]
              apply eb_ite_false (by simpa [hend] using eb_ge heq hlen)
              have hnx := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl
                (el_cons ha0 (el_cons heq (el_cons hlen el_nil)))
                (by simp only [g_f2, onBytes_bytes, onNat_nat, Nat.le_refl, ↓reduceIte]; rfl)
              have hnx_b := eb_or (eb_le hnx heq) (eb_ge hnx hlen)
              by_cases hnb : lineNextR s (findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61) s.length ≤
                               findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61 ∨
                             lineNextR s (findSepR s (lineNextR s (findSepR s pos s.length 45) s.length) s.length 61) s.length ≥ s.length
              · simp only [hnb, ↓reduceDIte]
                apply eb_ite_true (by simpa [or_decide_true hnb] using hnx_b)
                exact eb_num 0
              · simp only [hnb, ↓reduceDIte]
                apply eb_ite_false (by simpa [or_decide_false hnb] using hnx_b)
                exact eb_ext_self "f1" (by decide)
                  (el_cons ha0 (el_cons hnx el_nil))
                  (by simp only [g, onBytes_bytes, onNat_nat]; rw [dif_pos (by omega)])
termination_by s.length - pos

theorem vc_f1 {ds : List Def} (sh : Shape ds) : ValidCall ds "f1" := by
  intro vs val hs env args hargs
  rw [eb_lookup (g := g_f1) rfl] at hs
  match vs with
  | [v0, v1] =>
    dsimp only [g_f1] at hs
    obtain ⟨s, rfl, h1⟩ := onBytes_elim hs
    obtain ⟨pos, rfl, h2⟩ := onNat_elim h1
    injection h2 with hv; subst hv
    exact f1_gives sh s pos hargs
  | [] | [_] | _ :: _ :: _ :: _ => dsimp only [g_f1] at hs; contradiction

theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {a : SExpr} {s : List Nat}
    (ha : Value ds env a (.bytes s)) :
    Value ds env (.call "f0" (.cons a .nil)) (.bytes (streamTag s)) := by
  apply (Value.call (by decide) (by decide) (sh.find def_f0 (by simp [expectedDefs])) rfl
    (Values.cons ha Values.nil) _).mpr
  dsimp only [def_f0, argList, streamTag]
  apply Value.list (vals := [.int ((if streamRefutesAt s 0 = 1 then 1 else 0 : Nat) : Int)]) _
    (by simp [asList])
  apply Values.cons _ Values.nil
  have h1 : Value ds [("a0", .bytes s)] (c "f1" [v "a0", n 0]) (.int (streamRefutesAt s 0)) :=
    f1_gives sh s 0 (Values.cons (Value.name rfl) (Values.cons (Value.num (Int.natCast_nonneg 0)) Values.nil))
  have hcmp : Value ds [("a0", .bytes s)] (b "==" (c "f1" [v "a0", n 0]) (n 1)) (.bool (decide (streamRefutesAt s 0 = 1))) :=
    Value.bin h1 (Value.num (Int.natCast_nonneg 1)) (by by_cases h : streamRefutesAt s 0 = 1 <;> simp [binop, h]; omega)
  by_cases hsr : streamRefutesAt s 0 = 1
  · simp only [hsr, ↓reduceIte]
    exact (Value.ifx (by simpa [hsr] using hcmp) _).mpr (Value.num (Int.natCast_nonneg 1))
  · simp only [hsr, ↓reduceIte]
    exact (Value.ifx (by simpa [hsr] using hcmp) _).mpr (Value.num (Int.natCast_nonneg 0))

theorem verdict_line_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {a : SExpr} {t : List Nat}
    (ht : 0 < t.length) (ha : Value ds env a (.bytes t)) :
    Value ds env (.call "verdict_line" (.cons a .nil)) (.bytes (verdictLine t)) := by
  apply (Value.call (by decide) (by decide) (sh.find def_verdict_line (by simp [expectedDefs])) rfl
    (Values.cons ha Values.nil) _).mpr
  dsimp only [def_verdict_line, argList, verdictLine]
  apply Value.list (vals := [.int ((if byteAt t 0 = 1 then 49 else 48 : Nat) : Int), .int (10 : Nat)]) _
    (by simp [asList])
  apply Values.cons _ (Values.cons (Value.num (Int.natCast_nonneg 10)) Values.nil)
  have hix : Value ds [("a0", .bytes t)] (idx (v "a0") (n 0)) (.int (byteAt t 0)) := by
    rw [byteAt_eq_getElem t 0 ht]
    exact Value.index (Value.name rfl) (Value.num (Int.natCast_nonneg 0)) (Int.natCast_nonneg 0)
      (by simp [List.getElem?_eq_getElem ht])
  have hcmp : Value ds [("a0", .bytes t)] (b "==" (idx (v "a0") (n 0)) (n 1)) (.bool (decide (byteAt t 0 = 1))) :=
    Value.bin hix (Value.num (Int.natCast_nonneg 1)) (by by_cases h : byteAt t 0 = 1 <;> simp [binop, h]; omega)
  by_cases h1 : byteAt t 0 = 1
  · simp only [h1, ↓reduceIte]
    exact (Value.ifx (by simpa [h1] using hcmp) _).mpr (Value.num (Int.natCast_nonneg 49))
  · simp only [h1, ↓reduceIte]
    exact (Value.ifx (by simpa [h1] using hcmp) _).mpr (Value.num (Int.natCast_nonneg 48))

theorem verdict_gives {ds : List Def} (sh : Shape ds) (s : List Nat) :
    Value ds [("stdin", .bytes s)]
      (.call "verdict_line" (.cons (.call "f0" (.cons (.name "stdin") .nil)) .nil))
      (.bytes (verdictLine (streamTag s))) :=
  verdict_line_gives sh (by simp [streamTag]) (f0_gives sh (Value.name rfl))

end ArithExecBridge
