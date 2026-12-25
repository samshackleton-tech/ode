import RefuteLines

/-!
# Soundness of `givenValid`, `rowInGiven`, and `proofScan`
-/

namespace RefuteMath
open Ode.Arithmetic

attribute [-simp] List.getD_eq_getElem?_getD

theorem givenValid_sound (g : List Nat) (p : Nat) (hok : givenValid g p = 1) :
    ∃ lines gs,
      splitLinesBytes g p = some lines ∧
      parseGivenLines lines = some gs := by
  rw [givenValid] at hok
  by_cases hp : p ≥ g.length
  · refine ⟨[], [], ?_, rfl⟩
    rw [splitLinesBytes]; simp only [show ¬(p < g.length) by omega, ↓reduceIte]
  · simp only [hp, ↓reduceIte] at hok
    have hp_lt : p < g.length := by omega
    by_cases hbd : lineNext g p ≤ p ∨ lineNext g p > g.length ∨ lineCend g p < p ∨ lineCend g p > lineNext g p
    · simp [hbd] at hok
    · simp only [hbd, ↓reduceIte] at hok
      have hbd_ok : p < lineNext g p ∧ lineNext g p ≤ g.length ∧ p ≤ lineCend g p ∧ lineCend g p ≤ lineNext g p := by omega
      by_cases hasc : lineAsciiOk g p (lineCend g p) = 0
      · simp [hasc] at hok
      · simp only [hasc, ↓reduceIte] at hok
        have hasc1 : asciiClean g p (lineCend g p) = true := by
          unfold asciiClean
          have h01 : ∀ s a b, lineAsciiOk s a b = 0 ∨ lineAsciiOk s a b = 1 := by
            intro s a b; fun_induction lineAsciiOk s a b <;> omega
          rcases h01 g p (lineCend g p) with h0 | h1
          · exact absurd h0 hasc
          · simp [h1]
        by_cases hblank : skipSp g p (lineCend g p) ≥ lineCend g p
        · simp only [hblank, ↓reduceIte] at hok
          have ⟨lines, gs, hsp, hpg⟩ := givenValid_sound g (lineNext g p) hok
          have hws : wordsBytes g p (lineCend g p) = [] :=
            (wordsBytes_empty_iff hbd_ok.2.2.1 (by omega)).mpr hblank
          refine ⟨[] :: lines, gs, ?_, hpg⟩
          rw [splitLinesBytes]
          simp only [hp_lt, hbd_ok, and_self, hasc1, ↓reduceIte, hsp, Option.map_some, hws]
        · simp only [hblank, ↓reduceIte] at hok
          by_cases hr : rLineCols g p (lineCend g p) = 0
          · simp [hr] at hok
          · simp only [hr, ↓reduceIte] at hok
            have ⟨r, hrow, _, _, _⟩ := rLineCols_sound hbd_ok.2.2.1 (by omega) hr
            have ⟨lines, gs, hsp, hpg⟩ := givenValid_sound g (lineNext g p) hok
            have hne : wordsBytes g p (lineCend g p) ≠ [] := by
              intro hnil; exact hblank ((wordsBytes_empty_iff hbd_ok.2.2.1 (by omega)).mp hnil)
            refine ⟨wordsBytes g p (lineCend g p) :: lines, r :: gs, ?_, ?_⟩
            · rw [splitLinesBytes]
              simp only [hp_lt, hbd_ok, and_self, hasc1, ↓reduceIte, hsp, Option.map_some]
            · cases hw : wordsBytes g p (lineCend g p) with
              | nil => exact absurd hw hne
              | cons w ws =>
                rw [hw] at hrow
                simp only [parseGivenLines, hrow, hpg]
termination_by g.length - p
decreasing_by all_goals omega

theorem rowInGiven_sound (g : List Nat) (gp : Nat) (proof : List Nat) (rp re : Nat)
    (lines : List (List (List Nat))) (gs : List Row) (r : Row)
    (hrp : rp ≤ re) (hre : re ≤ proof.length)
    (hsp : splitLinesBytes g gp = some lines)
    (hpg : parseGivenLines lines = some gs)
    (hrow : parseRowWords (wordsBytes proof rp re) = some r)
    (hin : rowInGiven g gp proof rp re = 1) : r ∈ gs := by
  rw [rowInGiven] at hin
  by_cases hgp : gp ≥ g.length
  · simp [hgp] at hin
  · simp only [hgp, ↓reduceIte] at hin
    have hgp_lt : gp < g.length := by omega
    by_cases hbd : lineNext g gp ≤ gp ∨ lineNext g gp > g.length ∨ lineCend g gp < gp ∨ lineCend g gp > lineNext g gp
    · simp [hbd] at hin
    · simp only [hbd, ↓reduceIte] at hin
      have hbd_ok : gp < lineNext g gp ∧ lineNext g gp ≤ g.length ∧ gp ≤ lineCend g gp ∧ lineCend g gp ≤ lineNext g gp := by omega
      rw [splitLinesBytes] at hsp
      simp only [hgp_lt, hbd_ok, and_self, ↓reduceIte] at hsp
      cases hasc : asciiClean g gp (lineCend g gp) with
      | false => rw [hasc] at hsp; simp at hsp
      | true =>
        rw [hasc] at hsp; simp only [↓reduceIte] at hsp
        cases hrest : splitLinesBytes g (lineNext g gp) with
        | none => rw [hrest] at hsp; simp at hsp
        | some rest =>
          rw [hrest] at hsp; simp only [Option.map_some, Option.some.injEq] at hsp
          subst hsp
          by_cases hhit : skipSp g gp (lineCend g gp) < lineCend g gp ∧ rLinesEq g gp (lineCend g gp) proof rp re = 1
          · have hne : wordsBytes g gp (lineCend g gp) ≠ [] := by
              intro hnil; have := (wordsBytes_empty_iff hbd_ok.2.2.1 (by omega)).mp hnil; omega
            cases hw : wordsBytes g gp (lineCend g gp) with
            | nil => exact absurd hw hne
            | cons w ws =>
              rw [hw] at hpg
              simp only [parseGivenLines] at hpg
              cases hrg : parseRowWords (w :: ws) with
              | none => rw [hrg] at hpg; simp at hpg
              | some rg =>
                cases hgs' : parseGivenLines rest with
                | none => rw [hrg, hgs'] at hpg; simp at hpg
                | some gs' =>
                  rw [hrg, hgs'] at hpg; injection hpg with hge; subst hge
                  have heq : rg = r :=
                    rLinesEq_sound hbd_ok.2.2.1 (by omega) hrp hre hhit.2 (hw ▸ hrg) hrow
                  subst heq; exact List.mem_cons_self ..
          · simp only [hhit, ↓reduceIte] at hin
            cases hw : wordsBytes g gp (lineCend g gp) with
            | nil =>
              rw [hw, parseGivenLines] at hpg
              exact rowInGiven_sound g (lineNext g gp) proof rp re rest gs r hrp hre hrest hpg hrow hin
            | cons w ws =>
              rw [hw] at hpg
              simp only [parseGivenLines] at hpg
              cases hrg : parseRowWords (w :: ws) with
              | none => rw [hrg] at hpg; simp at hpg
              | some rg =>
                cases hgs' : parseGivenLines rest with
                | none => rw [hrg, hgs'] at hpg; simp at hpg
                | some gs' =>
                  rw [hrg, hgs'] at hpg; injection hpg with hge; subst hge
                  exact List.mem_cons_of_mem _
                    (rowInGiven_sound g (lineNext g gp) proof rp re rest gs' r hrp hre hrest hgs' hrow hin)
termination_by g.length - gp
decreasing_by all_goals omega

def ProofIndexOk (s : List Nat) (p : Nat) (starts : List Row) (steps : List Step) (nBefore : Nat) : Prop :=
  (∀ k, k < starts.length →
    let lp := nthNbLine s p k
    lp < s.length ∧ lp ≤ lineCend s lp ∧ lineCend s lp ≤ s.length ∧
    ∃ r, starts[k]? = some r ∧
      (rLineCol s lp (lineCend s lp) 0 ≠ 0 ∧ decode (rLineCol s lp (lineCend s lp) 0) = r.constant) ∧
      (∀ c, (c < r.coeff.length → rLineCol s lp (lineCend s lp) (c + 1) ≠ 0 ∧
               decode (rLineCol s lp (lineCend s lp) (c + 1)) = r.coeff.getD c 0) ∧
            (c ≥ r.coeff.length → rLineCol s lp (lineCend s lp) (c + 1) = B126))) ∧
  (∀ t, t < steps.length →
    let lp := nthNbLine s p (starts.length + t)
    lp < s.length ∧ lp ≤ lineCend s lp ∧ lineCend s lp ≤ s.length ∧
    ∃ st, steps[t]? = some st ∧
      st.i < nBefore + starts.length + t ∧ st.j < nBefore + starts.length + t ∧
      0 < st.a ∧ 0 < st.b ∧ 0 < st.d ∧
      st.a < B126 ∧ st.b < B126 ∧ st.d < B126 ∧
      sLineField s lp (lineCend s lp) 0 = st.i ∧
      sLineField s lp (lineCend s lp) 1 = st.a ∧
      sLineField s lp (lineCend s lp) 2 = st.j ∧
      sLineField s lp (lineCend s lp) 3 = st.b ∧
      sLineField s lp (lineCend s lp) 4 = st.d)

private theorem proofScan_phase2_nt (g s : List Nat) (p ns nt mc : Nat)
    (hok : proofScan g s p 2 ns nt mc 0 = 1) :
    proofScan g s p 2 ns nt mc 2 = nt := by
  rw [proofScan] at hok ⊢
  by_cases hp : p ≥ s.length
  · simp only [hp, ↓reduceDIte, ↓reduceIte] at hok ⊢
    by_cases hfin : ns ≥ 1 ∧ ns + nt ≤ 256
    · simp only [hfin, and_self, ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    · simp only [true_and, hfin, ↓reduceIte] at hok; exact absurd hok (by decide)
  · simp only [hp, ↓reduceDIte, ↓reduceIte] at hok ⊢
    by_cases hbd : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > lineNext s p
    · simp only [hbd, ↓reduceDIte, ↓reduceIte] at hok; exact absurd hok (by decide)
    · simp only [hbd, ↓reduceDIte, ↓reduceIte] at hok ⊢
      by_cases hasc : lineAsciiOk s p (lineCend s p) = 0
      · simp [hasc] at hok
      · simp only [hasc, ↓reduceIte] at hok ⊢
        by_cases hblank : skipSp s p (lineCend s p) < p ∨ skipSp s p (lineCend s p) ≥ lineCend s p
        · simp only [hblank, ↓reduceIte] at hok ⊢
          exact proofScan_phase2_nt g s (lineNext s p) ns nt mc hok
        · simp [hblank] at hok
termination_by s.length - p
decreasing_by omega

private theorem lineAsciiOk_zero_or_one (s : List Nat) (a b : Nat) :
    lineAsciiOk s a b = 0 ∨ lineAsciiOk s a b = 1 := by
  rw [lineAsciiOk_eq]
  by_cases h : a < b ∧ a < s.length
  · simp only [h, and_self, ↓reduceDIte, ↓reduceIte]
    by_cases hc : s[a]'h.2 < 32 ∨ s[a]'h.2 ≥ 127
    · rw [ite_eq_left_iff.mpr fun hn => absurd hc hn]; exact Or.inl rfl
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp hc]; exact lineAsciiOk_zero_or_one s (a + 1) b
  · rw [dite_eq_right_iff.mpr fun hp => absurd hp h]; exact Or.inr rfl
termination_by b - a

private theorem rowInGiven_zero_or_one (g : List Nat) (gp : Nat) (proof : List Nat) (rp re : Nat) :
    rowInGiven g gp proof rp re = 0 ∨ rowInGiven g gp proof rp re = 1 := by
  rw [rowInGiven]
  by_cases hgp : gp ≥ g.length
  · rw [ite_eq_left_iff.mpr fun hn => absurd hgp hn]; exact Or.inl rfl
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hgp]
    by_cases hbd : lineNext g gp ≤ gp ∨ lineNext g gp > g.length ∨ lineCend g gp < gp ∨ lineCend g gp > lineNext g gp
    · rw [ite_eq_left_iff.mpr fun hn => absurd hbd hn]; exact Or.inl rfl
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp hbd]
      by_cases hhit : skipSp g gp (lineCend g gp) < lineCend g gp ∧ rLinesEq g gp (lineCend g gp) proof rp re = 1
      · rw [ite_eq_left_iff.mpr fun hn => absurd hhit hn]; exact Or.inr rfl
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hhit]
        exact rowInGiven_zero_or_one g (lineNext g gp) proof rp re
termination_by g.length - gp
decreasing_by omega

private theorem sLineValid_zero_or_one (s : List Nat) (p cend lim : Nat) :
    sLineValid s p cend lim = 0 ∨ sLineValid s p cend lim = 1 := by
  unfold sLineValid; dsimp only
  repeat (first | exact Or.inl rfl | exact Or.inr rfl | split)

private theorem qLineValid_zero_or_one (s : List Nat) (p cend : Nat) :
    qLineValid s p cend = 0 ∨ qLineValid s p cend = 1 := by
  unfold qLineValid; dsimp only
  repeat (first | exact Or.inl rfl | exact Or.inr rfl | split)

private theorem proofScan_sound_aux (g s : List Nat) (p phase : Nat)
    (startsAcc : List Row) (stepsAcc : List Step) (mc : Nat)
    (gLines : List (List (List Nat))) (gs : List Row)
    (hgSp : splitLinesBytes g 0 = some gLines) (hgPg : parseGivenLines gLines = some gs)
    (hph : (phase = 0 → stepsAcc = []) ∧ (phase ≠ 0 → startsAcc ≠ []))
    (hmemAcc : ∀ r ∈ startsAcc, r ∈ gs)
    (hmcAcc : ∀ r ∈ startsAcc, r.coeff.length + 1 ≤ mc)
    (hok : proofScan g s p phase startsAcc.length stepsAcc.length mc 0 = 1) :
    ∃ lines startsRest stepsRest,
      splitLinesBytes s p = some lines ∧
      parseProofLines phase startsAcc stepsAcc lines = some (startsAcc.reverse ++ startsRest, stepsAcc.reverse ++ stepsRest) ∧
      (phase ≠ 0 → startsRest = []) ∧
      proofScan g s p phase startsAcc.length stepsAcc.length mc 1 = startsAcc.length + startsRest.length ∧
      proofScan g s p phase startsAcc.length stepsAcc.length mc 2 = stepsAcc.length + stepsRest.length ∧
      (∀ r ∈ startsAcc.reverse ++ startsRest, r ∈ gs) ∧
      (∀ r ∈ startsAcc.reverse ++ startsRest, r.coeff.length + 1 ≤ proofScan g s p phase startsAcc.length stepsAcc.length mc 3) ∧
      ProofIndexOk s p startsRest stepsRest (startsAcc.length + stepsAcc.length) := by
  rw [proofScan] at hok
  by_cases hp : p ≥ s.length
  · simp only [hp, ↓reduceDIte, ↓reduceIte] at hok
    by_cases hfin : phase = 2 ∧ startsAcc.length ≥ 1 ∧ startsAcc.length + stepsAcc.length ≤ 256
    · have hne : (!startsAcc.isEmpty) = true := by
        cases startsAcc with | nil => simp at hfin | cons _ _ => rfl
      refine ⟨[], [], [], ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [splitLinesBytes]; simp only [show ¬(p < s.length) by omega, ↓reduceIte]
      · rw [parseProofLines]; simp only [hfin.1, hne, and_self, ↓reduceIte, List.append_nil]
      · rw [proofScan]; simp [hp, hfin]
      · rw [proofScan]; simp [hp, hfin]
      · intro r hr; simp only [List.append_nil, List.mem_reverse] at hr; exact hmemAcc r hr
      · intro r hr
        have hmcEq : proofScan g s p phase startsAcc.length stepsAcc.length mc 3 = mc := by
          rw [proofScan]; simp [hp, hfin]
        rw [hmcEq]; simp only [List.append_nil, List.mem_reverse] at hr; exact hmcAcc r hr
      · exact ⟨fun k hk => by simp at hk, fun t ht => by simp at ht⟩
    · simp only [hfin, ↓reduceIte] at hok; exact absurd hok (by decide)
  · simp only [hp, ↓reduceDIte, ↓reduceIte] at hok
    have hp_lt : p < s.length := by omega
    by_cases hbd : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > lineNext s p
    · simp only [hbd, ↓reduceDIte, ↓reduceIte] at hok; exact absurd hok (by decide)
    · simp only [hbd, ↓reduceDIte, ↓reduceIte] at hok
      have hbd_ok : p < lineNext s p ∧ lineNext s p ≤ s.length ∧ p ≤ lineCend s p ∧ lineCend s p ≤ lineNext s p := by omega
      by_cases hasc : lineAsciiOk s p (lineCend s p) = 0
      · simp [hasc] at hok
      · simp only [hasc, ↓reduceIte] at hok
        have hasc1 : asciiClean s p (lineCend s p) = true := by
          unfold asciiClean
          rcases lineAsciiOk_zero_or_one s p (lineCend s p) with h0 | h1
          · exact absurd h0 hasc
          · simp [h1]
        by_cases hblank : skipSp s p (lineCend s p) < p ∨ skipSp s p (lineCend s p) ≥ lineCend s p
        · simp only [hblank, ↓reduceIte] at hok
          have hws : wordsBytes s p (lineCend s p) = [] := by
            have := (skipSp_bounds s p (lineCend s p) hbd_ok.2.2.1 (by omega)).1
            exact (wordsBytes_empty_iff hbd_ok.2.2.1 (by omega)).mpr (by omega)
          have ⟨lines, sR, tR, hsp, hpp, hne0, h1, h2, hmem, hmcF, hidx⟩ :=
            proofScan_sound_aux g s (lineNext s p) phase startsAcc stepsAcc mc gLines gs hgSp hgPg hph hmemAcc hmcAcc hok
          have hstepNth : ∀ k, nthNbLine s p k = nthNbLine s (lineNext s p) k := by
            intro k; rw [nthNbLine]; simp only [hp, hbd, hblank, ↓reduceDIte, ↓reduceIte]
          have hscanW : ∀ w, proofScan g s p phase startsAcc.length stepsAcc.length mc w =
              proofScan g s (lineNext s p) phase startsAcc.length stepsAcc.length mc w := by
            intro w; rw [proofScan]; simp only [hp, hbd, hasc, hblank, ↓reduceDIte, ↓reduceIte]
          refine ⟨[] :: lines, sR, tR, ?_, hpp, hne0, ?_, ?_, hmem, ?_, ?_⟩
          · rw [splitLinesBytes]; simp only [hp_lt, hbd_ok, and_self, hasc1, ↓reduceIte, hsp, Option.map_some, hws]
          · rw [hscanW 1]; exact h1
          · rw [hscanW 2]; exact h2
          · rw [hscanW 3]; exact hmcF
          · rcases hidx with ⟨hidxS, hidxT⟩
            exact ⟨fun k hk => by simp only [hstepNth]; exact hidxS k hk,
                   fun t ht => by simp only [hstepNth]; exact hidxT t ht⟩
        · simp only [hblank, ↓reduceIte] at hok
          by_cases hph2 : phase = 2
          · simp [hph2] at hok
          · simp only [hph2, ↓reduceIte] at hok
            by_cases hte : tokEnd s (skipSp s p (lineCend s p)) (lineCend s p) ≠ skipSp s p (lineCend s p) + 1
            · simp [hte] at hok
            · simp only [hte, ↓reduceIte] at hok
              have hq_ok : p ≤ skipSp s p (lineCend s p) ∧ skipSp s p (lineCend s p) < lineCend s p ∧ skipSp s p (lineCend s p) < s.length := by omega
              have hte_eq : tokEnd s (skipSp s p (lineCend s p)) (lineCend s p) = skipSp s p (lineCend s p) + 1 := by omega
              have hte_ok : skipSp s p (lineCend s p) < tokEnd s (skipSp s p (lineCend s p)) (lineCend s p) ∧ tokEnd s (skipSp s p (lineCend s p)) (lineCend s p) ≤ lineCend s p := by omega
              have hnth0 : nthNbLine s p 0 = p := by
                rw [nthNbLine]; simp only [hp, hbd, hblank, ↓reduceDIte, ↓reduceIte]
              have hnthS : ∀ k, nthNbLine s p (k + 1) = nthNbLine s (lineNext s p) k := by
                intro k; rw [nthNbLine]; simp only [hp, hbd, hblank, show k + 1 ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
              by_cases hr : byteAt s (skipSp s p (lineCend s p)) = 114
              · simp only [hr, ↓reduceIte] at hok
                by_cases hpr : phase ≠ 0 ∨ startsAcc.length + stepsAcc.length ≥ 256
                · simp [hpr] at hok
                · simp only [hpr, ↓reduceIte] at hok
                  have hph0 : phase = 0 := by omega
                  by_cases hcols : rLineCols s p (lineCend s p) = 0
                  · simp [hcols] at hok
                  · simp only [hcols, ↓reduceIte] at hok
                    by_cases hing : rowInGiven g 0 s p (lineCend s p) = 0
                    · simp [hing] at hok
                    · simp only [hing, ↓reduceIte] at hok
                      have ⟨r, hrow, hclen, hcol0, hcolk⟩ := rLineCols_sound hbd_ok.2.2.1 (by omega) hcols
                      have hing1 : rowInGiven g 0 s p (lineCend s p) = 1 := by
                        rcases rowInGiven_zero_or_one g 0 s p (lineCend s p) with h0 | h1
                        · exact absurd h0 hing
                        · exact h1
                      have hrin : r ∈ gs := rowInGiven_sound g 0 s p (lineCend s p) gLines gs r hbd_ok.2.2.1 (by omega) hgSp hgPg hrow hing1
                      let mc' := if rLineCols s p (lineCend s p) > mc then rLineCols s p (lineCend s p) else mc
                      have hstepsNil : stepsAcc = [] := hph.1 hph0
                      have hmem' : ∀ x ∈ r :: startsAcc, x ∈ gs := by
                        intro x hx; rcases List.mem_cons.mp hx with rfl | h'
                        · exact hrin
                        · exact hmemAcc x h'
                      have hmc' : ∀ x ∈ r :: startsAcc, x.coeff.length + 1 ≤ mc' := by
                        intro x hx; rcases List.mem_cons.mp hx with hxr | h'
                        · subst hxr
                          have : x.coeff.length + 1 = rLineCols s p (lineCend s p) := hclen.symm
                          change _ ≤ if rLineCols s p (lineCend s p) > mc then rLineCols s p (lineCend s p) else mc
                          split <;> omega
                        · have := hmcAcc x h'
                          change _ ≤ if rLineCols s p (lineCend s p) > mc then rLineCols s p (lineCend s p) else mc
                          split <;> omega
                      have hok' : proofScan g s (lineNext s p) 0 (r :: startsAcc).length stepsAcc.length mc' 0 = 1 := by
                        simpa [List.length_cons] using hok
                      have ⟨lines, sR, tR, hsp, hpp, _, h1, h2, hmem, hmcF, hidx⟩ :=
                        proofScan_sound_aux g s (lineNext s p) 0 (r :: startsAcc) stepsAcc mc' gLines gs hgSp hgPg
                          ⟨fun _ => hstepsNil, fun h => absurd rfl h⟩ hmem' hmc' hok'
                      have hws : wordsBytes s p (lineCend s p) = [114] :: wordsBytes s (tokEnd s (skipSp s p (lineCend s p)) (lineCend s p)) (lineCend s p) := by
                        rw [wordsBytes_cons hq_ok hte_ok, hte_eq, single_byte_tok hq_ok.2.2, hr]
                      have hscanW : ∀ w, proofScan g s p phase startsAcc.length stepsAcc.length mc w =
                          proofScan g s (lineNext s p) 0 (r :: startsAcc).length stepsAcc.length mc' w := by
                        intro w
                        rw [proofScan]
                        simp only [hp, hbd, hasc, hblank, hph2, hte, hr, hpr, hcols, hing, ↓reduceDIte, ↓reduceIte, List.length_cons]
                        rfl
                      refine ⟨wordsBytes s p (lineCend s p) :: lines, r :: sR, tR, ?_, ?_, fun h => absurd hph0 h, ?_, ?_, ?_, ?_, ?_⟩
                      · rw [splitLinesBytes]; simp only [hp_lt, hbd_ok, and_self, hasc1, ↓reduceIte, hsp, Option.map_some]
                      · rw [hws, parseProofLines]
                        simp only [↓reduceIte, hph0, ne_eq, not_true_eq_false, ← hws, hrow]
                        simpa [List.reverse_cons, List.append_assoc] using hpp
                      · rw [hscanW 1, h1, List.length_cons, List.length_cons]; omega
                      · rw [hscanW 2, h2]
                      · simpa [List.reverse_cons, List.append_assoc] using hmem
                      · rw [hscanW 3]; simpa [List.reverse_cons, List.append_assoc] using hmcF
                      · rcases hidx with ⟨hidxS, hidxT⟩
                        refine ⟨?_, ?_⟩
                        · intro k hk
                          cases k with
                          | zero =>
                            rw [hnth0]
                            exact ⟨hp_lt, hbd_ok.2.2.1, by omega, r, rfl, hcol0, hcolk⟩
                          | succ k' =>
                            rw [hnthS]
                            exact hidxS k' (by simp at hk; omega)
                        · intro t ht
                          rw [List.length_cons, Nat.succ_add, hnthS]
                          have ht' := hidxT t ht
                          simp only [List.length_cons] at ht'
                          have hadd : startsAcc.length + 1 + stepsAcc.length + sR.length + t =
                                      startsAcc.length + stepsAcc.length + (sR.length + 1) + t := by omega
                          simpa [hadd] using ht'
              · simp only [hr, ↓reduceIte] at hok
                by_cases hs : byteAt s (skipSp s p (lineCend s p)) = 115
                · simp only [hs, ↓reduceIte] at hok
                  by_cases hps : startsAcc.length = 0 ∨ startsAcc.length + stepsAcc.length ≥ 256
                  · simp only [hps, ↓reduceIte] at hok; exact absurd hok (by decide)
                  · simp only [hps, ↓reduceIte] at hok
                    by_cases hsv : sLineValid s p (lineCend s p) (startsAcc.length + stepsAcc.length) = 0
                    · simp [hsv] at hok
                    · simp only [hsv, ↓reduceIte] at hok
                      have hsv1 : sLineValid s p (lineCend s p) (startsAcc.length + stepsAcc.length) = 1 := by
                        rcases sLineValid_zero_or_one s p (lineCend s p) (startsAcc.length + stepsAcc.length) with h0 | h1
                        · exact absurd h0 hsv
                        · exact h1
                      have ⟨st, hstep, hi, hj, ha, hb, hd, halt, hblt, hdlt, hf0, hf1, hf2, hf3, hf4⟩ :=
                        sLineValid_sound hbd_ok.2.2.1 (by omega) hsv1
                      have hneS : startsAcc ≠ [] := by cases startsAcc with | nil => simp at hps | cons _ _ => simp
                      have hok' : proofScan g s (lineNext s p) 1 startsAcc.length (st :: stepsAcc).length mc 0 = 1 := by
                        simpa [List.length_cons] using hok
                      have ⟨lines, sR, tR, hsp, hpp, hsRnil, h1, h2, hmem, hmcF, hidx⟩ :=
                        proofScan_sound_aux g s (lineNext s p) 1 startsAcc (st :: stepsAcc) mc gLines gs hgSp hgPg
                          ⟨fun h => absurd h (by decide), fun _ => hneS⟩ hmemAcc hmcAcc hok'
                      have hsR : sR = [] := hsRnil (by decide)
                      subst hsR
                      have hws : wordsBytes s p (lineCend s p) = [115] :: wordsBytes s (tokEnd s (skipSp s p (lineCend s p)) (lineCend s p)) (lineCend s p) := by
                        rw [wordsBytes_cons hq_ok hte_ok, hte_eq, single_byte_tok hq_ok.2.2, hs]
                      have hscanW : ∀ w, proofScan g s p phase startsAcc.length stepsAcc.length mc w =
                          proofScan g s (lineNext s p) 1 startsAcc.length (st :: stepsAcc).length mc w := by
                        intro w
                        rw [proofScan]
                        simp only [hp, hbd, hasc, hblank, hph2, hte, hs, hps, hsv, ↓reduceDIte, ↓reduceIte, List.length_cons]
                        rfl
                      refine ⟨wordsBytes s p (lineCend s p) :: lines, [], st :: tR, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
                      · rw [splitLinesBytes]; simp only [hp_lt, hbd_ok, and_self, hasc1, ↓reduceIte, hsp, Option.map_some]
                      · rw [hws, parseProofLines]
                        have hnotEmpty : startsAcc.isEmpty = false := by cases startsAcc with | nil => contradiction | cons _ _ => rfl
                        simp only [hph2, ↓reduceIte, hnotEmpty, ← hws, hstep]
                        simpa [List.reverse_cons, List.append_assoc] using hpp
                      · rw [hscanW 1, h1]
                      · rw [hscanW 2, h2, List.length_cons, List.length_cons]; omega
                      · exact hmem
                      · rw [hscanW 3]; exact hmcF
                      · rcases hidx with ⟨_, hidxT⟩
                        refine ⟨fun k hk => by simp at hk, ?_⟩
                        intro t ht
                        cases t with
                        | zero =>
                          simp only [List.length_nil, Nat.zero_add, hnth0]
                          exact ⟨hp_lt, hbd_ok.2.2.1, by omega, st, rfl, by omega, by omega, ha, hb, hd, halt, hblt, hdlt, hf0, hf1, hf2, hf3, hf4⟩
                        | succ t' =>
                          simp only [List.length_nil, Nat.zero_add, hnthS]
                          have ht' := hidxT t' (by simp at ht; omega)
                          simp only [List.length_nil, Nat.zero_add, List.length_cons] at ht'
                          have hadd : startsAcc.length + (stepsAcc.length + 1) + t' =
                                      startsAcc.length + stepsAcc.length + (t' + 1) := by omega
                          simpa [hadd] using ht'
                · simp only [hs, ↓reduceIte] at hok
                  by_cases hq : byteAt s (skipSp s p (lineCend s p)) = 113
                  · simp only [hq, ↓reduceIte] at hok
                    by_cases hpq : startsAcc.length = 0 ∨ qLineValid s p (lineCend s p) = 0
                    · simp only [hpq, ↓reduceIte] at hok; exact absurd hok (by decide)
                    · simp only [hpq, ↓reduceIte] at hok
                      have hqv1 : qLineValid s p (lineCend s p) = 1 := by
                        rcases qLineValid_zero_or_one s p (lineCend s p) with h0 | h1
                        · exact absurd h0 (by omega)
                        · exact h1
                      have hws : wordsBytes s p (lineCend s p) = [[113]] := qLineValid_sound hqv1
                      have hneS : startsAcc ≠ [] := by cases startsAcc with | nil => simp at hpq | cons _ _ => simp
                      have ⟨lines, sR, tR, hsp, hpp, hsRnil, h1, h2, hmem, hmcF, _⟩ :=
                        proofScan_sound_aux g s (lineNext s p) 2 startsAcc stepsAcc mc gLines gs hgSp hgPg
                          ⟨fun h => absurd h (by decide), fun _ => hneS⟩ hmemAcc hmcAcc hok
                      have hsR : sR = [] := hsRnil (by decide)
                      subst hsR
                      have hnt_eq := proofScan_phase2_nt g s (lineNext s p) startsAcc.length stepsAcc.length mc hok
                      have htRnil : tR = [] := by
                        cases tR with | nil => rfl | cons _ _ => simp only [List.length_cons] at h2; omega
                      subst htRnil
                      have hscanW : ∀ w, proofScan g s p phase startsAcc.length stepsAcc.length mc w =
                          proofScan g s (lineNext s p) 2 startsAcc.length stepsAcc.length mc w := by
                        intro w
                        rw [proofScan]
                        simp only [hp, hbd, hasc, hblank, hph2, hte, hq, hpq, ↓reduceDIte, ↓reduceIte]
                        rfl
                      refine ⟨[[113]] :: lines, [], [], ?_, ?_, fun _ => rfl, ?_, ?_, hmem, ?_, ?_⟩
                      · rw [splitLinesBytes]; simp only [hp_lt, hbd_ok, and_self, hasc1, ↓reduceIte, hsp, Option.map_some, hws]
                      · rw [parseProofLines]
                        have hnotEmpty : startsAcc.isEmpty = false := by cases startsAcc with | nil => contradiction | cons _ _ => rfl
                        simp only [hph2, ↓reduceIte, hnotEmpty]; exact hpp
                      · rw [hscanW 1, h1]
                      · rw [hscanW 2, h2]
                      · rw [hscanW 3]; exact hmcF
                      · exact ⟨fun k hk => by simp at hk, fun t ht => by simp at ht⟩
                  · simp [hq] at hok
termination_by s.length - p
decreasing_by all_goals omega

private theorem mem_among (r : Row) : ∀ gs : List Row, r ∈ gs → among r gs = true
  | [], h => by contradiction
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp [among]
    · simp [among, mem_among r xs h']

private theorem allAmong_of_subset (gs : List Row) :
    ∀ starts : List Row, (∀ r ∈ starts, r ∈ gs) → allAmong gs starts = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [allAmong, Bool.and_eq_true]
    exact ⟨mem_among a gs (h a (List.mem_cons_self ..)),
           allAmong_of_subset gs as (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩

theorem proofScan_sound {g s : List Nat} {gLines : List (List (List Nat))} {gs : List Row}
    (hgSp : splitLinesBytes g 0 = some gLines) (hgPg : parseGivenLines gLines = some gs)
    (hok : proofScan g s 0 0 0 0 0 0 = 1) :
    ∃ starts steps,
      parseProof s = some (starts, steps) ∧
      starts.length = proofScan g s 0 0 0 0 0 1 ∧
      steps.length = proofScan g s 0 0 0 0 0 2 ∧
      allAmong gs starts = true ∧
      (∀ r ∈ starts, r.coeff.length + 1 ≤ proofScan g s 0 0 0 0 0 3) ∧
      ProofIndexOk s 0 starts steps 0 := by
  have ⟨lines, starts, steps, hsp, hpp, _, h1, h2, hmem, hmc, hidx⟩ :=
    proofScan_sound_aux g s 0 0 [] [] 0 gLines gs hgSp hgPg ⟨fun _ => rfl, fun h => absurd rfl h⟩
      (fun _ h => by simp at h) (fun _ h => by simp at h) hok
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at hpp h1 h2 hmem hmc hidx
  refine ⟨starts, steps, ?_, h1.symm, h2.symm, allAmong_of_subset gs starts hmem, hmc, hidx⟩
  unfold parseProof; rw [hsp, Option.bind_some]; exact hpp

end RefuteMath
