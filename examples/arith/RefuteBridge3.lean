import RefuteBridge2

/-!
# Contract-equation bridge, Part 3: Column evaluation, scanning, and entry (`f2 .. f0`)

Proves `ValidCall ds fn` for the remaining 16 canonical definitions `f2, f34, f33, f1,
f36, f38, f37, f40, f39, f43, f42, f41, f44, f35, f45, f0` and the top-level theorem
`f0_gives` connecting decoded `call "f0"` to `RefuteMath.refutesBytes`.
-/

namespace RefuteBridge
open Ode RefuteMath

private theorem s126AddW_recomb (x y : Nat) :
    s126AddW x y 0 * W64 + s126AddW x y 1 = s126Add x y := by
  unfold s126AddW
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega]
  rw [Nat.mul_comm]; exact Nat.div_add_mod (s126Add x y) W64

/-! ## Column evaluation (`f2, f34, f33, f1`) -/

private theorem f2_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (ns col row w : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int ns, .int col, .int row, .int w] →
      Value ds env (.call "f2" args) (.int (evalColW s ns col row w)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f2 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] => onBytes v0 fun s' => onNat v1 fun ns' => onNat v2 fun col' => onNat v3 fun row' => onNat v4 fun w' =>
        if h : row' < row then some (.int (evalColW s' ns' col' row' w')) else none
    | _ => none
  let F := ext (only ["f3", "f10", "f12", "f16", "f23", "f26", "f27"]) "f2" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vc_f3 sh
    · exact vc_f10 sh
    · exact vc_f12 sh
    · exact vc_f16 sh
    · exact vc_f23 sh
    · exact vc_f26 sh
    · exact vc_f27 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨ns', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨col', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨row', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨w', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f2_gives sh s' ns' col' row' w' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f2]; rw [evalColW]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int ns), ("a2", .int col), ("a3", .int row), ("a4", .int w)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int ns) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int col) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int row) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int w) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons (eb_num 0) (el_cons ha3 el_nil))) (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
  by_cases hlp : nthNbLine s 0 row ≥ s.length
  · simp only [hlp, ↓reduceIte]
    exact eb_ite_true (by simpa [hlp] using eb_ge he0 (eb_len ha0)) (eb_num 0)
  · simp only [hlp, ↓reduceIte]
    apply eb_ite_false (by simpa [hlp] using eb_ge he0 (eb_len ha0))
    have he1 := eb_ext_g "f26" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 el_nil)) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
    have hcb := eb_or (eb_lt he1 he0) (eb_gt he1 (eb_len ha0))
    by_cases hce : lineCend s (nthNbLine s 0 row) < nthNbLine s 0 row ∨ lineCend s (nthNbLine s 0 row) > s.length
    · simp only [hce, ↓reduceIte]
      rw [or_decide_true hce] at hcb; exact eb_ite_true hcb (eb_num 0)
    · simp only [hce, ↓reduceIte]
      rw [or_decide_false hce] at hcb; apply eb_ite_false hcb
      by_cases hst : row < ns
      · simp only [hst, ↓reduceIte]
        apply eb_ite_true (by simpa [hst] using eb_lt ha3 ha1)
        have he6 := eb_ext_g "f27" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons ha2 el_nil)))) (by simp only [g_f27, onBytes_bytes, onNat_nat]; rfl)
        by_cases hw : w = 0
        · simp only [hw, ↓reduceIte]
          exact eb_ite_true (by simpa [hw] using eb_eq ha4 (eb_num 0)) (eb_div he6 (eb_num W64) (by decide))
        · simp only [hw, ↓reduceIte]
          exact eb_ite_false (by simpa [hw] using eb_eq ha4 (eb_num 0)) (eb_mod he6 (eb_num W64) (by decide))
      · simp only [hst, ↓reduceIte]
        apply eb_ite_false (by simpa [hst] using eb_lt ha3 ha1)
        have he2 := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
        by_cases hfi : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 0 ≥ row
        · simp only [hfi, ↓reduceDIte]
          exact eb_ite_true (by simpa [hfi] using eb_ge he2 ha3) (eb_num 0)
        · simp only [hfi, ↓reduceDIte]
          apply eb_ite_false (by simpa [hfi] using eb_ge he2 ha3)
          have he4 := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 1) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
          by_cases hfa : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 1 = 0
          · simp only [hfa, ↓reduceIte]
            exact eb_ite_true (by simpa [hfa] using eb_eq he4 (eb_num 0)) (eb_num 0)
          · simp only [hfa, ↓reduceIte]
            apply eb_ite_false (by simpa [hfa] using eb_eq he4 (eb_num 0))
            have he3 := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 2) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
            by_cases hfj : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 2 ≥ row
            · simp only [hfj, ↓reduceDIte]
              exact eb_ite_true (by simpa [hfj] using eb_ge he3 ha3) (eb_num 0)
            · simp only [hfj, ↓reduceDIte]
              apply eb_ite_false (by simpa [hfj] using eb_ge he3 ha3)
              have he5 := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 3) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
              by_cases hfb : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 3 = 0
              · simp only [hfb, ↓reduceIte]
                exact eb_ite_true (by simpa [hfb] using eb_eq he5 (eb_num 0)) (eb_num 0)
              · simp only [hfb, ↓reduceIte]
                apply eb_ite_false (by simpa [hfb] using eb_eq he5 (eb_num 0))
                have he7 := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 4) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
                by_cases hfd : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 4 = 0
                · simp only [hfd, ↓reduceIte]
                  exact eb_ite_true (by simpa [hfd] using eb_eq he7 (eb_num 0)) (eb_num 0)
                · simp only [hfd, ↓reduceIte]
                  apply eb_ite_false (by simpa [hfd] using eb_eq he7 (eb_num 0))
                  have hfi_lt : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 0 < row := by omega
                  have hfj_lt : sLineField s (nthNbLine s 0 row) (lineCend s (nthNbLine s 0 row)) 2 < row := by omega
                  have he8  := eb_ext_self "f2" (by decide) (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons he2 (el_cons (eb_num 0) el_nil))))) (by simp only [g, onBytes_bytes, onNat_nat, hfi_lt, ↓reduceDIte]; rfl)
                  have he9  := eb_ext_self "f2" (by decide) (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons he2 (el_cons (eb_num 1) el_nil))))) (by simp only [g, onBytes_bytes, onNat_nat, hfi_lt, ↓reduceDIte]; rfl)
                  have he10 := eb_ext_self "f2" (by decide) (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons he3 (el_cons (eb_num 0) el_nil))))) (by simp only [g, onBytes_bytes, onNat_nat, hfj_lt, ↓reduceDIte]; rfl)
                  have he11 := eb_ext_self "f2" (by decide) (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons he3 (el_cons (eb_num 1) el_nil))))) (by simp only [g, onBytes_bytes, onNat_nat, hfj_lt, ↓reduceDIte]; rfl)
                  have he14 := eb_add (eb_mul he8 (eb_num W64)) he9
                  have he15 := eb_add (eb_mul he10 (eb_num W64)) he11
                  have he16 := eb_ext_g "f12" (by decide) (by decide) (by decide) rfl (el_cons he4 (el_cons he14 (el_cons (eb_num 0) el_nil))) (by simp only [g_f12, onNat_nat]; rfl)
                  have he17 := eb_ext_g "f12" (by decide) (by decide) (by decide) rfl (el_cons he4 (el_cons he14 (el_cons (eb_num 1) el_nil))) (by simp only [g_f12, onNat_nat]; rfl)
                  have he18 := eb_ext_g "f12" (by decide) (by decide) (by decide) rfl (el_cons he5 (el_cons he15 (el_cons (eb_num 0) el_nil))) (by simp only [g_f12, onNat_nat]; rfl)
                  have he19 := eb_ext_g "f12" (by decide) (by decide) (by decide) rfl (el_cons he5 (el_cons he15 (el_cons (eb_num 1) el_nil))) (by simp only [g_f12, onNat_nat]; rfl)
                  have he22 := eb_add (eb_mul he16 (eb_num W64)) he17
                  have he23 := eb_add (eb_mul he18 (eb_num W64)) he19
                  have ha_h := eb_ext_g "f10" (by decide) (by decide) (by decide) rfl (el_cons he22 (el_cons he23 (el_cons (eb_num 0) el_nil))) (by simp only [g_f10, onNat_nat]; rfl)
                  have ha_l := eb_ext_g "f10" (by decide) (by decide) (by decide) rfl (el_cons he22 (el_cons he23 (el_cons (eb_num 1) el_nil))) (by simp only [g_f10, onNat_nat]; rfl)
                  have hsm := eb_add (eb_mul ha_h (eb_num W64)) ha_l
                  rw [s126AddW_recomb] at hsm
                  have hfm : evalBody F env0 (ite_ (b "==" (v "a2") (n 0)) (n 1) (n 0)) = some (.int (((if col = 0 then 1 else 0) : Nat) : Int)) := by
                    by_cases hc0 : col = 0
                    · simp only [hc0, ↓reduceIte]; exact eb_ite_true (by simpa [hc0] using eb_eq ha2 (eb_num 0)) (eb_num 1)
                    · simp only [hc0, ↓reduceIte]; exact eb_ite_false (by simpa [hc0] using eb_eq ha2 (eb_num 0)) (eb_num 0)
                  exact eb_ext_g "f3" (by decide) (by decide) (by decide) rfl
                    (el_cons hsm (el_cons he7 (el_cons hfm (el_cons ha4 el_nil))))
                    (by simp only [g_f3, onNat_nat]; rfl)
termination_by row

theorem vc_f2 {ds : List Def} (sh : Shape ds) : ValidCall ds "f2" :=
  mk_vcBNNNN (gf := g_f2) rfl (by sp5) fun s ns col row w _ _ hargs => f2_gives sh s ns col row w hargs

private theorem f34_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (tgt sr tot : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int tgt, .int sr, .int tot] →
      Value ds env (.call "f34" args) (.int (rowUsedAfter s tgt sr tot)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f34 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun tgt' => onNat v2 fun sr' => onNat v3 fun tot' =>
        if h : tot' - sr' < tot - sr then some (.int (rowUsedAfter s' tgt' sr' tot')) else none
    | _ => none
  let F := ext (only ["f16", "f23", "f26"]) "f34" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f16 sh
    · exact vc_f23 sh
    · exact vc_f26 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨tgt', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨sr', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨tot', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f34_gives sh s' tgt' sr' tot' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f34]; rw [rowUsedAfter]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int tgt), ("a2", .int sr), ("a3", .int tot)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int tgt) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int sr) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int tot) := rfl
  change evalBody F env0 _ = _
  by_cases hsr : sr ≥ tot
  · simp only [hsr, ↓reduceDIte]
    exact eb_ite_true (by simpa [hsr] using eb_ge ha2 ha3) (eb_num 0)
  · simp only [hsr, ↓reduceDIte]
    apply eb_ite_false (by simpa [hsr] using eb_ge ha2 ha3)
    have he0 := eb_ext_g "f23" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons (eb_num 0) (el_cons ha2 el_nil))) (by simp only [g_f23, onBytes_bytes, onNat_nat]; rfl)
    by_cases hlp : nthNbLine s 0 sr ≥ s.length
    · simp only [hlp, ↓reduceIte]
      exact eb_ite_true (by simpa [hlp] using eb_ge he0 (eb_len ha0)) (eb_num 0)
    · simp only [hlp, ↓reduceIte]
      apply eb_ite_false (by simpa [hlp] using eb_ge he0 (eb_len ha0))
      have he1 := eb_ext_g "f26" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 el_nil)) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
      have hcb := eb_or (eb_lt he1 he0) (eb_gt he1 (eb_len ha0))
      by_cases hce : lineCend s (nthNbLine s 0 sr) < nthNbLine s 0 sr ∨ lineCend s (nthNbLine s 0 sr) > s.length
      · simp only [hce, ↓reduceIte]
        rw [or_decide_true hce] at hcb; exact eb_ite_true hcb (eb_num 0)
      · simp only [hce, ↓reduceIte]
        rw [or_decide_false hce] at hcb; apply eb_ite_false hcb
        have hfi := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
        have hfj := eb_ext_g "f16" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 (el_cons (eb_num 2) el_nil)))) (by simp only [g_f16, onBytes_bytes, onNat_nat]; rfl)
        by_cases h1 : sLineField s (nthNbLine s 0 sr) (lineCend s (nthNbLine s 0 sr)) 0 = tgt
        · simp only [h1, true_or, ↓reduceIte]
          exact eb_ite_true (by simpa [h1] using eb_eq hfi ha1) (eb_num 1)
        · simp only [h1, false_or]
          apply eb_ite_false (by simpa [h1] using eb_eq hfi ha1)
          by_cases h2 : sLineField s (nthNbLine s 0 sr) (lineCend s (nthNbLine s 0 sr)) 2 = tgt
          · simp only [h2, ↓reduceIte]
            exact eb_ite_true (by simpa [h2] using eb_eq hfj ha1) (eb_num 1)
          · simp only [h2, ↓reduceIte]
            apply eb_ite_false (by simpa [h2] using eb_eq hfj ha1)
            exact eb_ext_self "f34" (by decide) (el_cons ha0 (el_cons ha1 (el_cons (eb_add ha2 (eb_num 1)) (el_cons ha3 el_nil))))
              (by simp only [g, onBytes_bytes, onNat_nat, show tot - (sr + 1) < tot - sr by omega, ↓reduceDIte])
termination_by tot - sr

theorem vc_f34 {ds : List Def} (sh : Shape ds) : ValidCall ds "f34" :=
  mk_vcBNNN (gf := g_f34) rfl (by sp4) fun s tgt sr tot _ _ hargs => f34_gives sh s tgt sr tot hargs

private theorem f33_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (ns col r tot : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int ns, .int col, .int r, .int tot] →
      Value ds env (.call "f33" args) (.int (checkSinksCol s ns col r tot)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f33 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] => onBytes v0 fun s' => onNat v1 fun ns' => onNat v2 fun col' => onNat v3 fun r' => onNat v4 fun tot' =>
        if h : tot' - r' < tot - r then some (.int (checkSinksCol s' ns' col' r' tot')) else none
    | _ => none
  let F := ext (only ["f2", "f34"]) "f33" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl
    · exact vc_f2 sh
    · exact vc_f34 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨ns', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨col', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨r', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨tot', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f33_gives sh s' ns' col' r' tot' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f33]; rw [checkSinksCol]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int ns), ("a2", .int col), ("a3", .int r), ("a4", .int tot)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int ns) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int col) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int r) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int tot) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_add ha3 (eb_num 1)
  by_cases hdone : r + 1 ≥ tot
  · simp only [hdone, ↓reduceDIte]
    exact eb_ite_true (by simpa [hdone] using eb_ge he0 ha4) (eb_num 1)
  · simp only [hdone, ↓reduceDIte]
    apply eb_ite_false (by simpa [hdone] using eb_ge he0 ha4)
    have hrec := eb_ext_self "f33" (by decide) (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons he0 (el_cons ha4 el_nil)))))
      (by simp only [g, onBytes_bytes, onNat_nat, show tot - (r + 1) < tot - r by omega, ↓reduceDIte]; rfl)
    have h34 := eb_ext_g "f34" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha3 (el_cons he0 (el_cons ha4 el_nil)))) (by simp only [g_f34, onBytes_bytes, onNat_nat]; rfl)
    by_cases hused : rowUsedAfter s r (r + 1) tot = 1
    · simp only [hused, ↓reduceIte]
      exact eb_ite_true (by simpa [hused] using eb_eq h34 (eb_num 1)) hrec
    · simp only [hused, ↓reduceIte]
      apply eb_ite_false (by simpa [hused] using eb_eq h34 (eb_num 1))
      have hv0 := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons (eb_num 0) el_nil))))) (by simp only [g_f2, onBytes_bytes, onNat_nat]; rfl)
      have hv1 := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons ha3 (el_cons (eb_num 1) el_nil))))) (by simp only [g_f2, onBytes_bytes, onNat_nat]; rfl)
      have h00 := eb_and (eb_eq hv0 (eb_num 0)) (eb_eq hv1 (eb_num 0))
      by_cases hfail : evalColW s ns col r 0 = 0 ∧ evalColW s ns col r 1 = 0
      · simp only [hfail, and_self, ↓reduceIte]
        exact eb_ite_true (by simpa [hfail] using h00) (eb_num 0)
      · simp only [hfail, ↓reduceIte]
        rw [and_decide_false hfail] at h00
        exact eb_ite_false h00 hrec
termination_by tot - r

theorem vc_f33 {ds : List Def} (sh : Shape ds) : ValidCall ds "f33" :=
  mk_vcBNNNN (gf := g_f33) rfl (by sp5) fun s ns col r tot _ _ hargs => f33_gives sh s ns col r tot hargs

private theorem f1_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (ns tot col mc : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int ns, .int tot, .int col, .int mc] →
      Value ds env (.call "f1" args) (.int (checkCols s ns tot col mc)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f1 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] => onBytes v0 fun s' => onNat v1 fun ns' => onNat v2 fun tot' => onNat v3 fun col' => onNat v4 fun mc' =>
        if h : mc' - col' < mc - col then some (.int (checkCols s' ns' tot' col' mc')) else none
    | _ => none
  let F := ext (only ["f2", "f33"]) "f1" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl
    · exact vc_f2 sh
    · exact vc_f33 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨ns', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨tot', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨col', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨mc', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f1_gives sh s' ns' tot' col' mc' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f1]; rw [checkCols]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int ns), ("a2", .int tot), ("a3", .int col), ("a4", .int mc)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int ns) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int tot) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int col) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int mc) := rfl
  change evalBody F env0 _ = _
  by_cases hdone : col ≥ mc
  · simp only [hdone, ↓reduceDIte]
    exact eb_ite_true (by simpa [hdone] using eb_ge ha3 ha4) (eb_num 1)
  · simp only [hdone, ↓reduceDIte]
    apply eb_ite_false (by simpa [hdone] using eb_ge ha3 ha4)
    by_cases htot : tot = 0
    · simp only [htot, ↓reduceIte]
      exact eb_ite_true (by simpa [htot] using eb_eq ha2 (eb_num 0)) (eb_num 0)
    · simp only [htot, ↓reduceIte]
      apply eb_ite_false (by simpa [htot] using eb_eq ha2 (eb_num 0))
      have h33 := eb_ext_g "f33" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha3 (el_cons ha1 (el_cons ha2 el_nil))))) (by simp only [g_f33, onBytes_bytes, onNat_nat]; rfl)
      by_cases hsk : checkSinksCol s ns col ns tot = 0
      · simp only [hsk, ↓reduceIte]
        exact eb_ite_true (by simpa [hsk] using eb_eq h33 (eb_num 0)) (eb_num 0)
      · simp only [hsk, ↓reduceIte]
        apply eb_ite_false (by simpa [hsk] using eb_eq h33 (eb_num 0))
        have he0 := eb_sub ha2 (eb_num 1) (by omega)
        have he2 := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha3 (el_cons he0 (el_cons (eb_num 0) el_nil))))) (by simp only [g_f2, onBytes_bytes, onNat_nat]; rfl)
        have he3 := eb_ext_g "f2" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha3 (el_cons he0 (el_cons (eb_num 1) el_nil))))) (by simp only [g_f2, onBytes_bytes, onNat_nat]; rfl)
        have hrec := eb_ext_self "f1" (by decide) (el_cons ha0 (el_cons ha1 (el_cons ha2 (el_cons (eb_add ha3 (eb_num 1)) (el_cons ha4 el_nil)))))
          (by simp only [g, onBytes_bytes, onNat_nat, show mc - (col + 1) < mc - col by omega, ↓reduceDIte]; rfl)
        by_cases hc0 : col = 0
        · simp only [hc0, ↓reduceIte]
          apply eb_ite_true (by simpa [hc0] using eb_eq ha3 (eb_num 0))
          have hbad := eb_or (eb_and (eb_eq he2 (eb_num 0)) (eb_eq he3 (eb_num 0))) (eb_ge he2 (eb_num W62))
          by_cases hb : (evalColW s ns 0 (tot - 1) 0 = 0 ∧ evalColW s ns 0 (tot - 1) 1 = 0) ∨ evalColW s ns 0 (tot - 1) 0 ≥ W62
          · simp only [hb, ↓reduceIte]
            have ht : ((decide (evalColW s ns col (tot - 1) 0 = 0) && decide (evalColW s ns col (tot - 1) 1 = 0)) || decide (W62 ≤ evalColW s ns col (tot - 1) 0)) = true := by
              subst hc0
              rcases hb with ⟨h1, h2⟩ | h3
              · simp [h1, h2]
              · simp [h3]
            rw [ht] at hbad; exact eb_ite_true hbad (eb_num 0)
          · simp only [hb, ↓reduceIte]
            have hf : ((decide (evalColW s ns col (tot - 1) 0 = 0) && decide (evalColW s ns col (tot - 1) 1 = 0)) || decide (W62 ≤ evalColW s ns col (tot - 1) 0)) = false := by
              subst hc0
              have h1 : ¬(evalColW s ns 0 (tot - 1) 0 = 0 ∧ evalColW s ns 0 (tot - 1) 1 = 0) := fun q => hb (Or.inl q)
              have h2 : ¬(W62 ≤ evalColW s ns 0 (tot - 1) 0) := fun q => hb (Or.inr q)
              rw [and_decide_false h1, decide_eq_false h2]; rfl
            rw [hf] at hbad; exact eb_ite_false hbad (by simpa [hc0] using hrec)
        · simp only [hc0, ↓reduceIte]
          apply eb_ite_false (by simpa [hc0] using eb_eq ha3 (eb_num 0))
          have hbad := eb_or (eb_ne he2 (eb_num W62)) (eb_ne he3 (eb_num 0))
          by_cases hb : evalColW s ns col (tot - 1) 0 ≠ W62 ∨ evalColW s ns col (tot - 1) 1 ≠ 0
          · simp only [hb, ↓reduceIte]
            rw [or_decide_true hb] at hbad; exact eb_ite_true hbad (eb_num 0)
          · simp only [hb, ↓reduceIte]
            rw [or_decide_false hb] at hbad; exact eb_ite_false hbad hrec
termination_by mc - col

theorem vc_f1 {ds : List Def} (sh : Shape ds) : ValidCall ds "f1" :=
  mk_vcBNNNN (gf := g_f1) rfl (by sp5) fun s ns tot col mc _ _ hargs => f1_gives sh s ns tot col mc hargs

/-! ## Line validators (`f36, f38, f37, f40, f39`) -/

theorem vc_f36 {ds : List Def} (sh : Shape ds) : ValidCall ds "f36" :=
  mk_vcBNN (gf := g_f36) rfl (by sp3) fun s p ce env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f36 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f17", "f18"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl
      · exact vc_f17 sh
      · exact vc_f18 sh
    apply evalBody_sound hF
    dsimp only [def_f36, qLineValid]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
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
      have htag := eb_and (eb_eq he1 (eb_add he0 (eb_num 1))) (eb_eq hidx (eb_num 113))
      by_cases hqt : tokEnd s (skipSp s p ce) ce = skipSp s p ce + 1 ∧ byteAt s (skipSp s p ce) = 113
      · simp only [hqt, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hqt] using htag)
        have htail := eb_g "f18" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat, hqt.1]; rfl)
        by_cases htr : skipSp s (skipSp s p ce + 1) ce ≥ ce
        · simp only [htr, ↓reduceIte]
          exact eb_ite_true (by simpa [htr] using eb_ge htail ha2) (eb_num 1)
        · simp only [htr, ↓reduceIte]
          exact eb_ite_false (by simpa [htr] using eb_ge htail ha2) (eb_num 0)
      · simp only [hqt, ↓reduceIte]
        rw [and_decide_false hqt] at htag; exact eb_ite_false htag (eb_num 0)

private theorem f38_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce seen : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int seen] →
      Value ds env (.call "f38" args) (.int (sFieldsCount s p ce seen)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f38 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun seen' =>
        if h : ce' - p' < ce - p then some (.int (sFieldsCount s' p' ce' seen')) else none
    | _ => none
  let F := ext (only ["f17", "f18", "f20"]) "f38" g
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
      obtain ⟨seen', rfl, hg4⟩ := onNat_elim hg3
      split at hg4
      · rename_i hlt; injection hg4 with hv; subst hv; exact f38_gives sh s' p' ce' seen' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f38]; rw [sFieldsCount]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int seen)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int seen) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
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
    have he1 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num 0)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      have h20 := eb_ext_g "f20" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f20, onBytes_bytes, onNat_nat]; rfl)
      by_cases hnat : parseNat126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) ≥ B126
      · simp only [hnat, ↓reduceIte]
        exact eb_ite_true (by simpa [hnat] using eb_ge h20 (eb_num B126)) (eb_num 0)
      · simp only [hnat, ↓reduceIte]
        apply eb_ite_false (by simpa [hnat] using eb_ge h20 (eb_num B126))
        exact eb_ext_self "f38" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_add ha3 (eb_num 1)) el_nil))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f38 {ds : List Def} (sh : Shape ds) : ValidCall ds "f38" :=
  mk_vcBNNN (gf := g_f38) rfl (by sp4) fun s p ce seen _ _ hargs => f38_gives sh s p ce seen hargs

theorem vc_f37 {ds : List Def} (sh : Shape ds) : ValidCall ds "f37" :=
  mk_vcBNNN (gf := g_f37) rfl (by sp4) fun s p ce rl env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f37 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f17", "f18", "f19", "f38"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl | rfl
      · exact vc_f17 sh
      · exact vc_f18 sh
      · exact vc_f19 sh
      · exact vc_f38 sh
    apply evalBody_sound hF
    dsimp only [def_f37, sLineValid]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int rl)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.int rl) := rfl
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
      have htag := eb_or (eb_ne he1 (eb_add he0 (eb_num 1))) (eb_ne hidx (eb_num 115))
      by_cases hnt : tokEnd s (skipSp s p ce) ce ≠ skipSp s p ce + 1 ∨ byteAt s (skipSp s p ce) ≠ 115
      · simp only [hnt, ↓reduceIte]
        rw [or_decide_true hnt] at htag; exact eb_ite_true htag (eb_num 0)
      · simp only [hnt, ↓reduceIte]
        rw [or_decide_false hnt] at htag; apply eb_ite_false htag
        have h38 := eb_g "f38" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f38, onBytes_bytes, onNat_nat]; rfl)
        by_cases hc5 : sFieldsCount s (tokEnd s (skipSp s p ce) ce) ce 0 = 5
        · rw [ite_eq_right_iff.mpr fun h0 => absurd hc5 h0]
          apply eb_ite_false (by simpa [hc5] using eb_ne h38 (eb_num 5))
          have hf0 := eb_g "f19" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 0) el_nil)))) (by simp only [g_f19, onBytes_bytes, onNat_nat]; rfl)
          by_cases h0 : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 0 ≥ rl
          · simp only [h0, ↓reduceIte]; exact eb_ite_true (by simpa [h0] using eb_ge hf0 ha3) (eb_num 0)
          · simp only [h0, ↓reduceIte]; apply eb_ite_false (by simpa [h0] using eb_ge hf0 ha3)
            have hf1 := eb_g "f19" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 1) el_nil)))) (by simp only [g_f19, onBytes_bytes, onNat_nat]; rfl)
            by_cases h1' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 1 = 0
            · simp only [h1', ↓reduceIte]; exact eb_ite_true (by simpa [h1'] using eb_eq hf1 (eb_num 0)) (eb_num 0)
            · simp only [h1', ↓reduceIte]; apply eb_ite_false (by simpa [h1'] using eb_eq hf1 (eb_num 0))
              have hf2 := eb_g "f19" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 2) el_nil)))) (by simp only [g_f19, onBytes_bytes, onNat_nat]; rfl)
              by_cases h2' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 2 ≥ rl
              · simp only [h2', ↓reduceIte]; exact eb_ite_true (by simpa [h2'] using eb_ge hf2 ha3) (eb_num 0)
              · simp only [h2', ↓reduceIte]; apply eb_ite_false (by simpa [h2'] using eb_ge hf2 ha3)
                have hf3 := eb_g "f19" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 3) el_nil)))) (by simp only [g_f19, onBytes_bytes, onNat_nat]; rfl)
                by_cases h3' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 3 = 0
                · simp only [h3', ↓reduceIte]; exact eb_ite_true (by simpa [h3'] using eb_eq hf3 (eb_num 0)) (eb_num 0)
                · simp only [h3', ↓reduceIte]; apply eb_ite_false (by simpa [h3'] using eb_eq hf3 (eb_num 0))
                  have hf4 := eb_g "f19" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 4) el_nil)))) (by simp only [g_f19, onBytes_bytes, onNat_nat]; rfl)
                  by_cases h4' : sFieldScan s (tokEnd s (skipSp s p ce) ce) ce 4 = 0
                  · simp only [h4', ↓reduceIte]; exact eb_ite_true (by simpa [h4'] using eb_eq hf4 (eb_num 0)) (eb_num 0)
                  · simp only [h4', ↓reduceIte]; exact eb_ite_false (by simpa [h4'] using eb_eq hf4 (eb_num 0)) (eb_num 1)
        · rw [ite_eq_left_iff.mpr fun h0 => absurd hc5 h0]
          exact eb_ite_true (by simpa [hc5] using eb_ne h38 (eb_num 5)) (eb_num 0)

private theorem f40_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce seen lz : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce, .int seen, .int lz] →
      Value ds env (.call "f40" args) (.int (rFieldsCount s p ce seen lz)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f40 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' => onNat v3 fun seen' => onNat v4 fun lz' =>
        if h : ce' - p' < ce - p then some (.int (rFieldsCount s' p' ce' seen' lz')) else none
    | _ => none
  let F := ext (only ["f17", "f18", "f29"]) "f40" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f17 sh
    · exact vc_f18 sh
    · exact vc_f29 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨seen', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨lz', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f40_gives sh s' p' ce' seen' lz' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f40]; rw [rFieldsCount]
  let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce), ("a3", .int seen), ("a4", .int lz)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int seen) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int lz) := rfl
  change evalBody F env0 _ = _
  have he0 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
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
    have he1 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
    have h2 := eb_or (eb_le he1 he0) (eb_gt he1 ha2)
    by_cases hte : tokEnd s (skipSp s p ce) ce ≤ skipSp s p ce ∨ tokEnd s (skipSp s p ce) ce > ce
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_true hte] at h2; exact eb_ite_true h2 (eb_num 0)
    · simp only [hte, ↓reduceDIte]
      rw [or_decide_false hte] at h2; apply eb_ite_false h2
      have he2 := eb_ext_g "f29" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons he1 el_nil))) (by simp only [g_f29, onBytes_bytes, onNat_nat]; rfl)
      by_cases hv0 : parseS126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) = 0
      · simp only [hv0, ↓reduceIte]
        exact eb_ite_true (by simpa [hv0] using eb_eq he2 (eb_num 0)) (eb_num 0)
      · simp only [hv0, ↓reduceIte]
        apply eb_ite_false (by simpa [hv0] using eb_eq he2 (eb_num 0))
        have hlz : evalBody F env0 (ite_ (b "==" (c "f29" [v "a0", c "f18" [v "a0", v "a1", v "a2"], c "f17" [v "a0", c "f18" [v "a0", v "a1", v "a2"], v "a2"]]) (n B126)) (n 1) (n 0)) =
            some (.int (((if parseS126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) = B126 then 1 else 0) : Nat) : Int)) := by
          by_cases hzb : parseS126 s (skipSp s p ce) (tokEnd s (skipSp s p ce) ce) = B126
          · simp only [hzb, ↓reduceIte]; exact eb_ite_true (by simpa [hzb] using eb_eq he2 (eb_num B126)) (eb_num 1)
          · simp only [hzb, ↓reduceIte]; exact eb_ite_false (by simpa [hzb] using eb_eq he2 (eb_num B126)) (eb_num 0)
        exact eb_ext_self "f40" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_add ha3 (eb_num 1)) (el_cons hlz el_nil)))))
          (by simp only [g, onBytes_bytes, onNat_nat, show ce - tokEnd s (skipSp s p ce) ce < ce - p by omega, ↓reduceDIte])
termination_by ce - p

theorem vc_f40 {ds : List Def} (sh : Shape ds) : ValidCall ds "f40" :=
  mk_vcBNNNN (gf := g_f40) rfl (by sp5) fun s p ce seen lz _ _ hargs => f40_gives sh s p ce seen lz hargs

theorem vc_f39 {ds : List Def} (sh : Shape ds) : ValidCall ds "f39" :=
  mk_vcBNN (gf := g_f39) rfl (by sp3) fun s p ce env args hargs => by
    apply (Value.call (by decide) (by decide) (sh.find def_f39 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f17", "f18", "f40"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f17 sh
      · exact vc_f18 sh
      · exact vc_f40 sh
    apply evalBody_sound hF
    dsimp only [def_f39, rLineCols]
    let env0 : List (String × Val) := [("a0", .bytes s), ("a1", .int p), ("a2", .int ce)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes s) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ce) := rfl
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
        exact eb_g "f40" (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons (eb_num 0) (el_cons (eb_num 0) el_nil))))) (by simp only [g_f40, onBytes_bytes, onNat_nat, hr.1])
      · simp only [hr, ↓reduceIte]
        rw [and_decide_false hr] at htag; exact eb_ite_false htag (eb_num 0)

/-! ## Row equality, premise lookup, ASCII check (`f43, f42, f41, f44`) -/

private theorem f43_gives {ds : List Def} (sh : Shape ds) (a : List Nat) (pa ca : Nat) (b : List Nat) (pb cb : Nat) :
    ∀ {env args}, Values ds env args [.bytes a, .int pa, .int ca, .bytes b, .int pb, .int cb] →
      Value ds env (.call "f43" args) (.int (rFieldsEq a pa ca b pb cb)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f43 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5] => onBytes v0 fun a' => onNat v1 fun pa' => onNat v2 fun ca' =>
        onBytes v3 fun b' => onNat v4 fun pb' => onNat v5 fun cb' =>
          if h : ca' - pa' < ca - pa then some (.int (rFieldsEq a' pa' ca' b' pb' cb')) else none
    | _ => none
  let F := ext (only ["f17", "f18", "f29"]) "f43" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f17 sh
    · exact vc_f18 sh
    · exact vc_f29 sh) fun vs val hg e' args' ha' => by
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
      · rename_i hlt; injection hg6 with hv; subst hv; exact f43_gives sh a' pa' ca' b' pb' cb' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f43]; rw [rFieldsEq]
  let env0 : List (String × Val) := [("a0", .bytes a), ("a1", .int pa), ("a2", .int ca), ("a3", .bytes b), ("a4", .int pb), ("a5", .int cb)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes a) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int pa) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int ca) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.bytes b) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int pb) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int cb) := rfl
  change evalBody F env0 _ = _
  have he1 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
  have he0 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha3 (el_cons ha4 (el_cons ha5 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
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
      have he4 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
      have he5 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha3 (el_cons he0 (el_cons ha5 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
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
        have he7 := eb_ext_g "f29" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons he1 (el_cons he4 el_nil))) (by simp only [g_f29, onBytes_bytes, onNat_nat]; rfl)
        have hv2 := eb_ext_g "f29" (by decide) (by decide) (by decide) rfl (el_cons ha3 (el_cons he0 (el_cons he5 el_nil))) (by simp only [g_f29, onBytes_bytes, onNat_nat]; rfl)
        have hne := eb_or (eb_eq he7 (eb_num 0)) (eb_ne he7 hv2)
        by_cases hbad : parseS126 a (skipSp a pa ca) (tokEnd a (skipSp a pa ca) ca) = 0 ∨
                        parseS126 a (skipSp a pa ca) (tokEnd a (skipSp a pa ca) ca) ≠ parseS126 b (skipSp b pb cb) (tokEnd b (skipSp b pb cb) cb)
        · simp only [hbad, ↓reduceIte]
          rw [or_decide_true hbad] at hne; exact eb_ite_true hne (eb_num 0)
        · simp only [hbad, ↓reduceIte]
          rw [or_decide_false hbad] at hne; apply eb_ite_false hne
          exact eb_ext_self "f43" (by decide) (el_cons ha0 (el_cons he4 (el_cons ha2 (el_cons ha3 (el_cons he5 (el_cons ha5 el_nil))))))
            (by simp only [g, onBytes_bytes, onNat_nat, show ca - tokEnd a (skipSp a pa ca) ca < ca - pa by omega, ↓reduceDIte])
termination_by ca - pa

theorem vc_f43 {ds : List Def} (sh : Shape ds) : ValidCall ds "f43" := by
  intro vs val hs env args hargs
  rw [eb_lookup (show specTable.lookup "f43" = some g_f43 by rfl)] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    dsimp only [g_f43] at hs
    obtain ⟨a, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨pa, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨ca, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨b, rfl, hs4⟩ := onBytes_elim hs3
    obtain ⟨pb, rfl, hs5⟩ := onNat_elim hs4
    obtain ⟨cb, rfl, hs6⟩ := onNat_elim hs5
    injection hs6 with hv; subst hv; exact f43_gives sh a pa ca b pb cb hargs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f43] at hs; contradiction

theorem vc_f42 {ds : List Def} (sh : Shape ds) : ValidCall ds "f42" := by
  intro vs val hs env args hargs
  rw [eb_lookup (show specTable.lookup "f42" = some g_f42 by rfl)] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5] =>
    dsimp only [g_f42] at hs
    obtain ⟨a, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨pa, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨ca, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨b, rfl, hs4⟩ := onBytes_elim hs3
    obtain ⟨pb, rfl, hs5⟩ := onNat_elim hs4
    obtain ⟨cb, rfl, hs6⟩ := onNat_elim hs5
    injection hs6 with hv; subst hv
    apply (Value.call (by decide) (by decide) (sh.find def_f42 (by simp [expectedDefs])) rfl hargs _).mpr
    let F := only ["f17", "f18", "f43"]
    have hF : OracleOk ds F := only_ok fun f hf => by
      simp at hf; rcases hf with rfl | rfl | rfl
      · exact vc_f17 sh
      · exact vc_f18 sh
      · exact vc_f43 sh
    apply evalBody_sound hF
    dsimp only [def_f42, rLinesEq]
    let env0 : List (String × Val) := [("a0", .bytes a), ("a1", .int pa), ("a2", .int ca), ("a3", .bytes b), ("a4", .int pb), ("a5", .int cb)]
    have ha0 : evalBody F env0 (v "a0") = some (.bytes a) := rfl
    have ha1 : evalBody F env0 (v "a1") = some (.int pa) := rfl
    have ha2 : evalBody F env0 (v "a2") = some (.int ca) := rfl
    have ha3 : evalBody F env0 (v "a3") = some (.bytes b) := rfl
    have ha4 : evalBody F env0 (v "a4") = some (.int pb) := rfl
    have ha5 : evalBody F env0 (v "a5") = some (.int cb) := rfl
    change evalBody F env0 _ = _
    have he0 := eb_g "f18" (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons ha2 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
    have he1 := eb_g "f18" (by decide) (by decide) rfl (el_cons ha3 (el_cons ha4 (el_cons ha5 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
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
      have he2 := eb_g "f17" (by decide) (by decide) rfl (el_cons ha0 (el_cons he0 (el_cons ha2 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
      have he3 := eb_g "f17" (by decide) (by decide) rfl (el_cons ha3 (el_cons he1 (el_cons ha5 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
      have hia := eb_idx ha0 he0 (by omega)
      have hib := eb_idx ha3 he1 (by omega)
      have htag := eb_and (eb_and (eb_and (eb_eq he2 (eb_add he0 (eb_num 1))) (eb_eq hia (eb_num 114)))
                                  (eb_eq he3 (eb_add he1 (eb_num 1)))) (eb_eq hib (eb_num 114))
      by_cases hrr : tokEnd a (skipSp a pa ca) ca = skipSp a pa ca + 1 ∧ byteAt a (skipSp a pa ca) = 114 ∧
                     tokEnd b (skipSp b pb cb) cb = skipSp b pb cb + 1 ∧ byteAt b (skipSp b pb cb) = 114
      · simp only [hrr, and_self, ↓reduceIte]
        apply eb_ite_true (by simpa [hrr] using htag)
        exact eb_g "f43" (by decide) (by decide) rfl (el_cons ha0 (el_cons he2 (el_cons ha2 (el_cons ha3 (el_cons he3 (el_cons ha5 el_nil))))))
          (by simp only [g_f43, onBytes_bytes, onNat_nat, hrr.1, hrr.2.2.1])
      · simp only [hrr, ↓reduceIte]
        have htf : (((decide (tokEnd a (skipSp a pa ca) ca = skipSp a pa ca + 1) && decide (byteAt a (skipSp a pa ca) = 114)) &&
                     decide (tokEnd b (skipSp b pb cb) cb = skipSp b pb cb + 1)) && decide (byteAt b (skipSp b pb cb) = 114)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [htf] at htag; exact eb_ite_false htag (eb_num 0)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f42] at hs; contradiction

private theorem f41_gives {ds : List Def} (sh : Shape ds) (g_ : List Nat) (gp : Nat) (pr : List Nat) (rp re : Nat) :
    ∀ {env args}, Values ds env args [.bytes g_, .int gp, .bytes pr, .int rp, .int re] →
      Value ds env (.call "f41" args) (.int (rowInGiven g_ gp pr rp re)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f41 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4] => onBytes v0 fun g' => onNat v1 fun gp' => onBytes v2 fun pr' => onNat v3 fun rp' => onNat v4 fun re' =>
        if h : g'.length - gp' < g_.length - gp then some (.int (rowInGiven g' gp' pr' rp' re')) else none
    | _ => none
  let F := ext (only ["f18", "f24", "f26", "f42"]) "f41" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl
    · exact vc_f18 sh
    · exact vc_f24 sh
    · exact vc_f26 sh
    · exact vc_f42 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4] =>
      dsimp only [g] at hg
      obtain ⟨g', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨gp', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨pr', rfl, hg3⟩ := onBytes_elim hg2
      obtain ⟨rp', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨re', rfl, hg5⟩ := onNat_elim hg4
      split at hg5
      · rename_i hlt; injection hg5 with hv; subst hv; exact f41_gives sh g' gp' pr' rp' re' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f41]; rw [rowInGiven]
  let env0 : List (String × Val) := [("a0", .bytes g_), ("a1", .int gp), ("a2", .bytes pr), ("a3", .int rp), ("a4", .int re)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes g_) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int gp) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.bytes pr) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int rp) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int re) := rfl
  change evalBody F env0 _ = _
  by_cases hgp : gp ≥ g_.length
  · simp only [hgp, ↓reduceIte]
    exact eb_ite_true (by simpa [hgp] using eb_ge ha1 (eb_len ha0)) (eb_num 0)
  · simp only [hgp, ↓reduceIte]
    apply eb_ite_false (by simpa [hgp] using eb_ge ha1 (eb_len ha0))
    have he0 := eb_ext_g "f26" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have hbd := eb_or (eb_or (eb_or (eb_le he1 ha1) (eb_gt he1 (eb_len ha0))) (eb_lt he0 ha1)) (eb_gt he0 he1)
    by_cases h2 : lineNext g_ gp ≤ gp ∨ lineNext g_ gp > g_.length ∨ lineCend g_ gp < gp ∨ lineCend g_ gp > lineNext g_ gp
    · simp only [h2, ↓reduceIte]
      have ht : (((decide (lineNext g_ gp ≤ gp) || decide (g_.length < lineNext g_ gp)) || decide (lineCend g_ gp < gp)) || decide (lineNext g_ gp < lineCend g_ gp)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbd; exact eb_ite_true hbd (eb_num 0)
    · simp only [h2, ↓reduceIte]
      have hf : (((decide (lineNext g_ gp ≤ gp) || decide (g_.length < lineNext g_ gp)) || decide (lineCend g_ gp < gp)) || decide (lineNext g_ gp < lineCend g_ gp)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbd; apply eb_ite_false hbd
      have h18 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons he0 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
      have h42 := eb_ext_g "f42" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons he0 (el_cons ha2 (el_cons ha3 (el_cons ha4 el_nil)))))) (by simp only [g_f42, onBytes_bytes, onNat_nat]; rfl)
      have hhit := eb_and (eb_lt h18 he0) (eb_eq h42 (eb_num 1))
      by_cases hh : skipSp g_ gp (lineCend g_ gp) < lineCend g_ gp ∧ rLinesEq g_ gp (lineCend g_ gp) pr rp re = 1
      · simp only [hh, and_self, ↓reduceIte]
        exact eb_ite_true (by simpa [hh] using hhit) (eb_num 1)
      · simp only [hh, ↓reduceIte]
        rw [and_decide_false hh] at hhit; apply eb_ite_false hhit
        exact eb_ext_self "f41" (by decide) (el_cons ha0 (el_cons he1 (el_cons ha2 (el_cons ha3 (el_cons ha4 el_nil)))))
          (by simp only [g, onBytes_bytes, onNat_nat, show g_.length - lineNext g_ gp < g_.length - gp by omega, ↓reduceDIte])
termination_by g_.length - gp

theorem vc_f41 {ds : List Def} (sh : Shape ds) : ValidCall ds "f41" := by
  intro vs val hs env args hargs
  rw [eb_lookup (show specTable.lookup "f41" = some g_f41 by rfl)] at hs
  match vs with
  | [v0, v1, v2, v3, v4] =>
    dsimp only [g_f41] at hs
    obtain ⟨g_, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨gp, rfl, hs2⟩ := onNat_elim hs1
    obtain ⟨pr, rfl, hs3⟩ := onBytes_elim hs2
    obtain ⟨rp, rfl, hs4⟩ := onNat_elim hs3
    obtain ⟨re, rfl, hs5⟩ := onNat_elim hs4
    injection hs5 with hv; subst hv; exact f41_gives sh g_ gp pr rp re hargs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    dsimp only [g_f41] at hs; contradiction

private theorem f44_gives {ds : List Def} (sh : Shape ds) (s : List Nat) (p ce : Nat) :
    ∀ {env args}, Values ds env args [.bytes s, .int p, .int ce] →
      Value ds env (.call "f44" args) (.int (lineAsciiOk s p ce)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f44 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2] => onBytes v0 fun s' => onNat v1 fun p' => onNat v2 fun ce' =>
        if h : ce' - p' < ce - p then some (.int (lineAsciiOk s' p' ce')) else none
    | _ => none
  let F := ext emptyOracle "f44" g
  have hF : OracleOk ds F := ext_ok (emptyOracle_ok ds) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2] =>
      dsimp only [g] at hg
      obtain ⟨s', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      obtain ⟨ce', rfl, hg3⟩ := onNat_elim hg2
      split at hg3
      · rename_i hlt; injection hg3 with hv; subst hv; exact f44_gives sh s' p' ce' ha'
      · contradiction
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f44]; rw [lineAsciiOk]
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
      exact eb_ext_self "f44" (by decide) (el_cons ha0 (el_cons (eb_add ha1 (eb_num 1)) (el_cons ha2 el_nil)))
        (by simp only [g, onBytes_bytes, onNat_nat, show ce - (p + 1) < ce - p by omega, ↓reduceDIte])
  · simp only [hlt, ↓reduceDIte]
    have ht : (decide (ce ≤ p) || decide (s.length ≤ p)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [ht] at hstop; exact eb_ite_true hstop (eb_num 1)
termination_by ce - p

theorem vc_f44 {ds : List Def} (sh : Shape ds) : ValidCall ds "f44" :=
  mk_vcBNN (gf := g_f44) rfl (by sp3) fun s p ce _ _ hargs => f44_gives sh s p ce hargs

/-! ## Top-level scanners and entry equation (`f35, f45, f0`) -/

private theorem f35_gives {ds : List Def} (sh : Shape ds)
    (g_ s : List Nat) (p ph ns nt mc w : Nat) :
    ∀ {env args}, Values ds env args [.bytes g_, .bytes s, .int p, .int ph, .int ns, .int nt, .int mc, .int w] →
      Value ds env (.call "f35" args) (.int (proofScan g_ s p ph ns nt mc w)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f35 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1, v2, v3, v4, v5, v6, v7] =>
        onBytes v0 fun g' => onBytes v1 fun s' => onNat v2 fun p' => onNat v3 fun ph' =>
        onNat v4 fun ns' => onNat v5 fun nt' => onNat v6 fun mc' => onNat v7 fun w' =>
          if h : s'.length - p' < s.length - p then some (.int (proofScan g' s' p' ph' ns' nt' mc' w')) else none
    | _ => none
  let F := ext (only ["f17", "f18", "f24", "f26", "f36", "f37", "f39", "f41", "f44"]) "f35" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vc_f17 sh
    · exact vc_f18 sh
    · exact vc_f24 sh
    · exact vc_f26 sh
    · exact vc_f36 sh
    · exact vc_f37 sh
    · exact vc_f39 sh
    · exact vc_f41 sh
    · exact vc_f44 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1, v2, v3, v4, v5, v6, v7] =>
      dsimp only [g] at hg
      obtain ⟨g', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨s', rfl, hg2⟩ := onBytes_elim hg1
      obtain ⟨p', rfl, hg3⟩ := onNat_elim hg2
      obtain ⟨ph', rfl, hg4⟩ := onNat_elim hg3
      obtain ⟨ns', rfl, hg5⟩ := onNat_elim hg4
      obtain ⟨nt', rfl, hg6⟩ := onNat_elim hg5
      obtain ⟨mc', rfl, hg7⟩ := onNat_elim hg6
      obtain ⟨w', rfl, hg8⟩ := onNat_elim hg7
      split at hg8
      · rename_i hlt; injection hg8 with hv; subst hv; exact f35_gives sh g' s' p' ph' ns' nt' mc' w' ha'
      · contradiction
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f35]; rw [proofScan]
  let env0 : List (String × Val) :=
    [("a0", .bytes g_), ("a1", .bytes s), ("a2", .int p), ("a3", .int ph),
     ("a4", .int ns), ("a5", .int nt), ("a6", .int mc), ("a7", .int w)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes g_) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.bytes s) := rfl
  have ha2 : evalBody F env0 (v "a2") = some (.int p) := rfl
  have ha3 : evalBody F env0 (v "a3") = some (.int ph) := rfl
  have ha4 : evalBody F env0 (v "a4") = some (.int ns) := rfl
  have ha5 : evalBody F env0 (v "a5") = some (.int nt) := rfl
  have ha6 : evalBody F env0 (v "a6") = some (.int mc) := rfl
  have ha7 : evalBody F env0 (v "a7") = some (.int w) := rfl
  change evalBody F env0 _ = _
  have he2 := eb_add ha4 ha5
  have he3 := eb_eq ha3 (eb_num 2)
  have he4 := eb_eq ha4 (eb_num 0)
  have he5 := eb_ge he2 (eb_num 256)
  by_cases hp : p ≥ s.length
  · simp only [hp, ↓reduceDIte]
    apply eb_ite_true (by simpa [hp] using eb_ge ha2 (eb_len ha1))
    have hfin := eb_and (eb_and he3 (eb_ge ha4 (eb_num 1))) (eb_le he2 (eb_num 256))
    by_cases hf : ph = 2 ∧ ns ≥ 1 ∧ ns + nt ≤ 256
    · simp only [hf, and_self, ↓reduceIte]
      have ht : ((decide (ph = 2) && decide (1 ≤ ns)) && decide (ns + nt ≤ 256)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hfin; apply eb_ite_true hfin
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte]; exact eb_ite_true (by simpa [hw0] using eb_eq ha7 (eb_num 0)) (eb_num 1)
      · simp only [hw0, ↓reduceIte]; apply eb_ite_false (by simpa [hw0] using eb_eq ha7 (eb_num 0))
        by_cases hw1 : w = 1
        · simp only [hw1, ↓reduceIte]; exact eb_ite_true (by simpa [hw1] using eb_eq ha7 (eb_num 1)) ha4
        · simp only [hw1, ↓reduceIte]; apply eb_ite_false (by simpa [hw1] using eb_eq ha7 (eb_num 1))
          by_cases hw2 : w = 2
          · simp only [hw2, ↓reduceIte]; exact eb_ite_true (by simpa [hw2] using eb_eq ha7 (eb_num 2)) ha5
          · simp only [hw2, ↓reduceIte]; exact eb_ite_false (by simpa [hw2] using eb_eq ha7 (eb_num 2)) ha6
    · simp only [hf, ↓reduceIte]
      have hff : ((decide (ph = 2) && decide (1 ≤ ns)) && decide (ns + nt ≤ 256)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hff] at hfin; exact eb_ite_false hfin (eb_num 0)
  · simp only [hp, ↓reduceDIte]
    apply eb_ite_false (by simpa [hp] using eb_ge ha2 (eb_len ha1))
    have he0 := eb_ext_g "f26" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 el_nil)) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 el_nil)) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have hbd := eb_or (eb_or (eb_or (eb_le he1 ha2) (eb_gt he1 (eb_len ha1))) (eb_lt he0 ha2)) (eb_gt he0 he1)
    by_cases h2 : lineNext s p ≤ p ∨ lineNext s p > s.length ∨ lineCend s p < p ∨ lineCend s p > lineNext s p
    · simp only [h2, ↓reduceDIte]
      have ht : (((decide (lineNext s p ≤ p) || decide (s.length < lineNext s p)) || decide (lineCend s p < p)) || decide (lineNext s p < lineCend s p)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbd; exact eb_ite_true hbd (eb_num 0)
    · simp only [h2, ↓reduceDIte]
      have hf : (((decide (lineNext s p ≤ p) || decide (s.length < lineNext s p)) || decide (lineCend s p < p)) || decide (lineNext s p < lineCend s p)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbd; apply eb_ite_false hbd
      have h44 := eb_ext_g "f44" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 (el_cons he0 el_nil))) (by simp only [g_f44, onBytes_bytes, onNat_nat]; rfl)
      by_cases hasc : lineAsciiOk s p (lineCend s p) = 0
      · simp only [hasc, ↓reduceIte]
        exact eb_ite_true (by simpa [hasc] using eb_eq h44 (eb_num 0)) (eb_num 0)
      · simp only [hasc, ↓reduceIte]
        apply eb_ite_false (by simpa [hasc] using eb_eq h44 (eb_num 0))
        have he6 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 (el_cons he0 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
        have hbl := eb_or (eb_lt he6 ha2) (eb_ge he6 he0)
        by_cases hq : skipSp s p (lineCend s p) < p ∨ skipSp s p (lineCend s p) ≥ lineCend s p
        · simp only [hq, ↓reduceIte]
          rw [or_decide_true hq] at hbl; apply eb_ite_true hbl
          exact eb_ext_self "f35" (by decide) (el_cons ha0 (el_cons ha1 (el_cons he1 (el_cons ha3 (el_cons ha4 (el_cons ha5 (el_cons ha6 (el_cons ha7 el_nil))))))))
            (by simp only [g, onBytes_bytes, onNat_nat, show s.length - lineNext s p < s.length - p by omega, ↓reduceDIte])
        · simp only [hq, ↓reduceIte]
          rw [or_decide_false hq] at hbl; apply eb_ite_false hbl
          by_cases hph2 : ph = 2
          · simp only [hph2, ↓reduceIte]
            exact eb_ite_true (by simpa [hph2] using he3) (eb_num 0)
          · simp only [hph2, ↓reduceIte]
            apply eb_ite_false (by simpa [hph2] using he3)
            have h17 := eb_ext_g "f17" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons he6 (el_cons he0 el_nil))) (by simp only [g_f17, onBytes_bytes, onNat_nat]; rfl)
            by_cases hte : tokEnd s (skipSp s p (lineCend s p)) (lineCend s p) = skipSp s p (lineCend s p) + 1
            · rw [ite_eq_right_iff.mpr fun h0 => absurd hte h0]
              apply eb_ite_false (by simpa [hte] using eb_ne h17 (eb_add he6 (eb_num 1)))
              have he8 := eb_idx ha1 he6 (by omega)
              by_cases hr : byteAt s (skipSp s p (lineCend s p)) = 114
              · simp only [hr, ↓reduceIte]
                apply eb_ite_true (by simpa [hr] using eb_eq he8 (eb_num 114))
                have hpr := eb_or (eb_ne ha3 (eb_num 0)) he5
                by_cases hbad : ph ≠ 0 ∨ ns + nt ≥ 256
                · simp only [hbad, ↓reduceIte]
                  rw [or_decide_true hbad] at hpr; exact eb_ite_true hpr (eb_num 0)
                · simp only [hbad, ↓reduceIte]
                  rw [or_decide_false hbad] at hpr; apply eb_ite_false hpr
                  have he7 := eb_ext_g "f39" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 (el_cons he0 el_nil))) (by simp only [g_f39, onBytes_bytes, onNat_nat]; rfl)
                  by_cases hc0 : rLineCols s p (lineCend s p) = 0
                  · simp only [hc0, ↓reduceIte]
                    exact eb_ite_true (by simpa [hc0] using eb_eq he7 (eb_num 0)) (eb_num 0)
                  · simp only [hc0, ↓reduceIte]
                    apply eb_ite_false (by simpa [hc0] using eb_eq he7 (eb_num 0))
                    have h41 := eb_ext_g "f41" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons (eb_num 0) (el_cons ha1 (el_cons ha2 (el_cons he0 el_nil))))) (by simp only [g_f41, onBytes_bytes, onNat_nat]; rfl)
                    by_cases hgv : rowInGiven g_ 0 s p (lineCend s p) = 0
                    · simp only [hgv, ↓reduceIte]
                      exact eb_ite_true (by simpa [hgv] using eb_eq h41 (eb_num 0)) (eb_num 0)
                    · simp only [hgv, ↓reduceIte]
                      apply eb_ite_false (by simpa [hgv] using eb_eq h41 (eb_num 0))
                      have hmc : evalBody F env0 (ite_ (b ">" (c "f39" [v "a1", v "a2", c "f26" [v "a1", v "a2"]]) (v "a6")) (c "f39" [v "a1", v "a2", c "f26" [v "a1", v "a2"]]) (v "a6")) =
                          some (.int (((if rLineCols s p (lineCend s p) > mc then rLineCols s p (lineCend s p) else mc) : Nat) : Int)) := by
                        by_cases hgt : rLineCols s p (lineCend s p) > mc
                        · simp only [hgt, ↓reduceIte]; exact eb_ite_true (by simpa [hgt] using eb_gt he7 ha6) he7
                        · simp only [hgt, ↓reduceIte]; exact eb_ite_false (by simpa [hgt] using eb_gt he7 ha6) ha6
                      exact eb_ext_self "f35" (by decide)
                        (el_cons ha0 (el_cons ha1 (el_cons he1 (el_cons (eb_num 0) (el_cons (eb_add ha4 (eb_num 1)) (el_cons ha5 (el_cons hmc (el_cons ha7 el_nil))))))))
                        (by simp only [g, onBytes_bytes, onNat_nat, show s.length - lineNext s p < s.length - p by omega, ↓reduceDIte])
              · simp only [hr, ↓reduceIte]
                apply eb_ite_false (by simpa [hr] using eb_eq he8 (eb_num 114))
                by_cases hs : byteAt s (skipSp s p (lineCend s p)) = 115
                · simp only [hs, ↓reduceIte]
                  apply eb_ite_true (by simpa [hs] using eb_eq he8 (eb_num 115))
                  have hps := eb_or he4 he5
                  by_cases hbad : ns = 0 ∨ ns + nt ≥ 256
                  · simp only [hbad, ↓reduceIte]
                    rw [or_decide_true hbad] at hps; exact eb_ite_true hps (eb_num 0)
                  · simp only [hbad, ↓reduceIte]
                    rw [or_decide_false hbad] at hps; apply eb_ite_false hps
                    have h37 := eb_ext_g "f37" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 (el_cons he0 (el_cons he2 el_nil)))) (by simp only [g_f37, onBytes_bytes, onNat_nat]; rfl)
                    by_cases hsv : sLineValid s p (lineCend s p) (ns + nt) = 0
                    · simp only [hsv, ↓reduceIte]
                      exact eb_ite_true (by simpa [hsv] using eb_eq h37 (eb_num 0)) (eb_num 0)
                    · simp only [hsv, ↓reduceIte]
                      apply eb_ite_false (by simpa [hsv] using eb_eq h37 (eb_num 0))
                      exact eb_ext_self "f35" (by decide)
                        (el_cons ha0 (el_cons ha1 (el_cons he1 (el_cons (eb_num 1) (el_cons ha4 (el_cons (eb_add ha5 (eb_num 1)) (el_cons ha6 (el_cons ha7 el_nil))))))))
                        (by simp only [g, onBytes_bytes, onNat_nat, show s.length - lineNext s p < s.length - p by omega, ↓reduceDIte])
                · simp only [hs, ↓reduceIte]
                  apply eb_ite_false (by simpa [hs] using eb_eq he8 (eb_num 115))
                  by_cases hqt : byteAt s (skipSp s p (lineCend s p)) = 113
                  · simp only [hqt, ↓reduceIte]
                    apply eb_ite_true (by simpa [hqt] using eb_eq he8 (eb_num 113))
                    have h36 := eb_ext_g "f36" (by decide) (by decide) (by decide) rfl (el_cons ha1 (el_cons ha2 (el_cons he0 el_nil))) (by simp only [g_f36, onBytes_bytes, onNat_nat]; rfl)
                    have hpq := eb_or he4 (eb_eq h36 (eb_num 0))
                    by_cases hbad : ns = 0 ∨ qLineValid s p (lineCend s p) = 0
                    · simp only [hbad, ↓reduceIte]
                      rw [or_decide_true hbad] at hpq; exact eb_ite_true hpq (eb_num 0)
                    · simp only [hbad, ↓reduceIte]
                      rw [or_decide_false hbad] at hpq; apply eb_ite_false hpq
                      exact eb_ext_self "f35" (by decide)
                        (el_cons ha0 (el_cons ha1 (el_cons he1 (el_cons (eb_num 2) (el_cons ha4 (el_cons ha5 (el_cons ha6 (el_cons ha7 el_nil))))))))
                        (by simp only [g, onBytes_bytes, onNat_nat, show s.length - lineNext s p < s.length - p by omega, ↓reduceDIte])
                  · simp only [hqt, ↓reduceIte]
                    exact eb_ite_false (by simpa [hqt] using eb_eq he8 (eb_num 113)) (eb_num 0)
            · rw [ite_eq_left_iff.mpr fun h0 => absurd hte h0]
              exact eb_ite_true (by simpa [hte] using eb_ne h17 (eb_add he6 (eb_num 1))) (eb_num 0)
termination_by s.length - p

theorem vc_f35 {ds : List Def} (sh : Shape ds) : ValidCall ds "f35" := by
  intro vs val hs env args hargs
  rw [eb_lookup (show specTable.lookup "f35" = some g_f35 by rfl)] at hs
  match vs with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    dsimp only [g_f35] at hs
    obtain ⟨g_, rfl, hs1⟩ := onBytes_elim hs
    obtain ⟨s, rfl, hs2⟩ := onBytes_elim hs1
    obtain ⟨p, rfl, hs3⟩ := onNat_elim hs2
    obtain ⟨ph, rfl, hs4⟩ := onNat_elim hs3
    obtain ⟨ns, rfl, hs5⟩ := onNat_elim hs4
    obtain ⟨nt, rfl, hs6⟩ := onNat_elim hs5
    obtain ⟨mc, rfl, hs7⟩ := onNat_elim hs6
    obtain ⟨w, rfl, hs8⟩ := onNat_elim hs7
    injection hs8 with hv; subst hv; exact f35_gives sh g_ s p ph ns nt mc w hargs
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => dsimp only [g_f35] at hs; contradiction

private theorem f45_gives {ds : List Def} (sh : Shape ds) (g_ : List Nat) (p : Nat) :
    ∀ {env args}, Values ds env args [.bytes g_, .int p] →
      Value ds env (.call "f45" args) (.int (givenValid g_ p)) := by
  intro env args hargs
  apply (Value.call (by decide) (by decide) (sh.find def_f45 (by simp [expectedDefs])) rfl hargs _).mpr
  let g : List Val → Option Val := fun
    | [v0, v1] => onBytes v0 fun g' => onNat v1 fun p' =>
        if h : g'.length - p' < g_.length - p then some (.int (givenValid g' p')) else none
    | _ => none
  let F := ext (only ["f18", "f24", "f26", "f39", "f44"]) "f45" g
  have hF : OracleOk ds F := ext_ok (only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact vc_f18 sh
    · exact vc_f24 sh
    · exact vc_f26 sh
    · exact vc_f39 sh
    · exact vc_f44 sh) fun vs val hg e' args' ha' => by
    match vs with
    | [v0, v1] =>
      dsimp only [g] at hg
      obtain ⟨g', rfl, hg1⟩ := onBytes_elim hg
      obtain ⟨p', rfl, hg2⟩ := onNat_elim hg1
      split at hg2
      · rename_i hlt; injection hg2 with hv; subst hv; exact f45_gives sh g' p' ha'
      · contradiction
    | [] | [_] | _ :: _ :: _ :: _ => dsimp only [g] at hg; contradiction
  apply evalBody_sound hF
  dsimp only [def_f45]; rw [givenValid]
  let env0 : List (String × Val) := [("a0", .bytes g_), ("a1", .int p)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes g_) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.int p) := rfl
  change evalBody F env0 _ = _
  by_cases hp : p ≥ g_.length
  · simp only [hp, ↓reduceIte]
    exact eb_ite_true (by simpa [hp] using eb_ge ha1 (eb_len ha0)) (eb_num 1)
  · simp only [hp, ↓reduceIte]
    apply eb_ite_false (by simpa [hp] using eb_ge ha1 (eb_len ha0))
    have he0 := eb_ext_g "f26" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f26, onBytes_bytes, onNat_nat]; rfl)
    have he1 := eb_ext_g "f24" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 el_nil)) (by simp only [g_f24, onBytes_bytes, onNat_nat]; rfl)
    have hbd := eb_or (eb_or (eb_or (eb_le he1 ha1) (eb_gt he1 (eb_len ha0))) (eb_lt he0 ha1)) (eb_gt he0 he1)
    by_cases h2 : lineNext g_ p ≤ p ∨ lineNext g_ p > g_.length ∨ lineCend g_ p < p ∨ lineCend g_ p > lineNext g_ p
    · simp only [h2, ↓reduceIte]
      have ht : (((decide (lineNext g_ p ≤ p) || decide (g_.length < lineNext g_ p)) || decide (lineCend g_ p < p)) || decide (lineNext g_ p < lineCend g_ p)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [ht] at hbd; exact eb_ite_true hbd (eb_num 0)
    · simp only [h2, ↓reduceIte]
      have hf : (((decide (lineNext g_ p ≤ p) || decide (g_.length < lineNext g_ p)) || decide (lineCend g_ p < p)) || decide (lineNext g_ p < lineCend g_ p)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hbd; apply eb_ite_false hbd
      have h44 := eb_ext_g "f44" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons he0 el_nil))) (by simp only [g_f44, onBytes_bytes, onNat_nat]; rfl)
      by_cases hasc : lineAsciiOk g_ p (lineCend g_ p) = 0
      · simp only [hasc, ↓reduceIte]
        exact eb_ite_true (by simpa [hasc] using eb_eq h44 (eb_num 0)) (eb_num 0)
      · simp only [hasc, ↓reduceIte]
        apply eb_ite_false (by simpa [hasc] using eb_eq h44 (eb_num 0))
        have hrec := eb_ext_self "f45" (by decide) (el_cons ha0 (el_cons he1 el_nil))
          (by simp only [g, onBytes_bytes, onNat_nat, show g_.length - lineNext g_ p < g_.length - p by omega, ↓reduceDIte]; rfl)
        have h18 := eb_ext_g "f18" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons he0 el_nil))) (by simp only [g_f18, onBytes_bytes, onNat_nat]; rfl)
        by_cases hbl : skipSp g_ p (lineCend g_ p) ≥ lineCend g_ p
        · simp only [hbl, ↓reduceIte]
          exact eb_ite_true (by simpa [hbl] using eb_ge h18 he0) hrec
        · simp only [hbl, ↓reduceIte]
          apply eb_ite_false (by simpa [hbl] using eb_ge h18 he0)
          have h39 := eb_ext_g "f39" (by decide) (by decide) (by decide) rfl (el_cons ha0 (el_cons ha1 (el_cons he0 el_nil))) (by simp only [g_f39, onBytes_bytes, onNat_nat]; rfl)
          by_cases hr : rLineCols g_ p (lineCend g_ p) = 0
          · simp only [hr, ↓reduceIte]
            exact eb_ite_true (by simpa [hr] using eb_eq h39 (eb_num 0)) (eb_num 0)
          · simp only [hr, ↓reduceIte]
            exact eb_ite_false (by simpa [hr] using eb_eq h39 (eb_num 0)) hrec
termination_by g_.length - p

theorem vc_f45 {ds : List Def} (sh : Shape ds) : ValidCall ds "f45" :=
  mk_vcBN (gf := g_f45) rfl (by sp2) fun g_ p _ _ hargs => f45_gives sh g_ p hargs

/-- **Main equation-bridge theorem:** under `Shape ds`, the decoded entry specification
    `call "f0" [a, b]` evaluates to `RefuteMath.refutesBytes g s`. -/
theorem f0_gives {ds : List Def} (sh : Shape ds) {env : List (String × Val)} {a b : SExpr} {g s : List Nat}
    (hg : Value ds env a (.bytes g)) (hs : Value ds env b (.bytes s)) :
    Value ds env (.call "f0" (.cons a (.cons b .nil))) (.int (refutesBytes g s)) := by
  have hargs : Values ds env (.cons a (.cons b .nil)) [.bytes g, .bytes s] :=
    Values.cons hg (Values.cons hs Values.nil)
  apply (Value.call (by decide) (by decide) (sh.find def_f0 (by simp [expectedDefs])) rfl hargs _).mpr
  let F := only ["f1", "f35", "f45"]
  have hF : OracleOk ds F := only_ok fun f hf => by
    simp at hf; rcases hf with rfl | rfl | rfl
    · exact vc_f1 sh
    · exact vc_f35 sh
    · exact vc_f45 sh
  apply evalBody_sound hF
  dsimp only [def_f0, refutesBytes]
  let env0 : List (String × Val) := [("a0", .bytes g), ("a1", .bytes s)]
  have ha0 : evalBody F env0 (v "a0") = some (.bytes g) := rfl
  have ha1 : evalBody F env0 (v "a1") = some (.bytes s) := rfl
  change evalBody F env0 _ = _
  have h45 := eb_g "f45" (by decide) (by decide) rfl (el_cons ha0 (el_cons (eb_num 0) el_nil)) (by simp only [g_f45, onBytes_bytes, onNat_nat]; rfl)
  by_cases hgv : givenValid g 0 = 0
  · simp only [hgv, ↓reduceIte]
    exact eb_ite_true (by simpa [hgv] using eb_eq h45 (eb_num 0)) (eb_num 0)
  · simp only [hgv, ↓reduceIte]
    apply eb_ite_false (by simpa [hgv] using eb_eq h45 (eb_num 0))
    have hok := eb_g "f35" (by decide) (by decide) rfl
      (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) el_nil))))))))
      (by simp only [g_f35, onBytes_bytes, onNat_nat]; rfl)
    by_cases hps : proofScan g s 0 0 0 0 0 0 = 0
    · simp only [hps, ↓reduceIte]
      exact eb_ite_true (by simpa [hps] using eb_eq hok (eb_num 0)) (eb_num 0)
    · simp only [hps, ↓reduceIte]
      apply eb_ite_false (by simpa [hps] using eb_eq hok (eb_num 0))
      have he0 := eb_g "f35" (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 1) el_nil))))))))
        (by simp only [g_f35, onBytes_bytes, onNat_nat]; rfl)
      have he1 := eb_g "f35" (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 2) el_nil))))))))
        (by simp only [g_f35, onBytes_bytes, onNat_nat]; rfl)
      have he2 := eb_g "f35" (by decide) (by decide) rfl
        (el_cons ha0 (el_cons ha1 (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 0) (el_cons (eb_num 3) el_nil))))))))
        (by simp only [g_f35, onBytes_bytes, onNat_nat]; rfl)
      have he3 := eb_add he0 he1
      have hcap := eb_or (eb_or (eb_or (eb_gt he0 (eb_num 256)) (eb_gt he1 (eb_num 256))) (eb_gt he3 (eb_num 256))) (eb_gt he2 (eb_num 1048576))
      by_cases hc : proofScan g s 0 0 0 0 0 1 > 256 ∨ proofScan g s 0 0 0 0 0 2 > 256 ∨
                    proofScan g s 0 0 0 0 0 1 + proofScan g s 0 0 0 0 0 2 > 256 ∨ proofScan g s 0 0 0 0 0 3 > 1048576
      · simp only [hc, ↓reduceIte]
        have ht : (((decide (256 < proofScan g s 0 0 0 0 0 1) || decide (256 < proofScan g s 0 0 0 0 0 2)) ||
                    decide (256 < proofScan g s 0 0 0 0 0 1 + proofScan g s 0 0 0 0 0 2)) || decide (1048576 < proofScan g s 0 0 0 0 0 3)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [ht] at hcap; exact eb_ite_true hcap (eb_num 0)
      · simp only [hc, ↓reduceIte]
        have hf : (((decide (256 < proofScan g s 0 0 0 0 0 1) || decide (256 < proofScan g s 0 0 0 0 0 2)) ||
                    decide (256 < proofScan g s 0 0 0 0 0 1 + proofScan g s 0 0 0 0 0 2)) || decide (1048576 < proofScan g s 0 0 0 0 0 3)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hf] at hcap; apply eb_ite_false hcap
        exact eb_g "f1" (by decide) (by decide) rfl
          (el_cons ha1 (el_cons he0 (el_cons he3 (el_cons (eb_num 0) (el_cons he2 el_nil)))))
          (by simp only [g_f1, onBytes_bytes, onNat_nat])

end RefuteBridge
