import FastB3Common

/-!
Bridge proofs for all 24 x86-64 AVX-512 16-way/32-way parallel definitions (`m3__lane` .. `tail_cv_spec`)
in `carol_b3stdin_fast_x86_64.acc`, discharging `FastB3Common.SideAndTail` and proving
`FastB3X86.outExpr_gives`: for EVERY finite input `msg` (`msg.length < 2^64`),
`hex64_nl(bytes_of(b3_hash(stdin)))` equals `FastBlakeModel.b3stdinOutput msg`.
-/

namespace FastB3X86
open Ode FastBlakeModel FastB3Eval FastB3CommonDefs FastB3X86Defs FastB3Common

/-! ## 1. 16-Lane AVX-512 Engine (`m3__lane`, `m3__group`, `m4__reverse`) & Tree Reduction -/

def rev4 (i : Nat) : Nat :=
  i % 2 * 8 + i / 2 % 2 * 4 + i / 4 % 2 * 2 + i / 8

theorem rev4_lt (i : Nat) (hi : i < 16) : rev4 i < 16 := by unfold rev4; omega

theorem m4__reverse_gives {ds : List Def} (sx : X86Shape ds) (i : Nat) :
    Gives ds "m4__reverse" [.int i] (.int (rev4 i)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__reverse (by rfl) actual _).mpr
  unfold rev4
  exact addN (addN (addN
    (mulN (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 8))
    (mulN (remN (divN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 2) (by decide)) (lit _ _ 4)))
    (mulN (remN (divN (Value.name rfl) (lit _ _ 4) (by decide)) (lit _ _ 2) (by decide)) (lit _ _ 2)))
    (divN (Value.name rfl) (lit _ _ 8) (by decide))

private theorem lane16_on {ds : List Def} {env : List (String × Val)} {a : SExpr}
    {count i j : Nat} {ws : Nat → List Nat}
    (xs : Value ds env a (grid 16 count ws))
    (hi : i < 16) (hj : j < count) (hi_val : Num ds env (.name "i") i) :
    Value ds env (if j = 0 then .index a (.name "i") else .index a (.bin "+" (.name "i") (.num ((16 * j : Nat) : Int))))
      (.word ((ws i).getD j 0)) := by
  split
  · next hz => subst hz; exact gridAt xs hi_val hi hj (by omega)
  · exact gridAt xs (addN hi_val (lit _ _ (16 * j))) hi hj (by omega)

theorem m3__lane_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl i : Nat) (hi : i < 16) :
    Gives ds "m3__lane" [cvsW 16 hs, blocksW 16 ms, controlsW 16 ts n fl, .int i]
      (blockVal (compress (hs i) (ms i) (ts i) n fl)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m3__lane (by rfl) actual _).mpr
  have hx : ∀ j : Nat, j < 8 →
      Value ds (d_m3__lane.params.zip [cvsW 16 hs, blocksW 16 ms, controlsW 16 ts n fl, .int i])
        (if j = 0 then .index (.name "cv") (.name "i")
         else .index (.name "cv") (.bin "+" (.name "i") (.num ((16 * j : Nat) : Int))))
        (.word ((hs i).words.getD j 0)) := fun j hj =>
    lane16_on (ws := fun k => (hs k).words) (Value.name (x := "cv") rfl) hi hj (Value.name (x := "i") rfl)
  have hm_ctl : ∀ j : Nat, j < 4 →
      Value ds (d_m3__lane.params.zip [cvsW 16 hs, blocksW 16 ms, controlsW 16 ts n fl, .int i])
        (if j = 0 then .index (.name "meta") (.name "i")
         else .index (.name "meta") (.bin "+" (.name "i") (.num ((16 * j : Nat) : Int))))
        (.word (([(word (ts i)).val, (word (ts i / 2 ^ 32)).val, (word n).val, (word fl).val]).getD j 0)) :=
    fun j hj => lane16_on (ws := fun k => [(word (ts k)).val, (word (ts k / 2 ^ 32)).val, (word n).val, (word fl).val])
      (Value.name (x := "meta") rfl) hi hj (Value.name (x := "i") rfl)
  have hs0 : Value ds (d_m3__lane.params.zip [cvsW 16 hs, blocksW 16 ms, controlsW 16 ts n fl, .int i])
      (.list (.cons (.index (.name "cv") (.name "i"))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 16)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 32)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 48)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 64)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 80)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 96)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 112)))
        (.cons (.call "word" (.cons (.num 1779033703) .nil))
        (.cons (.call "word" (.cons (.num 3144134277) .nil))
        (.cons (.call "word" (.cons (.num 1013904242) .nil))
        (.cons (.call "word" (.cons (.num 2773480762) .nil))
        (.cons (.index (.name "meta") (.name "i"))
        (.cons (.index (.name "meta") (.bin "+" (.name "i") (.num 16)))
        (.cons (.index (.name "meta") (.bin "+" (.name "i") (.num 32)))
        (.cons (.index (.name "meta") (.bin "+" (.name "i") (.num 48))) .nil)))))))))))))))))
      (blockVal (start (hs i) (ts i) n fl)) := by
    apply listVal
    exact .cons (hx 0 (by decide)) (.cons (hx 1 (by decide)) (.cons (hx 2 (by decide))
      (.cons (hx 3 (by decide)) (.cons (hx 4 (by decide)) (.cons (hx 5 (by decide))
      (.cons (hx 6 (by decide)) (.cons (hx 7 (by decide))
      (.cons ⟨3, rfl⟩ (.cons ⟨3, rfl⟩ (.cons ⟨3, rfl⟩ (.cons ⟨3, rfl⟩
      (.cons (hm_ctl 0 (by decide)) (.cons (hm_ctl 1 (by decide))
      (.cons (hm_ctl 2 (by decide)) (.cons (hm_ctl 3 (by decide)) .nil)))))))))))))))
  refine bindVal hs0 ?_
  have hm0 : Value ds (("s0", blockVal (start (hs i) (ts i) n fl)) ::
      d_m3__lane.params.zip [cvsW 16 hs, blocksW 16 ms, controlsW 16 ts n fl, .int i])
      (.each (.index (.name "msg") (.bin "+" (.bin "*" (.num 16) (.name "j")) (.name "i"))) "j" (.num 0) (.num 16))
      (blockVal (ms i)) := by
    have htab : blockVal (ms i) = tab 16 (fun j => .word ((ms i).words.getD j 0)) :=
      wordsTab (n := 16) (by rfl)
    rw [htab]
    apply buildTable; intro j hj
    exact gridAt (W := 16) (count := 16) (ws := fun k => (ms k).words) (i := i) (j := j)
      (Value.name (x := "msg") rfl) (addN (mulN (lit _ _ 16) (Value.name (x := "j") rfl)) (Value.name (x := "i") rfl)) hi hj rfl
  refine bindVal hm0 ?_
  let s0 := start (hs i) (ts i) n fl
  let m0 := ms i
  let s1 := round s0 m0; let m1 := permute m0
  let s2 := round s1 m1; let m2 := permute m1
  let s3 := round s2 m2; let m3 := permute m2
  let s4 := round s3 m3; let m4 := permute m3
  let s5 := round s4 m4; let m5 := permute m4
  let s6 := round s5 m5; let m6 := permute m5
  let s7 := round s6 m6
  refine bindVal (m2__round_gives sh s0 m0 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m0 (.cons (Value.name rfl) .nil)) ?_
  refine bindVal (m2__round_gives sh s1 m1 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m1 (.cons (Value.name rfl) .nil)) ?_
  refine bindVal (m2__round_gives sh s2 m2 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m2 (.cons (Value.name rfl) .nil)) ?_
  refine bindVal (m2__round_gives sh s3 m3 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m3 (.cons (Value.name rfl) .nil)) ?_
  refine bindVal (m2__round_gives sh s4 m4 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m4 (.cons (Value.name rfl) .nil)) ?_
  refine bindVal (m2__round_gives sh s5 m5 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m5 (.cons (Value.name rfl) .nil)) ?_
  refine bindVal (m2__round_gives sh s6 m6 (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  exact ⟨5, rfl⟩

theorem m3__group_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl : Nat) :
    Gives ds "m3__group" [cvsW 16 hs, blocksW 16 ms, controlsW 16 ts n fl]
      (blocksW 16 (fun i => compress (hs i) (ms i) (ts i) n fl)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m3__group (by rfl) actual _).mpr
  refine bindVal (v := tab 16 (fun i => blockVal (compress (hs i) (ms i) (ts i) n fl))) ?_ ?_
  · apply buildTable; intro i hi
    exact m3__lane_gives sh sx hs ms ts n fl i hi
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
  · unfold blocksW grid
    apply buildTable; intro k hk
    have hk256 : k < 256 := hk
    have hk16 : k % 16 < 16 := Nat.mod_lt k (by decide)
    exact selectWord (useTable (n := 16) (f := fun i => blockVal (compress (hs i) (ms i) (ts i) n fl))
        (i := k % 16) (Value.name (x := "hashes") rfl) (remN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) hk16)
      (divN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) (by
        rcases compress (hs (k % 16)) (ms (k % 16)) (ts (k % 16)) n fl with
          ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
        simp [Block.words, Quad.words]; omega)

private theorem first128_eq (ms : Nat → Block) (k : Nat) (hk : k < 128) :
    ((ms (k % 16)).words).getD (k / 16) 0 = ((ms (k % 16)).first.words).getD (k / 16) 0 := by
  rcases ms (k % 16) with ⟨a, b, c, d⟩
  have hj : k / 16 < 8 := by omega
  match hk16 : k / 16 with
  | 0|1|2|3|4|5|6|7 => rfl
  | _ + 8 => omega

/-! ### `parent_lane`, `parent_row`, `end_pair` -/

def pairL (width i : Nat) : Nat :=
  if width ≥ 8 then i % 8 else if width ≥ 4 then i % 4 else i / 4 * 4 + i % 2

def pairR (width i : Nat) : Nat :=
  pairL width i + if width ≥ 8 then 8 else if width ≥ 4 then 4 else 2

theorem pairL_lt (width i : Nat) (hi : i < 16) : pairL width i < 16 := by
  unfold pairL
  split
  · omega
  · split <;> omega

theorem pairR_lt (width i : Nat) (hi : i < 16) : pairR width i < 16 := by
  unfold pairR pairL
  split
  · omega
  · split <;> omega

theorem parent_lane_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (hs : Nat → CV) (width i : Nat) (hi : i < 16) :
    Gives ds "parent_lane" [cvsW 16 hs, .int width, .int i]
      (cvVal (compress iv (parentBlock (hs (pairL width i)) (hs (pairR width i))) 0 64 4).first) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_parent_lane (by rfl) actual _).mpr
  refine bindVal (v := .int (pairL width i)) ?_ ?_
  · unfold pairL
    by_cases h8 : width ≥ 8
    · refine ifGeTrue (Value.name rfl) (lit _ _ 8) h8 ?_
      simp only [h8, ↓reduceIte]
      exact remN (Value.name rfl) (lit _ _ 8) (by decide)
    · refine ifGeFalse (Value.name rfl) (lit _ _ 8) h8 ?_
      simp only [h8, ↓reduceIte]
      by_cases h4 : width ≥ 4
      · refine ifGeTrue (Value.name rfl) (lit _ _ 4) h4 ?_
        simp only [h4, ↓reduceIte]
        exact remN (Value.name rfl) (lit _ _ 4) (by decide)
      · refine ifGeFalse (Value.name rfl) (lit _ _ 4) h4 ?_
        simp only [h4, ↓reduceIte]
        exact addN (mulN (divN (Value.name rfl) (lit _ _ 4) (by decide)) (lit _ _ 4))
          (remN (Value.name rfl) (lit _ _ 2) (by decide))
  refine bindVal (v := .int (pairR width i)) ?_ ?_
  · unfold pairR
    by_cases h8 : width ≥ 8
    · refine ifGeTrue (Value.name rfl) (lit _ _ 8) h8 ?_
      simp only [h8, ↓reduceIte]
      exact addN (Value.name rfl) (lit _ _ 8)
    · refine ifGeFalse (Value.name rfl) (lit _ _ 8) h8 ?_
      simp only [h8, ↓reduceIte]
      by_cases h4 : width ≥ 4
      · refine ifGeTrue (Value.name rfl) (lit _ _ 4) h4 ?_
        simp only [h4, ↓reduceIte]
        exact addN (Value.name rfl) (lit _ _ 4)
      · refine ifGeFalse (Value.name rfl) (lit _ _ 4) h4 ?_
        simp only [h4, ↓reduceIte]
        exact addN (Value.name rfl) (lit _ _ 2)
  refine parent_value_gives sh (hs (pairL width i)) (hs (pairR width i)) 4 (by decide)
    (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
  · rw [cvVal, wordsTab (n := 8) (by rfl)]
    apply buildTable; intro j hj
    exact gridAt (W := 16) (count := 8) (ws := fun k => (hs k).words) (i := pairL width i) (j := j)
      (Value.name (x := "h") rfl)
      (addN (mulN (lit _ _ 16) (Value.name (x := "j") rfl)) (Value.name (x := "l") rfl))
      (pairL_lt width i hi) hj rfl
  · rw [cvVal, wordsTab (n := 8) (by rfl)]
    apply buildTable; intro j hj
    exact gridAt (W := 16) (count := 8) (ws := fun k => (hs k).words) (i := pairR width i) (j := j)
      (Value.name (x := "h") rfl)
      (addN (mulN (lit _ _ 16) (Value.name (x := "j") rfl)) (Value.name (x := "r") rfl))
      (pairR_lt width i hi) hj rfl

theorem parent_row_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (hs : Nat → CV) (width : Nat) :
    Gives ds "parent_row" [cvsW 16 hs, .int width]
      (cvsW 16 (fun i => (compress iv (parentBlock (hs (pairL width i)) (hs (pairR width i))) 0 64 4).first)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_parent_row (by rfl) actual _).mpr
  refine bindVal (v := tab 16 (fun i => cvVal (compress iv (parentBlock (hs (pairL width i)) (hs (pairR width i))) 0 64 4).first)) ?_ ?_
  · apply buildTable; intro i hi
    exact parent_lane_gives sh sx hs width i hi
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))
  · unfold cvsW grid
    apply buildTable; intro k hk
    have hk128 : k < 128 := hk
    have hk16 : k % 16 < 16 := Nat.mod_lt k (by decide)
    exact selectWord (useTable (n := 16)
        (f := fun i => cvVal (compress iv (parentBlock (hs (pairL width i)) (hs (pairR width i))) 0 64 4).first)
        (i := k % 16) (Value.name (x := "hs") rfl) (remN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) hk16)
      (divN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) (by
        rcases (compress iv (parentBlock (hs (pairL width (k % 16))) (hs (pairR width (k % 16)))) 0 64 4).first
          with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
        simp [CV.words, Quad.words]; omega)

theorem end_pair_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (hs : Nat → CV) (root : Bool) (gap : Nat) (hgap : gap = 4 ∨ gap = 2 ∨ gap = 1) :
    Gives ds "end_pair" [cvsW 16 hs, .int (rootFlag root), .int gap]
      (cvVal (compress iv (parentBlock (hs 0) (hs gap)) 0 64 (rootFlag root + 4)).first) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_end_pair (by rfl) actual _).mpr
  refine bindVal (v := cvVal (hs 0)) ?_ ?_
  · rw [cvVal, wordsTab (n := 8) (by rfl)]
    apply buildTable; intro i hi
    exact gridAt (W := 16) (count := 8) (ws := fun k => (hs k).words) (i := 0) (j := i)
      (Value.name (x := "h") rfl) (mulN (Value.name (x := "i") rfl) (lit _ _ 16))
      (by decide) hi (by omega)
  refine bindVal (v := cvVal (hs gap)) ?_ ?_
  · rcases hgap with rfl | rfl | rfl
    · refine ifGeTrue (Value.name rfl) (lit _ _ 4) (by decide) ?_
      have htab : cvVal (hs 4) = tab 8 (fun j => .word ((hs 4).words.getD j 0)) := wordsTab (n := 8) (by rfl)
      rw [htab]
      apply buildTable; intro i hi
      exact gridAt (W := 16) (count := 8) (ws := fun k => (hs k).words) (i := 4) (j := i)
        (Value.name (x := "h") rfl) (addN (mulN (Value.name (x := "i") rfl) (lit _ _ 16)) (lit _ _ 4))
        (by decide) hi (by omega)
    · refine ifGeFalse (Value.name rfl) (lit _ _ 4) (by decide) ?_
      refine ifGeTrue (Value.name rfl) (lit _ _ 2) (by decide) ?_
      have htab : cvVal (hs 2) = tab 8 (fun j => .word ((hs 2).words.getD j 0)) := wordsTab (n := 8) (by rfl)
      rw [htab]
      apply buildTable; intro i hi
      exact gridAt (W := 16) (count := 8) (ws := fun k => (hs k).words) (i := 2) (j := i)
        (Value.name (x := "h") rfl) (addN (mulN (Value.name (x := "i") rfl) (lit _ _ 16)) (lit _ _ 2))
        (by decide) hi (by omega)
    · refine ifGeFalse (Value.name rfl) (lit _ _ 4) (by decide) ?_
      refine ifGeFalse (Value.name rfl) (lit _ _ 2) (by decide) ?_
      have htab : cvVal (hs 1) = tab 8 (fun j => .word ((hs 1).words.getD j 0)) := wordsTab (n := 8) (by rfl)
      rw [htab]
      apply buildTable; intro i hi
      exact gridAt (W := 16) (count := 8) (ws := fun k => (hs k).words) (i := 1) (j := i)
        (Value.name (x := "h") rfl) (addN (mulN (Value.name (x := "i") rfl) (lit _ _ 16)) (lit _ _ 1))
        (by decide) hi (by omega)
  exact parent_value_gives sh (hs 0) (hs gap) (rootFlag root + 4) (by cases root <;> decide)
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 4)) .nil)))

/-! ### Universal 4 / 8 / 16 Subtree Reduction Lemmas -/

private theorem ops_merge (msg : List Nat) (l r : CV) (fl : Nat) :
    (operations msg).merge l r fl = (compress iv (parentBlock l r) 0 64 fl).first := rfl

private theorem serial_split_gen (msg : List Nat) (pos p : Nat) (root : Bool) :
    serial (operations msg) pos (1024 * 2 ^ (p + 1)) root =
      (compress iv (parentBlock
        (serial (operations msg) pos (1024 * 2 ^ p) false)
        (serial (operations msg) (pos + 1024 * 2 ^ p) (1024 * 2 ^ p) false))
        0 64 (rootFlag root + 4)).first := by
  rw [serial_pow2]; rfl

private theorem reduce4_eq (msg : List Nat) (pos p : Nat) (root : Bool)
    (hs : Nat → CV)
    (h0 : hs 0 = serial (operations msg) pos (1024 * 2 ^ p) false)
    (h8 : hs 8 = serial (operations msg) (pos + 1024 * 2 ^ p) (1024 * 2 ^ p) false)
    (h4 : hs 4 = serial (operations msg) (pos + 2 * (1024 * 2 ^ p)) (1024 * 2 ^ p) false)
    (h12 : hs 12 = serial (operations msg) (pos + 3 * (1024 * 2 ^ p)) (1024 * 2 ^ p) false) :
    let r1 := fun i => (compress iv (parentBlock (hs (pairL 8 i)) (hs (pairR 8 i))) 0 64 4).first
    (compress iv (parentBlock (r1 0) (r1 4)) 0 64 (rootFlag root + 4)).first =
      serial (operations msg) pos (1024 * 2 ^ (p + 2)) root := by
  dsimp only
  have hl : (compress iv (parentBlock (hs (pairL 8 0)) (hs (pairR 8 0))) 0 64 4).first =
      serial (operations msg) pos (1024 * 2 ^ (p + 1)) false := by
    rw [serial_split_gen msg pos p false]
    have hp1 : pairL 8 0 = 0 := rfl; have hp2 : pairR 8 0 = 8 := rfl
    rw [hp1, hp2, h0, h8]; rfl
  have hr : (compress iv (parentBlock (hs (pairL 8 4)) (hs (pairR 8 4))) 0 64 4).first =
      serial (operations msg) (pos + 1024 * 2 ^ (p + 1)) (1024 * 2 ^ (p + 1)) false := by
    rw [serial_split_gen msg _ p false]
    have hp1 : pairL 8 4 = 4 := rfl; have hp2 : pairR 8 4 = 12 := rfl
    have e1 : pos + 1024 * 2 ^ (p + 1) = pos + 2 * (1024 * 2 ^ p) := by rw [Nat.pow_succ]; omega
    have e2 : pos + 2 * (1024 * 2 ^ p) + 1024 * 2 ^ p = pos + 3 * (1024 * 2 ^ p) := by omega
    rw [hp1, hp2, e1, e2, h4, h12]; rfl
  rw [serial_split_gen msg pos (p + 1) root, hl, hr]

private theorem reduce8_eq (msg : List Nat) (pos p : Nat) (root : Bool)
    (hs : Nat → CV)
    (hall : ∀ j < 8, ∀ i < 16, rev4 i = j →
      hs i = serial (operations msg) (pos + j * (1024 * 2 ^ p)) (1024 * 2 ^ p) false) :
    let r1 := fun i => (compress iv (parentBlock (hs (pairL 8 i)) (hs (pairR 8 i))) 0 64 4).first
    let r2 := fun i => (compress iv (parentBlock (r1 (pairL 4 i)) (r1 (pairR 4 i))) 0 64 4).first
    (compress iv (parentBlock (r2 0) (r2 2)) 0 64 (rootFlag root + 4)).first =
      serial (operations msg) pos (1024 * 2 ^ (p + 3)) root := by
  dsimp only
  have hl : (compress iv (parentBlock
      (compress iv (parentBlock (hs (pairL 8 (pairL 4 0))) (hs (pairR 8 (pairL 4 0)))) 0 64 4).first
      (compress iv (parentBlock (hs (pairL 8 (pairR 4 0))) (hs (pairR 8 (pairR 4 0)))) 0 64 4).first) 0 64 4).first =
      serial (operations msg) pos (1024 * 2 ^ (p + 2)) false := by
    have := reduce4_eq msg pos p false hs
      (by simpa using hall 0 (by decide) 0 (by decide) rfl)
      (by simpa using hall 1 (by decide) 8 (by decide) rfl)
      (by simpa using hall 2 (by decide) 4 (by decide) rfl)
      (by simpa using hall 3 (by decide) 12 (by decide) rfl)
    simpa [pairL, pairR, rootFlag] using this
  have hr : (compress iv (parentBlock
      (compress iv (parentBlock (hs (pairL 8 (pairL 4 2))) (hs (pairR 8 (pairL 4 2)))) 0 64 4).first
      (compress iv (parentBlock (hs (pairL 8 (pairR 4 2))) (hs (pairR 8 (pairR 4 2)))) 0 64 4).first) 0 64 4).first =
      serial (operations msg) (pos + 1024 * 2 ^ (p + 2)) (1024 * 2 ^ (p + 2)) false := by
    have h4p : 1024 * 2 ^ (p + 2) = 4 * (1024 * 2 ^ p) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have := reduce4_eq msg (pos + 1024 * 2 ^ (p + 2)) p false (fun i => hs (i + 2))
      (by rw [h4p]; simpa using hall 4 (by decide) 2 (by decide) rfl)
      (by rw [h4p, show pos + 4 * (1024 * 2 ^ p) + 1024 * 2 ^ p = pos + 5 * (1024 * 2 ^ p) by omega]; exact hall 5 (by decide) 10 (by decide) rfl)
      (by rw [h4p, show pos + 4 * (1024 * 2 ^ p) + 2 * (1024 * 2 ^ p) = pos + 6 * (1024 * 2 ^ p) by omega]; exact hall 6 (by decide) 6 (by decide) rfl)
      (by rw [h4p, show pos + 4 * (1024 * 2 ^ p) + 3 * (1024 * 2 ^ p) = pos + 7 * (1024 * 2 ^ p) by omega]; exact hall 7 (by decide) 14 (by decide) rfl)
    simpa [pairL, pairR, rootFlag] using this
  rw [serial_split_gen msg pos (p + 2) root, hl, hr]

private theorem reduce16_eq (msg : List Nat) (pos p : Nat) (root : Bool)
    (hs : Nat → CV)
    (hall : ∀ i < 16, hs i = serial (operations msg) (pos + rev4 i * (1024 * 2 ^ p)) (1024 * 2 ^ p) false) :
    let r1 := fun i => (compress iv (parentBlock (hs (pairL 8 i)) (hs (pairR 8 i))) 0 64 4).first
    let r2 := fun i => (compress iv (parentBlock (r1 (pairL 4 i)) (r1 (pairR 4 i))) 0 64 4).first
    let r3 := fun i => (compress iv (parentBlock (r2 (pairL 2 i)) (r2 (pairR 2 i))) 0 64 4).first
    (compress iv (parentBlock (r3 0) (r3 1)) 0 64 (rootFlag root + 4)).first =
      serial (operations msg) pos (1024 * 2 ^ (p + 4)) root := by
  dsimp only
  have hl := reduce8_eq msg pos p false hs (fun j _ i hi hrev => by rw [← hrev]; exact hall i hi)
  have h8p : 1024 * 2 ^ (p + 3) = 8 * (1024 * 2 ^ p) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  have hr := reduce8_eq msg (pos + 1024 * 2 ^ (p + 3)) p false (fun i => hs (i + 1)) (fun j hj i hi hrev => by
    have hpar : i % 2 = 0 := by unfold rev4 at hrev; omega
    have hi1 : i + 1 < 16 := by omega
    have hrev1 : rev4 (i + 1) = j + 8 := by
      have : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10 ∨ i = 12 ∨ i = 14 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [rev4] at hrev ⊢; omega)
    have hpos : pos + 1024 * 2 ^ (p + 3) + j * (1024 * 2 ^ p) = pos + rev4 (i + 1) * (1024 * 2 ^ p) := by
      rw [h8p, hrev1, Nat.add_mul]; omega
    rw [hpos]; exact hall (i + 1) hi1)
  have hL : (pairL 2 0) = 0 ∧ (pairR 2 0) = 2 := by decide
  have hR : (pairL 2 1) = 1 ∧ (pairR 2 1) = 3 := by decide
  rw [serial_split_gen msg pos (p + 3) root]
  rw [hL.1, hL.2, hR.1, hR.2]
  have hl' : (compress iv (parentBlock
      (compress iv (parentBlock (compress iv (parentBlock (hs (pairL 8 (pairL 4 0))) (hs (pairR 8 (pairL 4 0)))) 0 64 4).first
        (compress iv (parentBlock (hs (pairL 8 (pairR 4 0))) (hs (pairR 8 (pairR 4 0)))) 0 64 4).first) 0 64 4).first
      (compress iv (parentBlock (compress iv (parentBlock (hs (pairL 8 (pairL 4 2))) (hs (pairR 8 (pairL 4 2)))) 0 64 4).first
        (compress iv (parentBlock (hs (pairL 8 (pairR 4 2))) (hs (pairR 8 (pairR 4 2)))) 0 64 4).first) 0 64 4).first) 0 64 4).first =
      serial (operations msg) pos (1024 * 2 ^ (p + 3)) false := by simpa [rootFlag] using hl
  have hr' : (compress iv (parentBlock
      (compress iv (parentBlock (compress iv (parentBlock (hs (pairL 8 (pairL 4 1))) (hs (pairR 8 (pairL 4 1)))) 0 64 4).first
        (compress iv (parentBlock (hs (pairL 8 (pairR 4 1))) (hs (pairR 8 (pairR 4 1)))) 0 64 4).first) 0 64 4).first
      (compress iv (parentBlock (compress iv (parentBlock (hs (pairL 8 (pairL 4 3))) (hs (pairR 8 (pairL 4 3)))) 0 64 4).first
        (compress iv (parentBlock (hs (pairL 8 (pairR 4 3))) (hs (pairR 8 (pairR 4 3)))) 0 64 4).first) 0 64 4).first) 0 64 4).first =
      serial (operations msg) (pos + 1024 * 2 ^ (p + 3)) (1024 * 2 ^ (p + 3)) false := by
    simpa [pairL, pairR, rootFlag] using hr
  rw [hl', hr']

/-! ## 2. 32-Chunk Paired AVX-512 Engine (`m4__side` .. `m4__pairs`, `group32`) -/

private def dualCVs (ev od : Nat → CV) : Val :=
  tab 256 (fun k =>
    if k < 128 then .word ((ev (k % 16)).words.getD (k / 16) 0)
    else .word ((od (k % 16)).words.getD ((k - 128) / 16) 0))

private theorem dualCVs_eq_parentBlocks (ev od : Nat → CV) :
    dualCVs ev od = blocksW 16 (fun i => parentBlock (ev i) (od i)) := by
  unfold dualCVs blocksW grid
  apply tabEq; intro k hk
  by_cases h128 : k < 128
  · simp only [h128, ↓reduceIte]
    have hj : k / 16 < 8 := by omega
    rcases ev (k % 16) with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rcases od (k % 16) with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    match hk16 : k / 16 with
    | 0|1|2|3|4|5|6|7 => rfl
    | _ + 8 => omega
  · simp only [h128, ↓reduceIte]
    have hj : k / 16 ≥ 8 ∧ k / 16 < 16 := by omega
    have hsub : (k - 128) / 16 = k / 16 - 8 := by omega
    rw [hsub]
    rcases ev (k % 16) with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rcases od (k % 16) with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    match hk16 : k / 16 with
    | 8|9|10|11|12|13|14|15 => rfl
    | 0|1|2|3|4|5|6|7 | _ + 16 => omega

private def ctDual (first : Nat) : Val :=
  tab 64 (fun k =>
    let idx := k / 32 * 16 + k % 16
    let ctr := first + 2 * rev4 (idx % 16) + idx / 16
    .word (if k / 16 % 2 = 0 then (word ctr).val else (word (ctr / 2 ^ 32)).val))

theorem m4__side_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (ev od : Nat → CV)
    (off first flags parity : Nat) (hpar : parity ≤ 1) (hoff : off + 31808 ≤ msg.length) :
    Gives ds "m4__side" [dualCVs ev od, bytesVal ((msg.drop off).take 31808), ctDual first, .int flags, .int parity]
      (blocksW 16 (fun i =>
        compress (if parity = 0 then ev i else od i)
          (block msg (off + (2 * rev4 i + parity) * 1024) 64)
          (first + 2 * rev4 i + parity) 64 flags)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__side (by rfl) actual _).mpr
  have hlen : ((msg.drop off).take 31808).length = 31808 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  refine bindVal (wordsCall (Value.name rfl) (by rw [hlen]) (slice_lt256 hb off 31808)) ?_
  refine bindVal (v := cvsW 16 (fun i => if parity = 0 then ev i else od i)) ?_ ?_
  · unfold cvsW grid
    apply buildTable; intro i hi
    have hi128 : i < 128 := hi
    have hidx_lt : 128 * parity + i < 256 := by omega
    have heq : Val.word ((if parity = 0 then ev (i % 16) else od (i % 16)).words.getD (i / 16) 0) =
        (if 128 * parity + i < 128 then .word ((ev ((128 * parity + i) % 16)).words.getD ((128 * parity + i) / 16) 0)
         else .word ((od ((128 * parity + i) % 16)).words.getD (((128 * parity + i) - 128) / 16) 0)) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpar with rfl | rfl
      · simp [hi128]
      · have h1 : ¬ 128 * 1 + i < 128 := by omega
        have h2 : (128 * 1 + i) % 16 = i % 16 := by omega
        simp [h1, h2]
    rw [heq]
    exact useTable (n := 256)
      (f := fun k => if k < 128 then .word ((ev (k % 16)).words.getD (k / 16) 0)
        else .word ((od (k % 16)).words.getD ((k - 128) / 16) 0))
      (i := 128 * parity + i)
      (Value.name (x := "cv") rfl) (addN (mulN (lit _ _ 128) (Value.name (x := "parity") rfl)) (Value.name (x := "i") rfl)) hidx_lt
  refine bindVal (v := blocksW 16 (fun i => block msg (off + (2 * rev4 i + parity) * 1024) 64)) ?_ ?_
  · unfold blocksW grid
    apply buildTable; intro k hk
    have hk256 : k < 256 := hk
    have hrlt : rev4 (k % 16) < 16 := rev4_lt (k % 16) (Nat.mod_lt k (by decide))
    have hidx : (2 * rev4 (k % 16) + parity) * 256 + k / 16 < 7952 := by omega
    have hword_eq : (block msg (off + (2 * rev4 (k % 16) + parity) * 1024) 64).words.getD (k / 16) 0 =
        (wordsOfList ((msg.drop off).take 31808)).getD ((2 * rev4 (k % 16) + parity) * 256 + k / 16) 0 := by
      have hw : (block msg (off + (2 * rev4 (k % 16) + parity) * 1024) 64).words.getD (k / 16) 0 =
          (little (byteAt msg (off + (2 * rev4 (k % 16) + parity) * 1024) 64) (k / 16)).val := by
        have hj : k / 16 < 16 := by omega
        match hk16 : k / 16 with
        | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => rfl
        | _ + 16 => omega
      rw [hw]
      simp only [wordsOfList, hlen, show 31808 / 4 = 7952 from rfl, List.getD,
        List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
      congr 1; unfold little; dsimp only
      have hbyte : ∀ r, r < 4 →
          byteAt msg (off + (2 * rev4 (k % 16) + parity) * 1024) 64 (4 * (k / 16) + r) =
            ((msg.drop off).take 31808)[4 * ((2 * rev4 (k % 16) + parity) * 256 + k / 16) + r]?.getD 0 := by
        intro r hr
        have h1 : 4 * ((2 * rev4 (k % 16) + parity) * 256 + k / 16) + r < 31808 := by omega
        have h2 : 4 * (k / 16) + r < 64 := by omega
        have h3 : off + (4 * ((2 * rev4 (k % 16) + parity) * 256 + k / 16) + r) =
            off + (2 * rev4 (k % 16) + parity) * 1024 + (4 * (k / 16) + r) := by omega
        simp [byteAt, h1, h2, List.getElem?_drop, h3]
      have h0 : byteAt msg (off + (2 * rev4 (k % 16) + parity) * 1024) 64 (4 * (k / 16)) =
          ((msg.drop off).take 31808)[4 * ((2 * rev4 (k % 16) + parity) * 256 + k / 16)]?.getD 0 := by
        simpa using hbyte 0 (by decide)
      rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
    rw [hword_eq]
    exact selectWord (Value.name (x := "w") rfl)
      (addN (mulN (addN (mulN (lit _ _ 2) (m4__reverse_gives sx (k % 16)
          (.cons (remN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) .nil)))
        (Value.name (x := "parity") rfl)) (lit _ _ 256))
        (divN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)))
      (by simp [wordsOfList, hlen]; exact hidx)
  refine bindVal (v := controlsW 16 (fun i => first + 2 * rev4 i + parity) 64 flags) ?_ ?_
  · unfold controlsW grid
    apply buildTable; intro i hi
    have hi64 : i < 64 := hi
    by_cases h32 : i < 32
    · refine ifLtTrue (Value.name rfl) (lit _ _ 32) h32 ?_
      have hidx_lt : 32 * parity + i < 64 := by omega
      have hval : ([(word (first + 2 * rev4 (i % 16) + parity)).val,
          (word ((first + 2 * rev4 (i % 16) + parity) / 2 ^ 32)).val,
          (word 64).val, (word flags).val]).getD (i / 16) 0 =
          (let idx := (32 * parity + i) / 32 * 16 + (32 * parity + i) % 16
           let ctr := first + 2 * rev4 (idx % 16) + idx / 16
           if (32 * parity + i) / 16 % 2 = 0 then (word ctr).val else (word (ctr / 2 ^ 32)).val) := by
        dsimp only
        have hd1 : (32 * parity + i) / 32 = parity := by omega
        have hm1 : (32 * parity + i) % 16 = i % 16 := by omega
        have hidx_m : (parity * 16 + i % 16) % 16 = i % 16 := by omega
        have hidx_d : (parity * 16 + i % 16) / 16 = parity := by omega
        rw [hd1, hm1, hidx_m, hidx_d]
        by_cases h16 : i < 16
        · have hd : i / 16 = 0 := by omega
          have hp : (32 * parity + i) / 16 % 2 = 0 := by omega
          simp [hd, hp]
        · have hd : i / 16 = 1 := by omega
          have hp : (32 * parity + i) / 16 % 2 = 1 := by omega
          simp [hd, hp]
      rw [hval]
      exact useTable (n := 64)
        (f := fun k =>
          let idx := k / 32 * 16 + k % 16
          let ctr := first + 2 * rev4 (idx % 16) + idx / 16
          .word (if k / 16 % 2 = 0 then (word ctr).val else (word (ctr / 2 ^ 32)).val))
        (i := 32 * parity + i)
        (Value.name (x := "ct") rfl)
        (addN (mulN (lit _ _ 32) (Value.name (x := "parity") rfl)) (Value.name (x := "i") rfl)) hidx_lt
    · refine ifLtFalse (Value.name rfl) (lit _ _ 32) h32 ?_
      by_cases h48 : i < 48
      · refine ifLtTrue (Value.name rfl) (lit _ _ 48) h48 ?_
        have hd : i / 16 = 2 := by omega
        have hval : ([(word (first + 2 * rev4 (i % 16) + parity)).val,
            (word ((first + 2 * rev4 (i % 16) + parity) / 2 ^ 32)).val,
            (word 64).val, (word flags).val]).getD (i / 16) 0 = 64 % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]; exact wordCall (lit _ _ 64)
      · refine ifLtFalse (Value.name rfl) (lit _ _ 48) h48 ?_
        have hd : i / 16 = 3 := by omega
        have hval : ([(word (first + 2 * rev4 (i % 16) + parity)).val,
            (word ((first + 2 * rev4 (i % 16) + parity) / 2 ^ 32)).val,
            (word 64).val, (word flags).val]).getD (i / 16) 0 = flags % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]; exact wordCall (Value.name rfl)
  · exact m3__group_gives sh sx (fun i => if parity = 0 then ev i else od i)
      (fun i => block msg (off + (2 * rev4 i + parity) * 1024) 64)
      (fun i => first + 2 * rev4 i + parity) 64 flags
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))

theorem m4__dual_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (ev od : Nat → CV)
    (off first flags : Nat) (hoff : off + 31808 ≤ msg.length) :
    let ev' := fun i => (compress (ev i) (block msg (off + 2 * rev4 i * 1024) 64) (first + 2 * rev4 i) 64 flags).first
    let od' := fun i => (compress (od i) (block msg (off + (2 * rev4 i + 1) * 1024) 64) (first + 2 * rev4 i + 1) 64 flags).first
    Gives ds "m4__dual" [dualCVs ev od, bytesVal ((msg.drop off).take 31808), ctDual first, .int flags]
      (dualCVs ev' od') := by
  intro ev' od' _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__dual (by rfl) actual _).mpr
  let blEv := fun i => compress (ev i) (block msg (off + (2 * rev4 i + 0) * 1024) 64) (first + 2 * rev4 i + 0) 64 flags
  let blOd := fun i => compress (od i) (block msg (off + (2 * rev4 i + 1) * 1024) 64) (first + 2 * rev4 i + 1) 64 flags
  refine bindVal (v := blocksW 16 blEv) ?_ ?_
  · exact m4__side_gives sh sx msg hb ev od off first flags 0 (by decide) hoff
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil)))))
  refine bindVal (v := blocksW 16 blOd) ?_ ?_
  · exact m4__side_gives sh sx msg hb ev od off first flags 1 (by decide) hoff
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 1) .nil)))))
  unfold dualCVs
  apply buildTable; intro i hi
  have hi256 : i < 256 := hi
  by_cases h128 : i < 128
  · refine ifLtTrue (Value.name rfl) (lit _ _ 128) h128 ?_
    simp only [h128, ↓reduceIte]
    have hf := first128_eq blEv i h128
    have hev_eq : (ev' (i % 16)).words.getD (i / 16) 0 = (blEv (i % 16)).words.getD (i / 16) 0 := by
      rw [hf]; rfl
    rw [hev_eq]
    exact gridAt (W := 16) (count := 16) (ws := fun k => (blEv k).words) (i := i % 16) (j := i / 16)
      (Value.name (x := "even") rfl) (Value.name (x := "i") rfl) (Nat.mod_lt i (by decide)) (by omega) (by omega)
  · refine ifLtFalse (Value.name rfl) (lit _ _ 128) h128 ?_
    simp only [h128, ↓reduceIte]
    have hlt128 : i - 128 < 128 := by omega
    have hf := first128_eq blOd (i - 128) hlt128
    have hmod : (i - 128) % 16 = i % 16 := by omega
    have hod_eq : (od' (i % 16)).words.getD ((i - 128) / 16) 0 = (blOd ((i - 128) % 16)).words.getD ((i - 128) / 16) 0 := by
      rw [hf, hmod]
    rw [hod_eq]
    exact gridAt (W := 16) (count := 16) (ws := fun k => (blOd k).words) (i := (i - 128) % 16) (j := (i - 128) / 16)
      (Value.name (x := "odd") rfl) (subN (Value.name (x := "i") rfl) (lit _ _ 128) (by omega))
      (Nat.mod_lt _ (by decide)) (by omega) (by omega)

private def dualStep (msg : List Nat) (off first : Nat) (ev od : Nat → CV) (j : Nat) (fl : Nat) : (Nat → CV) × (Nat → CV) :=
  (fun i => (compress (ev i) (block msg (off + 64 * j + 2 * rev4 i * 1024) 64) (first + 2 * rev4 i) 64 fl).first,
   fun i => (compress (od i) (block msg (off + 64 * j + (2 * rev4 i + 1) * 1024) 64) (first + 2 * rev4 i + 1) 64 fl).first)

private theorem dualStep_add (msg : List Nat) (off d first : Nat) (ev od : Nat → CV) (j j' fl : Nat)
    (h : d + 64 * j = 64 * j') :
    dualStep msg (off + d) first ev od j fl = dualStep msg off first ev od j' fl := by
  unfold dualStep
  have e : off + d + 64 * j = off + 64 * j' := by omega
  rw [e]

theorem m4__chain2_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (ev od : Nat → CV)
    (off first fl0 fl1 : Nat) (hoff : off + 31872 ≤ msg.length) :
    let p1 := dualStep msg off first ev od 0 fl0
    let p2 := dualStep msg off first p1.1 p1.2 1 fl1
    Gives ds "m4__chain2" [dualCVs ev od, bytesVal ((msg.drop off).take 31872), ctDual first, .int fl0, .int fl1]
      (dualCVs p2.1 p2.2) := by
  intro p1 p2 _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__chain2 (by rfl) actual _).mpr
  have hlen : ((msg.drop off).take 31872).length = 31872 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hp1_eq : (fun i => (compress (ev i) (block msg (off + 2 * rev4 i * 1024) 64) (first + 2 * rev4 i) 64 fl0).first,
      fun i => (compress (od i) (block msg (off + (2 * rev4 i + 1) * 1024) 64) (first + 2 * rev4 i + 1) 64 fl0).first) = p1 := by
    simp only [p1, dualStep, Nat.mul_zero, Nat.add_zero]
  have hp2_eq : (fun i => (compress (p1.1 i) (block msg (off + 64 + 2 * rev4 i * 1024) 64) (first + 2 * rev4 i) 64 fl1).first,
      fun i => (compress (p1.2 i) (block msg (off + 64 + (2 * rev4 i + 1) * 1024) 64) (first + 2 * rev4 i + 1) 64 fl1).first) = p2 := by
    simp only [p2, dualStep, Nat.mul_one]
  refine bindVal (v := dualCVs p1.1 p1.2) ?_ ?_
  · have h0 : (((msg.drop off).take 31872).drop 0).take 31808 = (msg.drop off).take 31808 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    rw [← congrArg (fun p => dualCVs p.1 p.2) hp1_eq]
    refine m4__dual_gives sh sx msg hb ev od off first fl0
      (Nat.le_trans (Nat.add_le_add_left (by omega) _) hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 31808) (Nat.zero_le _) (by rw [hlen]; omega) rfl
  · have h1 : (((msg.drop off).take 31872).drop 64).take 31808 = (msg.drop (off + 64)).take 31808 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [← congrArg (fun p => dualCVs p.1 p.2) hp2_eq]
    refine m4__dual_gives sh sx msg hb p1.1 p1.2 (off + 64) first fl1
      (by rw [Nat.add_assoc]; exact hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 64) (lit _ _ 31872) (by omega) (by rw [hlen]; exact Nat.le_refl _) rfl

theorem m4__chain4_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (ev od : Nat → CV)
    (off first fl0 fl3 : Nat) (hoff : off + 32000 ≤ msg.length) :
    let p1 := dualStep msg off first ev od 0 fl0
    let p2 := dualStep msg off first p1.1 p1.2 1 0
    let p3 := dualStep msg off first p2.1 p2.2 2 0
    let p4 := dualStep msg off first p3.1 p3.2 3 fl3
    Gives ds "m4__chain4" [dualCVs ev od, bytesVal ((msg.drop off).take 32000), ctDual first, .int fl0, .int fl3]
      (dualCVs p4.1 p4.2) := by
  intro p1 p2 p3 p4 _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__chain4 (by rfl) actual _).mpr
  have hlen : ((msg.drop off).take 32000).length = 32000 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  refine bindVal (v := dualCVs p2.1 p2.2) ?_ ?_
  · have h0 : (((msg.drop off).take 32000).drop 0).take 31872 = (msg.drop off).take 31872 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    refine m4__chain2_gives sh sx msg hb ev od off first fl0 0
      (Nat.le_trans (Nat.add_le_add_left (by omega) _) hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil)))))
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 31872) (Nat.zero_le _) (by rw [hlen]; omega) rfl
  · have h1 : (((msg.drop off).take 32000).drop 128).take 31872 = (msg.drop (off + 128)).take 31872 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have hp34 :
        (let q1 := dualStep msg (off + 128) first p2.1 p2.2 0 0
         dualStep msg (off + 128) first q1.1 q1.2 1 fl3) = p4 := by
      dsimp only
      rw [dualStep_add msg off 128 first p2.1 p2.2 0 2 0 rfl,
          dualStep_add msg off 128 first p3.1 p3.2 1 3 fl3 rfl]
    rw [← congrArg (fun p => dualCVs p.1 p.2) hp34]
    refine m4__chain2_gives sh sx msg hb p2.1 p2.2 (off + 128) first 0 fl3
      (by rw [Nat.add_assoc]; exact hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (Value.name rfl) .nil)))))
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 128) (lit _ _ 32000) (by omega) (by rw [hlen]; exact Nat.le_refl _) rfl

theorem m4__chain8_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (ev od : Nat → CV)
    (off first fl0 fl7 : Nat) (hoff : off + 32256 ≤ msg.length) :
    let p1 := dualStep msg off first ev od 0 fl0
    let p2 := dualStep msg off first p1.1 p1.2 1 0
    let p3 := dualStep msg off first p2.1 p2.2 2 0
    let p4 := dualStep msg off first p3.1 p3.2 3 0
    let p5 := dualStep msg off first p4.1 p4.2 4 0
    let p6 := dualStep msg off first p5.1 p5.2 5 0
    let p7 := dualStep msg off first p6.1 p6.2 6 0
    let p8 := dualStep msg off first p7.1 p7.2 7 fl7
    Gives ds "m4__chain8" [dualCVs ev od, bytesVal ((msg.drop off).take 32256), ctDual first, .int fl0, .int fl7]
      (dualCVs p8.1 p8.2) := by
  intro p1 p2 p3 p4 p5 p6 p7 p8 _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__chain8 (by rfl) actual _).mpr
  have hlen : ((msg.drop off).take 32256).length = 32256 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  refine bindVal (v := dualCVs p4.1 p4.2) ?_ ?_
  · have h0 : (((msg.drop off).take 32256).drop 0).take 32000 = (msg.drop off).take 32000 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    refine m4__chain4_gives sh sx msg hb ev od off first fl0 0
      (Nat.le_trans (Nat.add_le_add_left (by omega) _) hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil)))))
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 32000) (Nat.zero_le _) (by rw [hlen]; omega) rfl
  · have h1 : (((msg.drop off).take 32256).drop 256).take 32000 = (msg.drop (off + 256)).take 32000 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have hp58 :
        (let q1 := dualStep msg (off + 256) first p4.1 p4.2 0 0
         let q2 := dualStep msg (off + 256) first q1.1 q1.2 1 0
         let q3 := dualStep msg (off + 256) first q2.1 q2.2 2 0
         dualStep msg (off + 256) first q3.1 q3.2 3 fl7) = p8 := by
      dsimp only
      rw [dualStep_add msg off 256 first p4.1 p4.2 0 4 0 rfl,
          dualStep_add msg off 256 first p5.1 p5.2 1 5 0 rfl,
          dualStep_add msg off 256 first p6.1 p6.2 2 6 0 rfl,
          dualStep_add msg off 256 first p7.1 p7.2 3 7 fl7 rfl]
    rw [← congrArg (fun p => dualCVs p.1 p.2) hp58]
    refine m4__chain4_gives sh sx msg hb p4.1 p4.2 (off + 256) first 0 fl7
      (by rw [Nat.add_assoc]; exact hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (Value.name rfl) .nil)))))
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 256) (lit _ _ 32256) (by omega) (by rw [hlen]; exact Nat.le_refl _) rfl

theorem m4__leaves_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat)
    (hoff : 1024 * first + 32768 ≤ msg.length) (ht : first + 32 ≤ 2 ^ 64) :
    Gives ds "m4__leaves" [bytesVal ((msg.drop (1024 * first)).take 32768), .int first]
      (dualCVs
        (fun i => (operations msg).leaf (1024 * first + 2 * rev4 i * 1024) 1024 false)
        (fun i => (operations msg).leaf (1024 * first + (2 * rev4 i + 1) * 1024) 1024 false)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__leaves (by rfl) actual _).mpr
  have hlen : ((msg.drop (1024 * first)).take 32768).length = 32768 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  refine bindVal (v := dualCVs (fun _ => iv) (fun _ => iv)) ?_ ?_
  · unfold dualCVs
    apply buildTable; intro i hi
    have hi256 : i < 256 := hi
    have heq : (if i < 128 then Val.word (iv.words.getD (i / 16) 0) else Val.word (iv.words.getD ((i - 128) / 16) 0)) =
        Val.word (iv.words.getD (i / 16 % 8) 0) := by
      by_cases h128 : i < 128
      · simp [h128, show i / 16 % 8 = i / 16 by omega]
      · simp [h128, show i / 16 % 8 = (i - 128) / 16 by omega]
    rw [heq]
    exact selectWord (Value.name (x := "init") rfl)
      (remN (divN (Value.name (x := "i") rfl) (lit _ _ 16) (by decide)) (lit _ _ 8) (by decide))
      (by simp [iv, CV.words, Quad.words]; omega)
  refine bindVal (v := tab 32 (fun i => .counter (first + 2 * rev4 (i % 16) + i / 16))) ?_ ?_
  · apply buildTable; intro i hi
    have hi32 : i < 32 := hi
    have hrlt : rev4 (i % 16) < 16 := rev4_lt _ (Nat.mod_lt _ (by decide))
    exact counterNat (addN (addN (Value.name rfl)
      (mulN (lit _ _ 2) (m4__reverse_gives sx (i % 16) (.cons (remN (Value.name rfl) (lit _ _ 16) (by decide)) .nil))))
      (divN (Value.name rfl) (lit _ _ 16) (by decide))) (by omega)
  refine bindVal (v := ctDual first) ?_ ?_
  · unfold ctDual
    apply buildTable; intro k hk
    have hk64 : k < 64 := hk
    have hidx_lt : k / 32 * 16 + k % 16 < 32 := by omega
    by_cases hev : k / 16 % 2 = 0
    · refine ifEqTrue (remN (divN (Value.name rfl) (lit _ _ 16) (by decide)) (lit _ _ 2) (by decide)) (lit _ _ 0) hev ?_
      simp only [hev, ↓reduceIte, word]
      exact loCall (useTable (n := 32) (f := fun i => .counter (first + 2 * rev4 (i % 16) + i / 16))
        (i := k / 32 * 16 + k % 16) (Value.name (x := "xs") rfl)
        (addN (mulN (divN (Value.name rfl) (lit _ _ 32) (by decide)) (lit _ _ 16))
              (remN (Value.name rfl) (lit _ _ 16) (by decide))) hidx_lt)
    · refine ifEqFalse (remN (divN (Value.name rfl) (lit _ _ 16) (by decide)) (lit _ _ 2) (by decide)) (lit _ _ 0) hev ?_
      simp only [hev, ↓reduceIte, word]
      have hrlt : rev4 ((k / 32 * 16 + k % 16) % 16) < 16 := rev4_lt _ (Nat.mod_lt _ (by decide))
      have hlt : (first + 2 * rev4 ((k / 32 * 16 + k % 16) % 16) + (k / 32 * 16 + k % 16) / 16) / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      exact hiCall (useTable (n := 32) (f := fun i => .counter (first + 2 * rev4 (i % 16) + i / 16))
        (i := k / 32 * 16 + k % 16) (Value.name (x := "xs") rfl)
        (addN (mulN (divN (Value.name rfl) (lit _ _ 32) (by decide)) (lit _ _ 16))
              (remN (Value.name rfl) (lit _ _ 16) (by decide))) hidx_lt)
  let evP (j i : Nat) : CV := prior (operations msg) (1024 * first + 2 * rev4 i * 1024) j
  let odP (j i : Nat) : CV := prior (operations msg) (1024 * first + (2 * rev4 i + 1) * 1024) j
  have hStep : ∀ j b, b = 64 * j →
      dualStep msg (1024 * first) first (evP j) (odP j) j (if j = 0 then 1 else 0) = (evP (j + 1), odP (j + 1)) := by
    intro j b hb
    ext i
    · have hdiv : (1024 * first + 2 * rev4 i * 1024) / 1024 = first + 2 * rev4 i := by omega
      have hpos : 1024 * first + 64 * j + 2 * rev4 i * 1024 = 1024 * first + 2 * rev4 i * 1024 + 64 * j := by omega
      change (operations msg).block (evP j i) (1024 * first + 64 * j + 2 * rev4 i * 1024) 64 (first + 2 * rev4 i) (if j = 0 then 1 else 0) = _
      rw [hpos, ← hdiv]; rfl
    · have hdiv : (1024 * first + (2 * rev4 i + 1) * 1024) / 1024 = first + 2 * rev4 i + 1 := by omega
      have hpos : 1024 * first + 64 * j + (2 * rev4 i + 1) * 1024 = 1024 * first + (2 * rev4 i + 1) * 1024 + 64 * j := by omega
      change (operations msg).block (odP j i) (1024 * first + 64 * j + (2 * rev4 i + 1) * 1024) 64 (first + 2 * rev4 i + 1) (if j = 0 then 1 else 0) = _
      rw [hpos, ← hdiv]; rfl
  have hhalf :
      (let p1 := dualStep msg (1024 * first) first (fun _ => iv) (fun _ => iv) 0 1
       let p2 := dualStep msg (1024 * first) first p1.1 p1.2 1 0
       let p3 := dualStep msg (1024 * first) first p2.1 p2.2 2 0
       let p4 := dualStep msg (1024 * first) first p3.1 p3.2 3 0
       let p5 := dualStep msg (1024 * first) first p4.1 p4.2 4 0
       let p6 := dualStep msg (1024 * first) first p5.1 p5.2 5 0
       let p7 := dualStep msg (1024 * first) first p6.1 p6.2 6 0
       dualStep msg (1024 * first) first p7.1 p7.2 7 0) = (evP 8, odP 8) := by
    have s0 : dualStep msg (1024 * first) first (fun _ => iv) (fun _ => iv) 0 1 = (evP 1, odP 1) := hStep 0 0 rfl
    have s1 := hStep 1 64 rfl; have s2 := hStep 2 128 rfl; have s3 := hStep 3 192 rfl
    have s4 := hStep 4 256 rfl; have s5 := hStep 5 320 rfl; have s6 := hStep 6 384 rfl; have s7 := hStep 7 448 rfl
    simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide,
      show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 0 by decide,
      show (7 : Nat) ≠ 0 by decide, ↓reduceIte] at s1 s2 s3 s4 s5 s6 s7
    dsimp only; rw [s0, s1, s2, s3, s4, s5, s6, s7]
  refine bindVal (v := dualCVs (evP 8) (odP 8)) ?_ ?_
  · have h0 : (((msg.drop (1024 * first)).take 32768).drop 0).take 32256 = (msg.drop (1024 * first)).take 32256 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    rw [← congrArg (fun p => dualCVs p.1 p.2) hhalf]
    refine m4__chain8_gives sh sx msg hb (fun _ => iv) (fun _ => iv) (1024 * first) first 1 0
      (Nat.le_trans (Nat.add_le_add_left (by omega) _) hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 1) (.cons (lit _ _ 0) .nil)))))
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 32256) (Nat.zero_le _) (by rw [hlen]; omega) rfl
  · have h1 : (((msg.drop (1024 * first)).take 32768).drop 512).take 32256 = (msg.drop (1024 * first + 512)).take 32256 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    have hStep512 : ∀ j, j ≥ 8 →
        dualStep msg (1024 * first + 512) first (evP j) (odP j) (j - 8) 0 = (evP (j + 1), odP (j + 1)) := by
      intro j hj
      have hsub : 1024 * first + 512 + 64 * (j - 8) = 1024 * first + 64 * j := by omega
      have hne : j ≠ 0 := by omega
      have hs := hStep j (64 * j) rfl
      simp only [hne, ↓reduceIte] at hs
      simpa only [dualStep, hsub] using hs
    have hfin :
        (let p1 := dualStep msg (1024 * first + 512) first (evP 8) (odP 8) 0 0
         let p2 := dualStep msg (1024 * first + 512) first p1.1 p1.2 1 0
         let p3 := dualStep msg (1024 * first + 512) first p2.1 p2.2 2 0
         let p4 := dualStep msg (1024 * first + 512) first p3.1 p3.2 3 0
         let p5 := dualStep msg (1024 * first + 512) first p4.1 p4.2 4 0
         let p6 := dualStep msg (1024 * first + 512) first p5.1 p5.2 5 0
         let p7 := dualStep msg (1024 * first + 512) first p6.1 p6.2 6 0
         dualStep msg (1024 * first + 512) first p7.1 p7.2 7 2) =
        (fun i => (operations msg).leaf (1024 * first + 2 * rev4 i * 1024) 1024 false,
         fun i => (operations msg).leaf (1024 * first + (2 * rev4 i + 1) * 1024) 1024 false) := by
      have s8 := hStep512 8 (by decide); have s9 := hStep512 9 (by decide); have s10 := hStep512 10 (by decide)
      have s11 := hStep512 11 (by decide); have s12 := hStep512 12 (by decide); have s13 := hStep512 13 (by decide)
      have s14 := hStep512 14 (by decide)
      dsimp only; rw [s8, s9, s10, s11, s12, s13, s14]
      ext i
      · have hdiv : (1024 * first + 2 * rev4 i * 1024) / 1024 = first + 2 * rev4 i := by omega
        have hpos : 1024 * first + 512 + 64 * 7 + 2 * rev4 i * 1024 = 1024 * first + 2 * rev4 i * 1024 + 960 := by omega
        change (operations msg).block (evP 15 i) _ 64 (first + 2 * rev4 i) 2 = _
        rw [hpos, ← hdiv]; rfl
      · have hdiv : (1024 * first + (2 * rev4 i + 1) * 1024) / 1024 = first + 2 * rev4 i + 1 := by omega
        have hpos : 1024 * first + 512 + 64 * 7 + (2 * rev4 i + 1) * 1024 = 1024 * first + (2 * rev4 i + 1) * 1024 + 960 := by omega
        change (operations msg).block (odP 15 i) _ 64 (first + 2 * rev4 i + 1) 2 = _
        rw [hpos, ← hdiv]; rfl
    rw [← congrArg (fun p => dualCVs p.1 p.2) hfin]
    refine m4__chain8_gives sh sx msg hb (evP 8) (odP 8) (1024 * first + 512) first 0 2
      (by rw [Nat.add_assoc]; exact hoff)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 2) .nil)))))
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 512) (lit _ _ 32768) (by omega) (by rw [hlen]; exact Nat.le_refl _) rfl

theorem m4__parents_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (ev od : Nat → CV) :
    Gives ds "m4__parents" [dualCVs ev od]
      (cvsW 16 (fun i => (compress iv (parentBlock (ev i) (od i)) 0 64 4).first)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_m4__parents (by rfl) actual _).mpr
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  refine bindVal (v := cvsW 16 (fun _ => iv)) ?_ ?_
  · unfold cvsW grid
    apply buildTable; intro i hi
    have hi128 : i < 128 := hi
    exact selectWord (Value.name (x := "iv") rfl) (divN (Value.name (x := "i") rfl) (lit _ _ 16) (by decide))
      (by simp [iv, CV.words, Quad.words]; omega)
  refine bindVal (v := controlsW 16 (fun _ => 0) 64 4) ?_ ?_
  · unfold controlsW grid
    apply buildTable; intro i hi
    have hi64 : i < 64 := hi
    by_cases h32 : i < 32
    · refine ifLtTrue (Value.name rfl) (lit _ _ 32) h32 ?_
      have hd : i / 16 = 0 ∨ i / 16 = 1 := by omega
      have hval : ([(word 0).val, (word (0 / 2 ^ 32)).val, (word 64).val, (word 4).val]).getD (i / 16) 0 = 0 % 2 ^ 32 := by
        rcases hd with h | h <;> rw [h] <;> rfl
      rw [hval]; exact wordCall (lit _ _ 0)
    · refine ifLtFalse (Value.name rfl) (lit _ _ 32) h32 ?_
      by_cases h48 : i < 48
      · refine ifLtTrue (Value.name rfl) (lit _ _ 48) h48 ?_
        have hd : i / 16 = 2 := by omega
        have hval : ([(word 0).val, (word (0 / 2 ^ 32)).val, (word 64).val, (word 4).val]).getD (i / 16) 0 = 64 % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]; exact wordCall (lit _ _ 64)
      · refine ifLtFalse (Value.name rfl) (lit _ _ 48) h48 ?_
        have hd : i / 16 = 3 := by omega
        have hval : ([(word 0).val, (word (0 / 2 ^ 32)).val, (word 64).val, (word 4).val]).getD (i / 16) 0 = 4 % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]; exact wordCall (lit _ _ 4)
  let outB := fun i => compress iv (parentBlock (ev i) (od i)) 0 64 4
  refine bindVal (v := blocksW 16 outB) ?_ ?_
  · exact m3__group_gives sh sx (fun _ => iv) (fun i => parentBlock (ev i) (od i)) (fun _ => 0) 64 4
      (.cons (Value.name rfl) (.cons (dualCVs_eq_parentBlocks ev od ▸ Value.name (x := "h") rfl) (.cons (Value.name rfl) .nil)))
  · unfold cvsW grid
    apply buildTable; intro i hi
    have hi128 : i < 128 := hi
    have hf := first128_eq outB i hi128
    rw [← hf]
    exact gridAt (W := 16) (count := 16) (ws := fun k => (outB k).words) (i := i % 16) (j := i / 16)
      (Value.name (x := "hs") rfl) (Value.name (x := "i") rfl) (Nat.mod_lt i (by decide)) (by omega) (by omega)

theorem group32_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat) (root : Bool)
    (hoff : 1024 * first + 32768 ≤ msg.length) (ht : first + 32 ≤ 2 ^ 64) :
    Gives ds "group32" [bytesVal ((msg.drop (1024 * first)).take 32768), .int first, .int (rootFlag root)]
      (cvVal (serial (operations msg) (1024 * first) 32768 root)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_group32 (by rfl) actual _).mpr
  let pairFn : Nat → CV := fun i => serial (operations msg) (1024 * first + rev4 i * 2048) 2048 false
  have hpairEq : (fun i => (compress iv (parentBlock
      ((operations msg).leaf (1024 * first + 2 * rev4 i * 1024) 1024 false)
      ((operations msg).leaf (1024 * first + (2 * rev4 i + 1) * 1024) 1024 false)) 0 64 4).first) = pairFn := by
    funext i
    have hsp := serial_pow2 (operations msg) (1024 * first + rev4 i * 2048) 0 false
    simp only [Nat.pow_zero, Nat.mul_one, show 1024 * 2 ^ 1 = 2048 from rfl] at hsp
    rw [serial_small _ _ 1024 false (Nat.le_refl _), serial_small _ _ 1024 false (Nat.le_refl _)] at hsp
    simp only [pairFn, hsp, Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ops_merge]
    rw [show 2 * rev4 i * 1024 = rev4 i * 2048 by omega,
        show (2 * rev4 i + 1) * 1024 = rev4 i * 2048 + 1024 by omega, Nat.add_assoc]
  refine bindVal (v := cvsW 16 pairFn) ?_ ?_
  · apply (Value.call (by decide) (by decide) sx.h_m4__pairs (by rfl)
      (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)) _).mpr
    rw [← congrArg (cvsW 16) hpairEq]
    exact m4__parents_gives sh sx _ _
      (.cons (m4__leaves_gives sh sx msg hb first hoff ht (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) .nil)
  · let r1 := fun i => (compress iv (parentBlock (pairFn (pairL 8 i)) (pairFn (pairR 8 i))) 0 64 4).first
    let r2 := fun i => (compress iv (parentBlock (r1 (pairL 4 i)) (r1 (pairR 4 i))) 0 64 4).first
    let r3 := fun i => (compress iv (parentBlock (r2 (pairL 2 i)) (r2 (pairR 2 i))) 0 64 4).first
    have hred := reduce16_eq msg (1024 * first) 1 root pairFn (fun i _ => rfl)
    have h32 : (1024 * 2 ^ (1 + 4) : Nat) = 32768 := rfl
    rw [h32] at hred
    rw [← hred]
    exact end_pair_gives sh sx r3 root 1 (Or.inr (Or.inr rfl))
      (.cons (parent_row_gives sh sx r2 2
        (.cons (parent_row_gives sh sx r1 4
          (.cons (parent_row_gives sh sx pairFn 8
            (.cons (Value.name rfl) (.cons (lit _ _ 8) .nil)))
          (.cons (lit _ _ 4) .nil)))
        (.cons (lit _ _ 2) .nil)))
      (.cons (Value.name rfl) (.cons (lit _ _ 1) .nil)))

/-! ## 3. 16-Way Tail AVX-512 Engine (`columns` .. `leaves`, `group_value_at`, `wide_tree_at`) -/

private def pick4 {A : Type} (x0 x1 x2 x3 : A) (q : Nat) : A :=
  if q = 0 then x0 else if q = 1 then x1 else if q = 2 then x2 else x3

theorem columns_gives {ds : List Def} (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (o0 o1 o2 o3 : Nat)
    (h0 : o0 + 3136 ≤ msg.length) (h1 : o1 + 3136 ≤ msg.length)
    (h2 : o2 + 3136 ≤ msg.length) (h3 : o3 + 3136 ≤ msg.length) :
    Gives ds "columns"
      [bytesVal ((msg.drop o0).take 3136), bytesVal ((msg.drop o1).take 3136),
       bytesVal ((msg.drop o2).take 3136), bytesVal ((msg.drop o3).take 3136)]
      (blocksW 16 (fun i =>
        let r := rev4 i
        block msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_columns (by rfl) actual _).mpr
  have hlen : ∀ o, o + 3136 ≤ msg.length → ((msg.drop o).take 3136).length = 3136 := by
    intro o ho; rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  let ws4 : Val := tab 4 (fun q => encoded (wordsOfList ((msg.drop (pick4 o0 o1 o2 o3 q)).take 3136)))
  refine bindVal (v := ws4) ?_ ?_
  · have hlist : ws4 = .list [encoded (wordsOfList ((msg.drop o0).take 3136)),
        encoded (wordsOfList ((msg.drop o1).take 3136)),
        encoded (wordsOfList ((msg.drop o2).take 3136)),
        encoded (wordsOfList ((msg.drop o3).take 3136))] := by
      unfold ws4 tab; simp [List.range_succ, pick4]
    rw [hlist]
    apply listVal
    exact .cons (wordsCall (Value.name (x := "q0") rfl) (by rw [hlen o0 h0]) (slice_lt256 hb o0 3136))
      (.cons (wordsCall (Value.name (x := "q1") rfl) (by rw [hlen o1 h1]) (slice_lt256 hb o1 3136))
      (.cons (wordsCall (Value.name (x := "q2") rfl) (by rw [hlen o2 h2]) (slice_lt256 hb o2 3136))
      (.cons (wordsCall (Value.name (x := "q3") rfl) (by rw [hlen o3 h3]) (slice_lt256 hb o3 3136)) .nil)))
  · unfold blocksW grid
    apply buildTable; intro k hk
    have hk256 : k < 256 := hk
    have hrlt : rev4 (k % 16) < 16 := rev4_lt _ (Nat.mod_lt k (by decide))
    let r := rev4 (k % 16)
    have hqlt : r / 4 < 4 := by omega
    have hqo : pick4 o0 o1 o2 o3 (r / 4) + 3136 ≤ msg.length := by
      have : r / 4 = 0 ∨ r / 4 = 1 ∨ r / 4 = 2 ∨ r / 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [pick4, h, h0, h1, h2, h3]
    have hlen_q := hlen _ hqo
    have hidx : 256 * (r % 4) + k / 16 < 784 := by omega
    have hword_eq : (block msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64).words.getD (k / 16) 0 =
        (wordsOfList ((msg.drop (pick4 o0 o1 o2 o3 (r / 4))).take 3136)).getD (256 * (r % 4) + k / 16) 0 := by
      have hw : (block msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64).words.getD (k / 16) 0 =
          (little (byteAt msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64) (k / 16)).val := by
        have hj : k / 16 < 16 := by omega
        match hk16 : k / 16 with
        | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => rfl
        | _ + 16 => omega
      rw [hw]
      simp only [wordsOfList, hlen_q, show 3136 / 4 = 784 from rfl, List.getD,
        List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
      congr 1; unfold little; dsimp only
      have hbyte : ∀ j, j < 4 →
          byteAt msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64 (4 * (k / 16) + j) =
            ((msg.drop (pick4 o0 o1 o2 o3 (r / 4))).take 3136)[4 * (256 * (r % 4) + k / 16) + j]?.getD 0 := by
        intro j hj
        have hb1 : 4 * (256 * (r % 4) + k / 16) + j < 3136 := by omega
        have hb2 : 4 * (k / 16) + j < 64 := by omega
        have hb3 : pick4 o0 o1 o2 o3 (r / 4) + (4 * (256 * (r % 4) + k / 16) + j) =
            pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4) + (4 * (k / 16) + j) := by omega
        simp [byteAt, hb1, hb2, List.getElem?_drop, hb3]
      have hb0 : byteAt msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64 (4 * (k / 16)) =
          ((msg.drop (pick4 o0 o1 o2 o3 (r / 4))).take 3136)[4 * (256 * (r % 4) + k / 16)]?.getD 0 := by
        simpa using hbyte 0 (by decide)
      rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
    rw [hword_eq]
    exact selectWord
      (useTable (n := 4) (f := fun q => encoded (wordsOfList ((msg.drop (pick4 o0 o1 o2 o3 q)).take 3136)))
        (i := r / 4) (Value.name (x := "rows") rfl)
        (divN (m4__reverse_gives sx (k % 16) (.cons (remN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) .nil))
          (lit _ _ 4) (by decide)) hqlt)
      (addN (mulN (lit _ _ 256)
            (remN (m4__reverse_gives sx (k % 16) (.cons (remN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)) .nil))
              (lit _ _ 4) (by decide)))
            (divN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide)))
      (by simp [wordsOfList, hlen_q]; exact hidx)

private def ctTab16 (t0 t1 t2 t3 : Nat) : Val :=
  tab 32 (fun k =>
    let r := rev4 (k % 16)
    let ctr := pick4 t0 t1 t2 t3 (r / 4) + r % 4
    .word (if k < 16 then (word ctr).val else (word (ctr / 2 ^ 32)).val))

theorem compress_group_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hs : Nat → CV)
    (o0 o1 o2 o3 t0 t1 t2 t3 flag : Nat)
    (h0 : o0 + 3136 ≤ msg.length) (h1 : o1 + 3136 ≤ msg.length)
    (h2 : o2 + 3136 ≤ msg.length) (h3 : o3 + 3136 ≤ msg.length) :
    Gives ds "compress_group"
      [cvsW 16 hs, bytesVal ((msg.drop o0).take 3136), bytesVal ((msg.drop o1).take 3136),
       bytesVal ((msg.drop o2).take 3136), bytesVal ((msg.drop o3).take 3136),
       ctTab16 t0 t1 t2 t3, .int flag]
      (cvsW 16 (fun i =>
        let r := rev4 i
        (compress (hs i) (block msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64)
          (pick4 t0 t1 t2 t3 (r / 4) + r % 4) 64 flag).first)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_compress_group (by rfl) actual _).mpr
  refine bindVal (v := controlsW 16 (fun i => let r := rev4 i; pick4 t0 t1 t2 t3 (r / 4) + r % 4) 64 flag) ?_ ?_
  · unfold controlsW grid
    apply buildTable; intro i hi
    have hi64 : i < 64 := hi
    by_cases h32 : i < 32
    · refine ifLtTrue (Value.name rfl) (lit _ _ 32) h32 ?_
      have heq : ([(word (pick4 t0 t1 t2 t3 (rev4 (i % 16) / 4) + rev4 (i % 16) % 4)).val,
          (word ((pick4 t0 t1 t2 t3 (rev4 (i % 16) / 4) + rev4 (i % 16) % 4) / 2 ^ 32)).val,
          (word 64).val, (word flag).val]).getD (i / 16) 0 =
          (let r := rev4 (i % 16)
           let ctr := pick4 t0 t1 t2 t3 (r / 4) + r % 4
           if i < 16 then (word ctr).val else (word (ctr / 2 ^ 32)).val) := by
        by_cases h16 : i < 16
        · have hd : i / 16 = 0 := by omega
          simp [h16, hd]
        · have hd : i / 16 = 1 := by omega
          simp [h16, hd]
      rw [heq]
      exact useTable (n := 32)
        (f := fun k =>
          let r := rev4 (k % 16)
          let ctr := pick4 t0 t1 t2 t3 (r / 4) + r % 4
          .word (if k < 16 then (word ctr).val else (word (ctr / 2 ^ 32)).val))
        (i := i) (Value.name (x := "ct") rfl) (Value.name (x := "i") rfl) h32
    · refine ifLtFalse (Value.name rfl) (lit _ _ 32) h32 ?_
      by_cases h48 : i < 48
      · refine ifLtTrue (Value.name rfl) (lit _ _ 48) h48 ?_
        have hd : i / 16 = 2 := by omega
        have hval : ([(word (pick4 t0 t1 t2 t3 (rev4 (i % 16) / 4) + rev4 (i % 16) % 4)).val,
            (word ((pick4 t0 t1 t2 t3 (rev4 (i % 16) / 4) + rev4 (i % 16) % 4) / 2 ^ 32)).val,
            (word 64).val, (word flag).val]).getD (i / 16) 0 = 64 % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]; exact wordCall (lit _ _ 64)
      · refine ifLtFalse (Value.name rfl) (lit _ _ 48) h48 ?_
        have hd : i / 16 = 3 := by omega
        have hval : ([(word (pick4 t0 t1 t2 t3 (rev4 (i % 16) / 4) + rev4 (i % 16) % 4)).val,
            (word ((pick4 t0 t1 t2 t3 (rev4 (i % 16) / 4) + rev4 (i % 16) % 4) / 2 ^ 32)).val,
            (word 64).val, (word flag).val]).getD (i / 16) 0 = flag % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]; exact wordCall (Value.name rfl)
  let outB := fun i =>
    let r := rev4 i
    compress (hs i) (block msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64)
      (pick4 t0 t1 t2 t3 (r / 4) + r % 4) 64 flag
  refine bindVal (v := blocksW 16 outB) ?_ ?_
  · exact m3__group_gives sh sx hs
      (fun i => let r := rev4 i; block msg (pick4 o0 o1 o2 o3 (r / 4) + 1024 * (r % 4)) 64)
      (fun i => let r := rev4 i; pick4 t0 t1 t2 t3 (r / 4) + r % 4) 64 flag
      (.cons (Value.name rfl)
        (.cons (columns_gives sx msg hb o0 o1 o2 o3 h0 h1 h2 h3
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
        (.cons (Value.name rfl) .nil)))
  · unfold cvsW grid
    apply buildTable; intro i hi
    have hi128 : i < 128 := hi
    have hf := first128_eq outB i hi128
    rw [← hf]
    exact gridAt (W := 16) (count := 16) (ws := fun k => (outB k).words) (i := i % 16) (j := i / 16)
      (Value.name (x := "result") rfl) (Value.name (x := "i") rfl) (Nat.mod_lt i (by decide)) (by omega) (by omega)

private def step16 (msg : List Nat) (o0 o1 o2 o3 t0 t1 t2 t3 d : Nat) (hs : Nat → CV) (fl : Nat) : Nat → CV :=
  fun i =>
    let r := rev4 i
    (compress (hs i) (block msg (pick4 o0 o1 o2 o3 (r / 4) + d + 1024 * (r % 4)) 64)
      (pick4 t0 t1 t2 t3 (r / 4) + r % 4) 64 fl).first

theorem four_steps_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hs : Nat → CV)
    (o0 o1 o2 o3 t0 t1 t2 t3 fl0 fl3 : Nat)
    (h0 : o0 + 3328 ≤ msg.length) (h1 : o1 + 3328 ≤ msg.length)
    (h2 : o2 + 3328 ≤ msg.length) (h3 : o3 + 3328 ≤ msg.length) :
    let c1 := step16 msg o0 o1 o2 o3 t0 t1 t2 t3 0 hs fl0
    let c2 := step16 msg o0 o1 o2 o3 t0 t1 t2 t3 64 c1 0
    let c3 := step16 msg o0 o1 o2 o3 t0 t1 t2 t3 128 c2 0
    let c4 := step16 msg o0 o1 o2 o3 t0 t1 t2 t3 192 c3 fl3
    Gives ds "four_steps"
      [cvsW 16 hs, bytesVal ((msg.drop o0).take 3328), bytesVal ((msg.drop o1).take 3328),
       bytesVal ((msg.drop o2).take 3328), bytesVal ((msg.drop o3).take 3328),
       ctTab16 t0 t1 t2 t3, .int fl0, .int fl3]
      (cvsW 16 c4) := by
  intro c1 c2 c3 c4 _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_four_steps (by rfl) actual _).mpr
  have hsub : ∀ o d, o + 3328 ≤ msg.length → d + 3136 ≤ 3328 →
      (((msg.drop o).take 3328).drop d).take 3136 = (msg.drop (o + d)).take 3136 := by
    intro o d _ hd; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  have hlen : ∀ o, o + 3328 ≤ msg.length → ((msg.drop o).take 3328).length = 3328 := by
    intro o ho; rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hpickAdd : ∀ d q, pick4 (o0 + d) (o1 + d) (o2 + d) (o3 + d) q = pick4 o0 o1 o2 o3 q + d := by
    intro d q; unfold pick4
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  have mkStep : ∀ (d : Nat) (hcur : Nat → CV) (fl : Nat), d + 3136 ≤ 3328 →
      (fun i => let r := rev4 i
        (compress (hcur i) (block msg (pick4 (o0 + d) (o1 + d) (o2 + d) (o3 + d) (r / 4) + 1024 * (r % 4)) 64)
          (pick4 t0 t1 t2 t3 (r / 4) + r % 4) 64 fl).first) =
      step16 msg o0 o1 o2 o3 t0 t1 t2 t3 d hcur fl := by
    intro d hcur fl _; funext i; simp only [step16, hpickAdd]
  refine bindVal (v := cvsW 16 c1) ?_ ?_
  · rw [show c1 = _ from (mkStep 0 hs fl0 (by omega)).symm]
    refine compress_group_gives sh sx msg hb hs (o0 + 0) (o1 + 0) (o2 + 0) (o3 + 0) t0 t1 t2 t3 fl0
      (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))))
    · rw [← hsub o0 0 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3136) (by omega) (by rw [hlen o0 h0]; omega) (by omega)
    · rw [← hsub o1 0 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3136) (by omega) (by rw [hlen o1 h1]; omega) (by omega)
    · rw [← hsub o2 0 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3136) (by omega) (by rw [hlen o2 h2]; omega) (by omega)
    · rw [← hsub o3 0 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3136) (by omega) (by rw [hlen o3 h3]; omega) (by omega)
  refine bindVal (v := cvsW 16 c2) ?_ ?_
  · rw [show c2 = _ from (mkStep 64 c1 0 (by omega)).symm]
    refine compress_group_gives sh sx msg hb c1 (o0 + 64) (o1 + 64) (o2 + 64) (o3 + 64) t0 t1 t2 t3 0
      (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil)))))))
    · rw [← hsub o0 64 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 64) (lit _ _ 3200) (by omega) (by rw [hlen o0 h0]; omega) (by omega)
    · rw [← hsub o1 64 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 64) (lit _ _ 3200) (by omega) (by rw [hlen o1 h1]; omega) (by omega)
    · rw [← hsub o2 64 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 64) (lit _ _ 3200) (by omega) (by rw [hlen o2 h2]; omega) (by omega)
    · rw [← hsub o3 64 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 64) (lit _ _ 3200) (by omega) (by rw [hlen o3 h3]; omega) (by omega)
  refine bindVal (v := cvsW 16 c3) ?_ ?_
  · rw [show c3 = _ from (mkStep 128 c2 0 (by omega)).symm]
    refine compress_group_gives sh sx msg hb c2 (o0 + 128) (o1 + 128) (o2 + 128) (o3 + 128) t0 t1 t2 t3 0
      (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil)))))))
    · rw [← hsub o0 128 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 128) (lit _ _ 3264) (by omega) (by rw [hlen o0 h0]; omega) (by omega)
    · rw [← hsub o1 128 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 128) (lit _ _ 3264) (by omega) (by rw [hlen o1 h1]; omega) (by omega)
    · rw [← hsub o2 128 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 128) (lit _ _ 3264) (by omega) (by rw [hlen o2 h2]; omega) (by omega)
    · rw [← hsub o3 128 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 128) (lit _ _ 3264) (by omega) (by rw [hlen o3 h3]; omega) (by omega)
  · rw [show c4 = _ from (mkStep 192 c3 fl3 (by omega)).symm]
    refine compress_group_gives sh sx msg hb c3 (o0 + 192) (o1 + 192) (o2 + 192) (o3 + 192) t0 t1 t2 t3 fl3
      (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))))
    · rw [← hsub o0 192 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 192) (lit _ _ 3328) (by omega) (by rw [hlen o0 h0]; omega) (by omega)
    · rw [← hsub o1 192 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 192) (lit _ _ 3328) (by omega) (by rw [hlen o1 h1]; omega) (by omega)
    · rw [← hsub o2 192 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 192) (lit _ _ 3328) (by omega) (by rw [hlen o2 h2]; omega) (by omega)
    · rw [← hsub o3 192 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 192) (lit _ _ 3328) (by omega) (by rw [hlen o3 h3]; omega) (by omega)

theorem leaves_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256)
    (t0 t1 t2 t3 : Nat)
    (h0 : 1024 * t0 + 4096 ≤ msg.length) (h1 : 1024 * t1 + 4096 ≤ msg.length)
    (h2 : 1024 * t2 + 4096 ≤ msg.length) (h3 : 1024 * t3 + 4096 ≤ msg.length)
    (ht0 : t0 + 4 ≤ 2 ^ 64) (ht1 : t1 + 4 ≤ 2 ^ 64) (ht2 : t2 + 4 ≤ 2 ^ 64) (ht3 : t3 + 4 ≤ 2 ^ 64) :
    Gives ds "leaves"
      [bytesVal ((msg.drop (1024 * t0)).take 4096), bytesVal ((msg.drop (1024 * t1)).take 4096),
       bytesVal ((msg.drop (1024 * t2)).take 4096), bytesVal ((msg.drop (1024 * t3)).take 4096),
       .int t0, .int t1, .int t2, .int t3]
      (cvsW 16 (fun i =>
        let r := rev4 i
        (operations msg).leaf (1024 * pick4 t0 t1 t2 t3 (r / 4) + 1024 * (r % 4)) 1024 false)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_leaves (by rfl) actual _).mpr
  have hlen : ∀ t, 1024 * t + 4096 ≤ msg.length → ((msg.drop (1024 * t)).take 4096).length = 4096 := by
    intro t ht; rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hsub : ∀ t d, 1024 * t + 4096 ≤ msg.length → d + 3328 ≤ 4096 →
      (((msg.drop (1024 * t)).take 4096).drop d).take 3328 = (msg.drop (1024 * t + d)).take 3328 := by
    intro t d _ hd; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  refine bindVal (v := cvsW 16 (fun _ => iv)) ?_ ?_
  · unfold cvsW grid
    apply buildTable; intro k hk
    have hk128 : k < 128 := hk
    exact selectWord (Value.name (x := "iv8") rfl) (divN (Value.name (x := "k") rfl) (lit _ _ 16) (by decide))
      (by simp [iv, CV.words, Quad.words]; omega)
  let cntTab : Val := tab 4 (fun q => .int (pick4 t0 t1 t2 t3 q))
  refine bindVal (v := cntTab) ?_ ?_
  · have hlist : cntTab = .list [.int t0, .int t1, .int t2, .int t3] := by
      unfold cntTab tab; simp [List.range_succ, pick4]
    rw [hlist]
    apply listVal
    exact .cons (Value.name (x := "t0") rfl) (.cons (Value.name (x := "t1") rfl)
      (.cons (Value.name (x := "t2") rfl) (.cons (Value.name (x := "t3") rfl) .nil)))
  refine bindVal (v := tab 16 (fun k => let r := rev4 k; .counter (pick4 t0 t1 t2 t3 (r / 4) + r % 4))) ?_ ?_
  · apply buildTable; intro k hk
    have hk16 : k < 16 := hk
    have hrlt : rev4 k < 16 := rev4_lt k hk16
    have hqlt : rev4 k / 4 < 4 := by omega
    have hclt : pick4 t0 t1 t2 t3 (rev4 k / 4) + rev4 k % 4 < 2 ^ 64 := by
      have : rev4 k / 4 = 0 ∨ rev4 k / 4 = 1 ∨ rev4 k / 4 = 2 ∨ rev4 k / 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [pick4, h] <;> omega
    exact counterNat (addN
      (useTable (n := 4) (f := fun q => .int (pick4 (A := Nat) t0 t1 t2 t3 q)) (i := rev4 k / 4)
        (Value.name (x := "counts") rfl)
        (divN (m4__reverse_gives sx k (.cons (Value.name (x := "k") rfl) .nil)) (lit _ _ 4) (by decide)) hqlt)
      (remN (m4__reverse_gives sx k (.cons (Value.name (x := "k") rfl) .nil)) (lit _ _ 4) (by decide))) hclt
  refine bindVal (v := ctTab16 t0 t1 t2 t3) ?_ ?_
  · unfold ctTab16
    apply buildTable; intro k hk
    have hk32 : k < 32 := hk
    by_cases h16 : k < 16
    · refine ifLtTrue (Value.name rfl) (lit _ _ 16) h16 ?_
      have hm : k % 16 = k := Nat.mod_eq_of_lt h16
      simp only [h16, hm, ↓reduceIte, word]
      exact loCall (useTable (n := 16) (f := fun j => let r := rev4 j; .counter (pick4 t0 t1 t2 t3 (r / 4) + r % 4))
        (i := k) (Value.name (x := "ctrs") rfl) (Value.name (x := "k") rfl) h16)
    · refine ifLtFalse (Value.name rfl) (lit _ _ 16) h16 ?_
      have hm : k % 16 = k - 16 := by omega
      have hrlt : rev4 (k - 16) < 16 := rev4_lt _ (by omega)
      have hclt : (pick4 t0 t1 t2 t3 (rev4 (k - 16) / 4) + rev4 (k - 16) % 4) / 2 ^ 32 < 2 ^ 32 := by
        have : rev4 (k - 16) / 4 = 0 ∨ rev4 (k - 16) / 4 = 1 ∨ rev4 (k - 16) / 4 = 2 ∨ rev4 (k - 16) / 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [pick4, h] <;> omega
      simp only [h16, hm, ↓reduceIte, word]
      rw [Nat.mod_eq_of_lt hclt]
      exact hiCall (useTable (n := 16) (f := fun j => let r := rev4 j; .counter (pick4 t0 t1 t2 t3 (r / 4) + r % 4))
        (i := k - 16) (Value.name (x := "ctrs") rfl) (subN (Value.name (x := "k") rfl) (lit _ _ 16) (by omega)) (by omega))
  let p (j i : Nat) : CV :=
    let r := rev4 i
    prior (operations msg) (1024 * pick4 t0 t1 t2 t3 (r / 4) + 1024 * (r % 4)) j
  have hpickMul : ∀ d q, pick4 (1024 * t0 + d) (1024 * t1 + d) (1024 * t2 + d) (1024 * t3 + d) q =
      1024 * pick4 t0 t1 t2 t3 q + d := by
    intro d q; unfold pick4
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  have hstep16_eq : ∀ j baseOff d, baseOff + d = 64 * j →
      step16 msg (1024 * t0 + baseOff) (1024 * t1 + baseOff) (1024 * t2 + baseOff) (1024 * t3 + baseOff)
        t0 t1 t2 t3 d (p j) (if j = 0 then 1 else 0) = p (j + 1) := by
    intro j baseOff d hbd; funext i
    simp only [step16, hpickMul]
    have hdiv : (1024 * pick4 t0 t1 t2 t3 (rev4 i / 4) + 1024 * (rev4 i % 4)) / 1024 =
        pick4 t0 t1 t2 t3 (rev4 i / 4) + rev4 i % 4 := by omega
    have hpos : 1024 * pick4 t0 t1 t2 t3 (rev4 i / 4) + baseOff + d + 1024 * (rev4 i % 4) =
        1024 * pick4 t0 t1 t2 t3 (rev4 i / 4) + 1024 * (rev4 i % 4) + 64 * j := by omega
    change (operations msg).block (p j i) _ 64 _ (if j = 0 then 1 else 0) = _
    rw [hpos, ← hdiv]; rfl
  have hfourEq : ∀ j baseOff, baseOff = 64 * j → j ≤ 12 →
      (let c1 := step16 msg (1024 * t0 + baseOff) (1024 * t1 + baseOff) (1024 * t2 + baseOff) (1024 * t3 + baseOff) t0 t1 t2 t3 0 (p j) (if j = 0 then 1 else 0)
       let c2 := step16 msg (1024 * t0 + baseOff) (1024 * t1 + baseOff) (1024 * t2 + baseOff) (1024 * t3 + baseOff) t0 t1 t2 t3 64 c1 0
       let c3 := step16 msg (1024 * t0 + baseOff) (1024 * t1 + baseOff) (1024 * t2 + baseOff) (1024 * t3 + baseOff) t0 t1 t2 t3 128 c2 0
       step16 msg (1024 * t0 + baseOff) (1024 * t1 + baseOff) (1024 * t2 + baseOff) (1024 * t3 + baseOff) t0 t1 t2 t3 192 c3 (if j = 12 then 2 else 0)) =
      if j = 12 then (fun i => let r := rev4 i; (operations msg).leaf (1024 * pick4 t0 t1 t2 t3 (r / 4) + 1024 * (r % 4)) 1024 false)
      else p (j + 4) := by
    intro j baseOff hbj hj12
    have s0 := hstep16_eq j baseOff 0 (by omega)
    have s1 := hstep16_eq (j + 1) baseOff 64 (by omega)
    have s2 := hstep16_eq (j + 2) baseOff 128 (by omega)
    simp only [show j + 1 ≠ 0 by omega, show j + 2 ≠ 0 by omega, ↓reduceIte] at s1 s2
    dsimp only; rw [s0, s1, s2]
    by_cases h12 : j = 12
    · subst h12; simp only [↓reduceIte]
      funext i; simp only [step16, hpickMul]
      have hdiv : (1024 * pick4 t0 t1 t2 t3 (rev4 i / 4) + 1024 * (rev4 i % 4)) / 1024 =
          pick4 t0 t1 t2 t3 (rev4 i / 4) + rev4 i % 4 := by omega
      have hpos : 1024 * pick4 t0 t1 t2 t3 (rev4 i / 4) + baseOff + 192 + 1024 * (rev4 i % 4) =
          1024 * pick4 t0 t1 t2 t3 (rev4 i / 4) + 1024 * (rev4 i % 4) + 960 := by omega
      change (operations msg).block (p 15 i) _ 64 _ 2 = _
      rw [hpos, ← hdiv]; rfl
    · simp only [h12, ↓reduceIte]
      have s3 := hstep16_eq (j + 3) baseOff 192 (by omega)
      simp only [show j + 3 ≠ 0 by omega, ↓reduceIte] at s3
      exact s3
  refine bindVal (v := cvsW 16 (p 4)) ?_ ?_
  · have heq := hfourEq 0 0 rfl (by decide); simp only [↓reduceIte, show (0 : Nat) ≠ 12 by decide] at heq
    rw [← congrArg (cvsW 16) heq]
    refine four_steps_gives sh sx msg hb (p 0) (1024 * t0 + 0) (1024 * t1 + 0) (1024 * t2 + 0) (1024 * t3 + 0)
      t0 t1 t2 t3 1 0 (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 1) (.cons (lit _ _ 0) .nil))))))))
    · rw [← hsub t0 0 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3328) (by omega) (by rw [hlen t0 h0]; omega) (by omega)
    · rw [← hsub t1 0 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3328) (by omega) (by rw [hlen t1 h1]; omega) (by omega)
    · rw [← hsub t2 0 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3328) (by omega) (by rw [hlen t2 h2]; omega) (by omega)
    · rw [← hsub t3 0 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3328) (by omega) (by rw [hlen t3 h3]; omega) (by omega)
  refine bindVal (v := cvsW 16 (p 8)) ?_ ?_
  · have heq := hfourEq 4 256 rfl (by decide); simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 12 by decide, ↓reduceIte] at heq
    rw [← congrArg (cvsW 16) heq]
    refine four_steps_gives sh sx msg hb (p 4) (1024 * t0 + 256) (1024 * t1 + 256) (1024 * t2 + 256) (1024 * t3 + 256)
      t0 t1 t2 t3 0 0 (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 0) .nil))))))))
    · rw [← hsub t0 256 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 256) (lit _ _ 3584) (by omega) (by rw [hlen t0 h0]; omega) (by omega)
    · rw [← hsub t1 256 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 256) (lit _ _ 3584) (by omega) (by rw [hlen t1 h1]; omega) (by omega)
    · rw [← hsub t2 256 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 256) (lit _ _ 3584) (by omega) (by rw [hlen t2 h2]; omega) (by omega)
    · rw [← hsub t3 256 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 256) (lit _ _ 3584) (by omega) (by rw [hlen t3 h3]; omega) (by omega)
  refine bindVal (v := cvsW 16 (p 12)) ?_ ?_
  · have heq := hfourEq 8 512 rfl (by decide); simp only [show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 12 by decide, ↓reduceIte] at heq
    rw [← congrArg (cvsW 16) heq]
    refine four_steps_gives sh sx msg hb (p 8) (1024 * t0 + 512) (1024 * t1 + 512) (1024 * t2 + 512) (1024 * t3 + 512)
      t0 t1 t2 t3 0 0 (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 0) .nil))))))))
    · rw [← hsub t0 512 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 512) (lit _ _ 3840) (by omega) (by rw [hlen t0 h0]; omega) (by omega)
    · rw [← hsub t1 512 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 512) (lit _ _ 3840) (by omega) (by rw [hlen t1 h1]; omega) (by omega)
    · rw [← hsub t2 512 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 512) (lit _ _ 3840) (by omega) (by rw [hlen t2 h2]; omega) (by omega)
    · rw [← hsub t3 512 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 512) (lit _ _ 3840) (by omega) (by rw [hlen t3 h3]; omega) (by omega)
  · have heq := hfourEq 12 768 rfl (by decide); simp only [show (12 : Nat) ≠ 0 by decide, ↓reduceIte] at heq
    rw [← congrArg (cvsW 16) heq]
    refine four_steps_gives sh sx msg hb (p 12) (1024 * t0 + 768) (1024 * t1 + 768) (1024 * t2 + 768) (1024 * t3 + 768)
      t0 t1 t2 t3 0 2 (by omega) (by omega) (by omega) (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 2) .nil))))))))
    · rw [← hsub t0 768 h0 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 768) (lit _ _ 4096) (by omega) (by rw [hlen t0 h0]; omega) (by omega)
    · rw [← hsub t1 768 h1 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 768) (lit _ _ 4096) (by omega) (by rw [hlen t1 h1]; omega) (by omega)
    · rw [← hsub t2 768 h2 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 768) (lit _ _ 4096) (by omega) (by rw [hlen t2 h2]; omega) (by omega)
    · rw [← hsub t3 768 h3 (by omega)]; exact sliceBytesLen (Value.name rfl) (lit _ _ 768) (lit _ _ 4096) (by omega) (by rw [hlen t3 h3]; omega) (by omega)

theorem group_value_at_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (base_c len pos n : Nat) (root : Bool)
    (h1024 : pos % 1024 = 0) (hn : n = 16384 ∨ n = 8192 ∨ n = 4096)
    (hpn : pos + n ≤ len) (hol : 1024 * base_c + len ≤ msg.length) (hmsg : msg.length < 2 ^ 64) :
    Gives ds "group_value_at"
      [bytesVal ((msg.drop (1024 * base_c)).take len), .int pos, .int n, .int base_c, .int (rootFlag root)]
      (cvVal (serial (operations msg) (1024 * base_c + pos) n root)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sx.h_group_value_at (by rfl) actual _).mpr
  have hsrc_len : ((msg.drop (1024 * base_c)).take len).length = len := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  let first := base_c + pos / 1024
  have hpos_eq : 1024 * base_c + pos = 1024 * first := by omega
  have hslice4 : ∀ d, pos + d + 4096 ≤ len → d % 1024 = 0 →
      (((msg.drop (1024 * base_c)).take len).drop (pos + d)).take 4096 =
        (msg.drop (1024 * (first + d / 1024))).take 4096 := by
    intro d hd hdm
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
        show 1024 * base_c + (pos + d) = 1024 * (first + d / 1024) by omega]
  have h1024_le : 1024 * first + n ≤ msg.length := by omega
  refine bindVal (v := .int first) (addN (Value.name rfl) (divN (Value.name rfl) (lit _ _ 1024) (by decide))) ?_
  refine bindVal (v := bytesVal ((msg.drop (1024 * first)).take 4096)) ?_ ?_
  · have ha0 := hslice4 0 (by rcases hn with rfl | rfl | rfl <;> omega) (by decide)
    simp only [Nat.add_zero, Nat.zero_div] at ha0
    rw [← ha0]
    exact sliceBytesLen (Value.name rfl) (Value.name rfl) (addN (Value.name rfl) (lit _ _ 4096))
      (by omega) (by rw [hsrc_len]; rcases hn with rfl | rfl | rfl <;> omega) (by omega)
  rcases hn with rfl | rfl | rfl
  · refine ifGeTrue (Value.name rfl) (lit _ _ 16384) (by decide) ?_
    refine bindVal (v := bytesVal ((msg.drop (1024 * (first + 4))).take 4096)) ?_ ?_
    · rw [← hslice4 4096 (by omega) (by decide)]
      exact sliceBytesLen (Value.name rfl) (addN (Value.name rfl) (lit _ _ 4096)) (addN (Value.name rfl) (lit _ _ 8192))
        (by omega) (by rw [hsrc_len]; omega) (by omega)
    refine bindVal (v := bytesVal ((msg.drop (1024 * (first + 8))).take 4096)) ?_ ?_
    · rw [← hslice4 8192 (by omega) (by decide)]
      exact sliceBytesLen (Value.name rfl) (addN (Value.name rfl) (lit _ _ 8192)) (addN (Value.name rfl) (lit _ _ 12288))
        (by omega) (by rw [hsrc_len]; omega) (by omega)
    refine bindVal (v := bytesVal ((msg.drop (1024 * (first + 12))).take 4096)) ?_ ?_
    · rw [← hslice4 12288 (by omega) (by decide)]
      exact sliceBytesLen (Value.name rfl) (addN (Value.name rfl) (lit _ _ 12288)) (addN (Value.name rfl) (lit _ _ 16384))
        (by omega) (by rw [hsrc_len]; omega) (by omega)
    let lf := fun i =>
      let r := rev4 i
      (operations msg).leaf (1024 * pick4 first (first + 4) (first + 8) (first + 12) (r / 4) + 1024 * (r % 4)) 1024 false
    refine bindVal (v := cvsW 16 lf) ?_ ?_
    · exact leaves_gives sh sx msg hb first (first + 4) (first + 8) (first + 12)
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) h1024_le)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) h1024_le)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) h1024_le)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact h1024_le)
        (by omega) (by omega) (by omega) (by omega)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 4))
            (.cons (addN (Value.name rfl) (lit _ _ 8)) (.cons (addN (Value.name rfl) (lit _ _ 12)) .nil))))))))
    · have hall : ∀ i < 16, lf i = serial (operations msg) (1024 * first + rev4 i * (1024 * 2 ^ 0)) (1024 * 2 ^ 0) false := by
        intro i hi
        have hrlt : rev4 i < 16 := rev4_lt i hi
        simp only [Nat.pow_zero, Nat.mul_one]
        rw [serial_small _ _ 1024 false (Nat.le_refl _)]
        have hp : 1024 * pick4 first (first + 4) (first + 8) (first + 12) (rev4 i / 4) + 1024 * (rev4 i % 4) =
            1024 * first + rev4 i * 1024 := by
          have : rev4 i / 4 = 0 ∨ rev4 i / 4 = 1 ∨ rev4 i / 4 = 2 ∨ rev4 i / 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [pick4, h] <;> omega
        simp only [lf, hp]
      let r1 := fun i => (compress iv (parentBlock (lf (pairL 8 i)) (lf (pairR 8 i))) 0 64 4).first
      let r2 := fun i => (compress iv (parentBlock (r1 (pairL 4 i)) (r1 (pairR 4 i))) 0 64 4).first
      let r3 := fun i => (compress iv (parentBlock (r2 (pairL 2 i)) (r2 (pairR 2 i))) 0 64 4).first
      have hred := reduce16_eq msg (1024 * first) 0 root lf hall
      rw [hpos_eq, show (16384 : Nat) = 1024 * 2 ^ (0 + 4) from rfl, ← hred]
      exact end_pair_gives sh sx r3 root 1 (Or.inr (Or.inr rfl))
        (.cons (parent_row_gives sh sx r2 2
          (.cons (parent_row_gives sh sx r1 4
            (.cons (parent_row_gives sh sx lf 8
              (.cons (Value.name rfl) (.cons (lit _ _ 8) .nil)))
            (.cons (lit _ _ 4) .nil)))
          (.cons (lit _ _ 2) .nil)))
        (.cons (Value.name rfl) (.cons (lit _ _ 1) .nil)))
  · refine ifGeFalse (Value.name rfl) (lit _ _ 16384) (by decide) ?_
    refine ifGeTrue (Value.name rfl) (lit _ _ 8192) (by decide) ?_
    refine bindVal (v := bytesVal ((msg.drop (1024 * (first + 4))).take 4096)) ?_ ?_
    · rw [← hslice4 4096 (by omega) (by decide)]
      exact sliceBytesLen (Value.name rfl) (addN (Value.name rfl) (lit _ _ 4096)) (addN (Value.name rfl) (lit _ _ 8192))
        (by omega) (by rw [hsrc_len]; omega) (by omega)
    let lf := fun i =>
      let r := rev4 i
      (operations msg).leaf (1024 * pick4 first (first + 4) first (first + 4) (r / 4) + 1024 * (r % 4)) 1024 false
    refine bindVal (v := cvsW 16 lf) ?_ ?_
    · exact leaves_gives sh sx msg hb first (first + 4) first (first + 4)
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) h1024_le)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact h1024_le)
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) h1024_le)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact h1024_le)
        (by omega) (by omega) (by omega) (by omega)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 4))
            (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 4)) .nil))))))))
    · have hall : ∀ j < 8, ∀ i < 16, rev4 i = j →
          lf i = serial (operations msg) (1024 * first + j * (1024 * 2 ^ 0)) (1024 * 2 ^ 0) false := by
        intro j hj i _ hrev
        simp only [Nat.pow_zero, Nat.mul_one]
        rw [serial_small _ _ 1024 false (Nat.le_refl _)]
        have hp : 1024 * pick4 first (first + 4) first (first + 4) (rev4 i / 4) + 1024 * (rev4 i % 4) =
            1024 * first + j * 1024 := by
          rw [hrev]
          have : j / 4 = 0 ∨ j / 4 = 1 := by omega
          rcases this with h | h <;> simp [pick4, h] <;> omega
        simp only [lf, hp]
      let r1 := fun i => (compress iv (parentBlock (lf (pairL 8 i)) (lf (pairR 8 i))) 0 64 4).first
      let r2 := fun i => (compress iv (parentBlock (r1 (pairL 4 i)) (r1 (pairR 4 i))) 0 64 4).first
      have hred := reduce8_eq msg (1024 * first) 0 root lf hall
      rw [hpos_eq, show (8192 : Nat) = 1024 * 2 ^ (0 + 3) from rfl, ← hred]
      exact end_pair_gives sh sx r2 root 2 (Or.inr (Or.inl rfl))
        (.cons (parent_row_gives sh sx r1 4
          (.cons (parent_row_gives sh sx lf 8
            (.cons (Value.name rfl) (.cons (lit _ _ 8) .nil)))
          (.cons (lit _ _ 4) .nil)))
        (.cons (Value.name rfl) (.cons (lit _ _ 2) .nil)))
  · refine ifGeFalse (Value.name rfl) (lit _ _ 16384) (by decide) ?_
    refine ifGeFalse (Value.name rfl) (lit _ _ 8192) (by decide) ?_
    let lf := fun i =>
      let r := rev4 i
      (operations msg).leaf (1024 * pick4 first first first first (r / 4) + 1024 * (r % 4)) 1024 false
    refine bindVal (v := cvsW 16 lf) ?_ ?_
    · exact leaves_gives sh sx msg hb first first first first
        h1024_le h1024_le h1024_le h1024_le (by omega) (by omega) (by omega) (by omega)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))))
    · have hl4 : ∀ i r, rev4 i = r → r < 4 →
          lf i = serial (operations msg) (1024 * first + r * (1024 * 2 ^ 0)) (1024 * 2 ^ 0) false := by
        intro i r hrev hr4
        simp only [Nat.pow_zero, Nat.mul_one]
        rw [serial_small _ _ 1024 false (Nat.le_refl _)]
        have hp : 1024 * pick4 first first first first (rev4 i / 4) + 1024 * (rev4 i % 4) =
            1024 * first + r * 1024 := by
          rw [hrev]; simp [pick4, show r / 4 = 0 by omega, show r % 4 = r by omega]; omega
        simp only [lf, hp]
      let r1 := fun i => (compress iv (parentBlock (lf (pairL 8 i)) (lf (pairR 8 i))) 0 64 4).first
      have hred := reduce4_eq msg (1024 * first) 0 root lf
        (by simpa using hl4 0 0 rfl (by decide))
        (by simpa using hl4 8 1 rfl (by decide))
        (by simpa using hl4 4 2 rfl (by decide))
        (by simpa using hl4 12 3 rfl (by decide))
      rw [hpos_eq, show (4096 : Nat) = 1024 * 2 ^ (0 + 2) from rfl, ← hred]
      exact end_pair_gives sh sx r1 root 4 (Or.inl rfl)
        (.cons (parent_row_gives sh sx lf 8 (.cons (Value.name rfl) (.cons (lit _ _ 8) .nil)))
        (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil)))

theorem wide_tree_at_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (base_c len : Nat)
    (hol : 1024 * base_c + len ≤ msg.length) (hmsg : msg.length < 2 ^ 64) :
    ∀ k pos n (root : Bool),
      pos % 1024 = 0 →
      1 ≤ n → n ≤ 1024 * 2 ^ k →
      pos + n ≤ len →
      Gives ds "wide_tree_at"
        [bytesVal ((msg.drop (1024 * base_c)).take len), .int pos, .int n, .int ((1024 * 2 ^ k - 1 : Nat) : Int),
         .int base_c, .int (rootFlag root)]
        (cvVal (serial (operations msg) (1024 * base_c + pos) n root)) := by
  intro k
  induction k with
  | zero =>
    intro pos n root _ _ hn hpn _ _ actual
    apply (Value.call (by decide) (by decide) sx.h_wide_tree_at (by rfl) actual _).mpr
    have hn1024 : n ≤ 1024 := by simpa using hn
    refine ifLeOrEqTrue (Value.name rfl) (lit _ _ 1024) hn1024 ?_
    rw [serial_small _ _ _ _ hn1024]
    exact leaf_at_gives sh msg hb base_c len pos n root hn1024 hpn hol (by omega)
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
        (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
  | succ k' ih =>
    intro pos n root h1024 hn1 hnk hpn _ _ actual
    apply (Value.call (by decide) (by decide) sx.h_wide_tree_at (by rfl) actual _).mpr
    have hsrc_len : ((msg.drop (1024 * base_c)).take len).length = len := by
      rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
    by_cases hn1024 : n ≤ 1024
    · refine ifLeOrEqTrue (Value.name rfl) (lit _ _ 1024) hn1024 ?_
      rw [serial_small _ _ _ _ hn1024]
      exact leaf_at_gives sh msg hb base_c len pos n root hn1024 hpn hol (by omega)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
    · refine ifLeOrEqFalse (Value.name rfl) (lit _ _ 1024) hn1024 (Value.name rfl) (lit _ _ 0)
        (by have := Nat.one_le_two_pow (n := k' + 1); omega) ?_
      by_cases hn32 : n = 32768
      · subst hn32
        refine ifEqTrue (Value.name rfl) (lit _ _ 32768) rfl ?_
        have hpos_eq : 1024 * base_c + pos = 1024 * (base_c + pos / 1024) := by omega
        rw [hpos_eq]
        refine group32_gives sh sx msg hb (base_c + pos / 1024) root (by omega) (by omega)
          (.cons ?_ (.cons (addN (Value.name rfl) (divN (Value.name rfl) (lit _ _ 1024) (by decide)))
            (.cons (Value.name rfl) .nil)))
        have hsub : (((msg.drop (1024 * base_c)).take len).drop pos).take 32768 =
            (msg.drop (1024 * (base_c + pos / 1024))).take 32768 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, hpos_eq]
        rw [← hsub]
        exact sliceBytesLen (Value.name rfl) (Value.name rfl) (addN (Value.name rfl) (lit _ _ 32768))
          (by omega) (by rw [hsrc_len]; omega) (by omega)
      · refine ifEqFalse (Value.name rfl) (lit _ _ 32768) hn32 ?_
        by_cases hn16 : n = 16384
        · refine ifEqTrue (Value.name rfl) (lit _ _ 16384) hn16 ?_
          exact group_value_at_gives sh sx msg hb base_c len pos n root h1024 (Or.inl hn16) hpn hol hmsg
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
        · refine ifEqFalse (Value.name rfl) (lit _ _ 16384) hn16 ?_
          by_cases hn8 : n = 8192
          · refine ifEqTrue (Value.name rfl) (lit _ _ 8192) hn8 ?_
            exact group_value_at_gives sh sx msg hb base_c len pos n root h1024 (Or.inr (Or.inl hn8)) hpn hol hmsg
              (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
          · refine ifEqFalse (Value.name rfl) (lit _ _ 8192) hn8 ?_
            by_cases hn4 : n = 4096
            · refine ifEqTrue (Value.name rfl) (lit _ _ 4096) hn4 ?_
              exact group_value_at_gives sh sx msg hb base_c len pos n root h1024 (Or.inr (Or.inr hn4)) hpn hol hmsg
                (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
            · refine ifEqFalse (Value.name rfl) (lit _ _ 4096) hn4 ?_
              have hpos2 : 0 < 2 ^ k' := Nat.two_pow_pos k'
              have hhalf : (1024 * 2 ^ (k' + 1) - 1) / 2 = 1024 * 2 ^ k' - 1 := by rw [Nat.pow_succ]; omega
              have hcut : (1024 * 2 ^ k' - 1) + 1 = 1024 * 2 ^ k' := by omega
              refine bindVal (v := .int ((1024 * 2 ^ k' - 1 : Nat) : Int)) ?_ ?_
              · have hd := divN (i := 1024 * 2 ^ (k' + 1) - 1) (Value.name (defs := ds) (env := d_wide_tree_at.params.zip
                    [bytesVal ((msg.drop (1024 * base_c)).take len), .int pos, .int n, .int ((1024 * 2 ^ (k' + 1) - 1 : Nat) : Int),
                     .int base_c, .int (rootFlag root)]) (x := "limit") rfl) (lit _ _ 2) (by decide)
                rwa [hhalf] at hd
              refine bindVal (v := .int ((1024 * 2 ^ k' : Nat) : Int)) ?_ ?_
              · have ha := addN (i := 1024 * 2 ^ k' - 1) (Value.name (defs := ds) (env := ("half", .int ((1024 * 2 ^ k' - 1 : Nat) : Int)) :: d_wide_tree_at.params.zip
                    [bytesVal ((msg.drop (1024 * base_c)).take len), .int pos, .int n, .int ((1024 * 2 ^ (k' + 1) - 1 : Nat) : Int),
                     .int base_c, .int (rootFlag root)]) (x := "half") rfl) (lit _ _ 1)
                rwa [hcut] at ha
              by_cases hle : n ≤ 1024 * 2 ^ k'
              · refine ifLeTrue (Value.name rfl) (Value.name rfl) hle ?_
                exact ih pos n root h1024 hn1 hle hpn
                  (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
                    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))
              · refine ifLeFalse (Value.name rfl) (Value.name rfl) hle ?_
                have hrem1 : 1 ≤ n - 1024 * 2 ^ k' := by omega
                have hrem2 : n - 1024 * 2 ^ k' ≤ 1024 * 2 ^ k' := by rw [Nat.pow_succ] at hnk; omega
                refine bindVal (v := cvVal (serial (operations msg) (1024 * base_c + pos) (1024 * 2 ^ k') false)) ?_ ?_
                · exact ih pos (1024 * 2 ^ k') false h1024 (by omega) (Nat.le_refl _) (by omega)
                    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
                      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil))))))
                refine bindVal (v := cvVal (serial (operations msg) (1024 * base_c + (pos + 1024 * 2 ^ k')) (n - 1024 * 2 ^ k') false)) ?_ ?_
                · exact ih (pos + 1024 * 2 ^ k') (n - 1024 * 2 ^ k') false (by omega) hrem1 hrem2 (by omega)
                    (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (Value.name rfl))
                      (.cons (subN (Value.name rfl) (Value.name rfl) (by omega))
                        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil))))))
                have hsp := serial_pow_add (operations msg) (1024 * base_c + pos) k' (n - 1024 * 2 ^ k') root hrem1 hrem2
                have hadd : 1024 * 2 ^ k' + (n - 1024 * 2 ^ k') = n := by omega
                rw [hadd] at hsp
                rw [hsp, Ops.parent, ops_merge, Nat.add_assoc]
                exact parent_value_gives sh _ _ (rootFlag root + 4) (by cases root <;> decide)
                  (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 4)) .nil)))

private theorem serial_split_const_x86 (msg : List Nat) (pos p n h : Nat)
    (hn : n = 1024 * 2 ^ (p + 1)) (hh : h = 1024 * 2 ^ p) :
    serial (operations msg) pos n false =
      (compress iv (parentBlock (serial (operations msg) pos h false)
                                (serial (operations msg) (pos + h) h false)) 0 64 4).first := by
  rw [hn, serial_pow2, hh]; rfl

theorem sideAndTail_x86 {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hmsg : msg.length < 2 ^ 64) :
    SideAndTail ds msg := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hle _ _ actual
    apply (Value.call (by decide) (by decide) sx.h_block128_l64 (by rfl) actual _).mpr
    have hlen : ((msg.drop (k * 131072)).take 131072).length = 131072 := by
      rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
    have h128 : 1024 * (128 * k) + 131072 ≤ msg.length := by
      rw [← Nat.mul_assoc, show 1024 * 128 = 131072 from rfl, Nat.mul_comm 131072 k, ← Nat.succ_mul]; exact hle
    have hht : 128 * k + 128 ≤ 2 ^ 64 := by
      have : 1024 * (128 * k + 128) ≤ msg.length := by rw [Nat.mul_add]; exact h128
      omega
    rw [serial_split_const_x86 msg (131072 * k) 5 65536 32768 rfl rfl,
        show 131072 * k = 1024 * (128 * k) by omega,
        show 1024 * (128 * k) + 32768 = 1024 * (128 * k + 32) by omega]
    refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
    · refine group32_gives sh sx msg hb (128 * k) false
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) h128)
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) hht)
        (.cons ?_ (.cons (mulN (lit _ _ 128) (Value.name rfl)) (.cons (lit _ _ 0) .nil)))
      have h0 : (((msg.drop (k * 131072)).take 131072).drop 0).take 32768 = (msg.drop (1024 * (128 * k))).take 32768 := by
        rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega), show k * 131072 = 1024 * (128 * k) by omega]
      rw [← h0]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 32768) (by omega) (by rw [hlen]; omega) (by omega)
    · refine group32_gives sh sx msg hb (128 * k + 32) false
        (by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) h128)
        (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) hht)
        (.cons ?_ (.cons (addN (mulN (lit _ _ 128) (Value.name rfl)) (lit _ _ 32)) (.cons (lit _ _ 0) .nil)))
      have h1 : (((msg.drop (k * 131072)).take 131072).drop 32768).take 32768 = (msg.drop (1024 * (128 * k + 32))).take 32768 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show k * 131072 + 32768 = 1024 * (128 * k + 32) by omega]
      rw [← h1]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 32768) (lit _ _ 65536) (by omega) (by rw [hlen]; omega) (by omega)
  · intro k hle _ _ actual
    apply (Value.call (by decide) (by decide) sx.h_block128_r64 (by rfl) actual _).mpr
    have hlen : ((msg.drop (k * 131072)).take 131072).length = 131072 := by
      rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
    have h128 : 1024 * (128 * k) + 131072 ≤ msg.length := by
      rw [← Nat.mul_assoc, show 1024 * 128 = 131072 from rfl, Nat.mul_comm 131072 k, ← Nat.succ_mul]; exact hle
    have hht : 128 * k + 128 ≤ 2 ^ 64 := by
      have : 1024 * (128 * k + 128) ≤ msg.length := by rw [Nat.mul_add]; exact h128
      omega
    rw [serial_split_const_x86 msg (131072 * k + 65536) 5 65536 32768 rfl rfl,
        show 131072 * k + 65536 = 1024 * (128 * k + 64) by omega,
        show 1024 * (128 * k + 64) + 32768 = 1024 * (128 * k + 96) by omega]
    refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
    · refine group32_gives sh sx msg hb (128 * k + 64) false
        (by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) h128)
        (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) hht)
        (.cons ?_ (.cons (addN (mulN (lit _ _ 128) (Value.name rfl)) (lit _ _ 64)) (.cons (lit _ _ 0) .nil)))
      have h0 : (((msg.drop (k * 131072)).take 131072).drop 65536).take 32768 = (msg.drop (1024 * (128 * k + 64))).take 32768 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show k * 131072 + 65536 = 1024 * (128 * k + 64) by omega]
      rw [← h0]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 65536) (lit _ _ 98304) (by omega) (by rw [hlen]; omega) (by omega)
    · refine group32_gives sh sx msg hb (128 * k + 96) false
        (by rw [Nat.mul_add, Nat.add_assoc]; exact h128)
        (by rw [Nat.add_assoc]; exact hht)
        (.cons ?_ (.cons (addN (mulN (lit _ _ 128) (Value.name rfl)) (lit _ _ 96)) (.cons (lit _ _ 0) .nil)))
      have h1 : (((msg.drop (k * 131072)).take 131072).drop 98304).take 32768 = (msg.drop (1024 * (128 * k + 96))).take 32768 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show k * 131072 + 98304 = 1024 * (128 * k + 96) by omega]
      rw [← h1]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 98304) (lit _ _ 131072) (by omega) (by rw [hlen]; omega) (by omega)
  · intro k tailLen root htot htl _ _ actual
    apply (Value.call (by decide) (by decide) sx.h_tail_cv_spec (by rfl) actual _).mpr
    have hlen : ((msg.drop (131072 * k)).take tailLen).length = tailLen := by
      rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
    have hmul : 131072 * k = 1024 * (128 * k) := by omega
    have hlv : Num ds (d_tail_cv_spec.params.zip
        [bytesVal ((msg.drop (131072 * k)).take tailLen), .int (128 * k), .int (rootFlag root)])
        (.call "len" (.cons (.name "buf") .nil)) tailLen := by
      have h := lenBytes (Value.name (defs := ds) (env := d_tail_cv_spec.params.zip
        [bytesVal ((msg.drop (131072 * k)).take tailLen), .int (128 * k), .int (rootFlag root)]) (x := "buf") rfl)
      rwa [hlen] at h
    by_cases h1024 : tailLen ≤ 1024
    · refine ifLeTrue hlv (lit _ _ 1024) h1024 ?_
      rw [serial_small _ _ _ _ h1024]
      have hlf : Gives ds "leaf_at"
          [bytesVal ((msg.drop (1024 * (128 * k))).take tailLen), .int 0, .int tailLen,
           .int (128 * k), .int (rootFlag root)]
          (cvVal ((operations msg).leaf (1024 * (128 * k) + 0) tailLen root)) :=
        leaf_at_gives sh msg hb (128 * k) tailLen 0 tailLen root h1024 (by omega) (by omega) (by omega)
      rw [Nat.add_zero, ← hmul] at hlf
      exact hlf (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons hlv (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
    · refine ifLeFalse hlv (lit _ _ 1024) h1024 ?_
      have htr : Gives ds "wide_tree_at"
          [bytesVal ((msg.drop (1024 * (128 * k))).take tailLen), .int 0, .int tailLen,
           .int ((1024 * 2 ^ 7 - 1 : Nat) : Int), .int (128 * k), .int (rootFlag root)]
          (cvVal (serial (operations msg) (1024 * (128 * k) + 0) tailLen root)) :=
        wide_tree_at_gives sh sx msg hb (128 * k) tailLen (by omega) hmsg 7 0 tailLen root
          rfl (by omega) (by omega) (by omega)
      rw [Nat.add_zero, ← hmul] at htr
      exact htr (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons hlv
        (.cons (show Num ds _ (.num 131071) (1024 * 2 ^ 7 - 1) from lit _ _ 131071)
          (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))

theorem outExpr_gives {ds : List Def} (sh : CommonShape ds) (sx : X86Shape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hmsg : msg.length < 2 ^ 64) :
    Value ds [("stdin", bytesVal msg)] outExpr (bytesVal (b3stdinOutput msg)) :=
  FastB3Common.outExpr_gives sh msg hb hmsg (sideAndTail_x86 sh sx msg hb hmsg)

end FastB3X86
