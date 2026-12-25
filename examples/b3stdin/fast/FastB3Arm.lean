import FastB3Common

/-!
Bridge proofs for all 17 AArch64 4-way parallel NEON definitions (`m3__lane4` .. `tail_cv_spec`)
in `carol_b3stdin_fast_arm64.acc`, discharging `FastB3Common.SideAndTail` and proving
`FastB3Arm.outExpr_gives`: for EVERY finite input `msg` (`msg.length < 2^64`),
`hex64_nl(bytes_of(b3_hash(stdin)))` equals `FastBlakeModel.b3stdinOutput msg`.
-/

namespace FastB3Arm
open Ode FastBlakeModel FastB3Eval FastB3CommonDefs FastB3ArmDefs FastB3Common

/-! ## 1. 4-Way Parallel NEON Compression (`m3__lane4` .. `m3__leaves4_flat`) -/

private theorem lane4_on {ds : List Def} {env : List (String × Val)} {a : SExpr}
    {count i j : Nat} {ws : Nat → List Nat}
    (xs : Value ds env a (grid 4 count ws))
    (hi : i < 4) (hj : j < count) (hi_val : Num ds env (.name "i") i) :
    Value ds env (if j = 0 then .index a (.name "i") else .index a (.bin "+" (.name "i") (.num ((4 * j : Nat) : Int))))
      (.word ((ws i).getD j 0)) := by
  split
  · next hz => subst hz; exact gridAt xs hi_val hi hj (by omega)
  · exact gridAt xs (addN hi_val (lit _ _ (4 * j))) hi hj (by omega)

theorem m3__lane4_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl i : Nat) (hi : i < 4) :
    Gives ds "m3__lane4" [cvsW 4 hs, blocksW 4 ms, controlsW 4 ts n fl, .int i]
      (cvVal (compress (hs i) (ms i) (ts i) n fl).first) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_m3__lane4 (by rfl) actual _).mpr
  have hx : ∀ j : Nat, j < 8 →
      Value ds (d_m3__lane4.params.zip [cvsW 4 hs, blocksW 4 ms, controlsW 4 ts n fl, .int i])
        (if j = 0 then .index (.name "cv") (.name "i")
         else .index (.name "cv") (.bin "+" (.name "i") (.num ((4 * j : Nat) : Int))))
        (.word ((hs i).words.getD j 0)) := fun j hj =>
    lane4_on (ws := fun k => (hs k).words) (Value.name (x := "cv") rfl) hi hj (Value.name (x := "i") rfl)
  have hm_ctl : ∀ j : Nat, j < 4 →
      Value ds (d_m3__lane4.params.zip [cvsW 4 hs, blocksW 4 ms, controlsW 4 ts n fl, .int i])
        (if j = 0 then .index (.name "meta") (.name "i")
         else .index (.name "meta") (.bin "+" (.name "i") (.num ((4 * j : Nat) : Int))))
        (.word (([(word (ts i)).val, (word (ts i / 2 ^ 32)).val, (word n).val, (word fl).val]).getD j 0)) :=
    fun j hj => lane4_on (ws := fun k => [(word (ts k)).val, (word (ts k / 2 ^ 32)).val, (word n).val, (word fl).val])
      (Value.name (x := "meta") rfl) hi hj (Value.name (x := "i") rfl)
  have hs0 : Value ds (d_m3__lane4.params.zip [cvsW 4 hs, blocksW 4 ms, controlsW 4 ts n fl, .int i])
      (.list (.cons (.index (.name "cv") (.name "i"))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 4)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 8)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 12)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 16)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 20)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 24)))
        (.cons (.index (.name "cv") (.bin "+" (.name "i") (.num 28)))
        (.cons (.call "word" (.cons (.num 1779033703) .nil))
        (.cons (.call "word" (.cons (.num 3144134277) .nil))
        (.cons (.call "word" (.cons (.num 1013904242) .nil))
        (.cons (.call "word" (.cons (.num 2773480762) .nil))
        (.cons (.index (.name "meta") (.name "i"))
        (.cons (.index (.name "meta") (.bin "+" (.name "i") (.num 4)))
        (.cons (.index (.name "meta") (.bin "+" (.name "i") (.num 8)))
        (.cons (.index (.name "meta") (.bin "+" (.name "i") (.num 12))) .nil)))))))))))))))))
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
      d_m3__lane4.params.zip [cvsW 4 hs, blocksW 4 ms, controlsW 4 ts n fl, .int i])
      (.each (.index (.name "msg") (.bin "+" (.bin "*" (.num 4) (.name "j")) (.name "i"))) "j" (.num 0) (.num 16))
      (blockVal (ms i)) := by
    have htab : blockVal (ms i) = tab 16 (fun j => .word ((ms i).words.getD j 0)) :=
      wordsTab (n := 16) (by rfl)
    rw [htab]
    apply buildTable; intro j hj
    exact gridAt (W := 4) (count := 16) (ws := fun k => (ms k).words) (i := i) (j := j)
      (Value.name (x := "msg") rfl) (addN (mulN (lit _ _ 4) (Value.name (x := "j") rfl)) (Value.name (x := "i") rfl)) hi hj rfl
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

theorem m3__group4_block_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (hs : Nat → CV) (ms : Nat → Block) (ts : Nat → Nat) (n fl : Nat) :
    Gives ds "m3__group4_block" [cvsW 4 hs, blocksW 4 ms, controlsW 4 ts n fl]
      (cvsW 4 (fun i => (compress (hs i) (ms i) (ts i) n fl).first)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_m3__group4_block (by rfl) actual _).mpr
  refine bindVal (v := tab 4 (fun i => cvVal (compress (hs i) (ms i) (ts i) n fl).first)) ?_ ?_
  · apply buildTable; intro i hi
    exact m3__lane4_gives sh sa hs ms ts n fl i hi
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
  · unfold cvsW grid
    apply buildTable; intro k hk
    have hk32 : k < 32 := hk
    have hk4 : k % 4 < 4 := Nat.mod_lt k (by decide)
    exact selectWord (useTable (n := 4) (f := fun i => cvVal (compress (hs i) (ms i) (ts i) n fl).first)
        (i := k % 4) (Value.name (x := "hs") rfl) (remN (Value.name (x := "k") rfl) (lit _ _ 4) (by decide)) hk4)
      (divN (Value.name (x := "k") rfl) (lit _ _ 4) (by decide)) (by
        rcases (compress (hs (k % 4)) (ms (k % 4)) (ts (k % 4)) n fl).first with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
        simp [CV.words, Quad.words]; omega)

theorem m3__cols4_gives {ds : List Def} (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (off : Nat) (hoff : off + 3136 ≤ msg.length) :
    Gives ds "m3__cols4" [bytesVal ((msg.drop off).take 3136)]
      (blocksW 4 (fun i => block msg (off + 1024 * i) 64)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_m3__cols4 (by rfl) actual _).mpr
  have hlen : ((msg.drop off).take 3136).length = 3136 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  refine bindVal (wordsCall (Value.name rfl) (by rw [hlen]) (slice_lt256 hb off 3136)) ?_
  unfold blocksW grid
  apply buildTable; intro k hk
  have hk64 : k < 64 := hk
  have hidx_lt : 256 * (k % 4) + k / 4 < (wordsOfList ((msg.drop off).take 3136)).length := by
    simp [wordsOfList, hlen]; omega
  have hword_eq : (block msg (off + 1024 * (k % 4)) 64).words.getD (k / 4) 0 =
      (wordsOfList ((msg.drop off).take 3136)).getD (256 * (k % 4) + k / 4) 0 := by
    have hw : (block msg (off + 1024 * (k % 4)) 64).words.getD (k / 4) 0 =
        (little (byteAt msg (off + 1024 * (k % 4)) 64) (k / 4)).val := by
      have hj : k / 4 < 16 := by omega
      match hk4 : k / 4 with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => rfl
      | _ + 16 => omega
    rw [hw]
    have hidx : 256 * (k % 4) + k / 4 < 784 := by omega
    simp only [wordsOfList, hlen, show 3136 / 4 = 784 by decide, List.getD,
      List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
    congr 1; unfold little; dsimp only
    have hbyte : ∀ r, r < 4 →
        byteAt msg (off + 1024 * (k % 4)) 64 (4 * (k / 4) + r) =
          ((msg.drop off).take 3136)[4 * (256 * (k % 4) + k / 4) + r]?.getD 0 := by
      intro r hr
      have h1 : 4 * (256 * (k % 4) + k / 4) + r < 3136 := by omega
      have h2 : 4 * (k / 4) + r < 64 := by omega
      have h3 : off + (4 * (256 * (k % 4) + k / 4) + r) = off + 1024 * (k % 4) + (4 * (k / 4) + r) := by omega
      simp [byteAt, h1, h2, List.getElem?_drop, h3]
    have h0 : byteAt msg (off + 1024 * (k % 4)) 64 (4 * (k / 4)) =
        ((msg.drop off).take 3136)[4 * (256 * (k % 4) + k / 4)]?.getD 0 := by simpa using hbyte 0 (by decide)
    rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
  rw [hword_eq]
  exact selectWord (Value.name rfl)
    (addN (mulN (lit _ _ 256) (remN (Value.name rfl) (lit _ _ 4) (by decide)))
          (divN (Value.name rfl) (lit _ _ 4) (by decide))) hidx_lt

private def ctTab4 (first : Nat) : Val :=
  tab 8 (fun k => .word (if k < 4 then (word (first + k)).val else (word ((first + (k - 4)) / 2 ^ 32)).val))

theorem m3__step4_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hs : Nat → CV) (off first flag : Nat)
    (hoff : off + 3136 ≤ msg.length) :
    Gives ds "m3__step4" [cvsW 4 hs, bytesVal ((msg.drop off).take 3136), ctTab4 first, .int flag]
      (cvsW 4 (fun i => (compress (hs i) (block msg (off + 1024 * i) 64) (first + i) 64 flag).first)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_m3__step4 (by rfl) actual _).mpr
  refine bindVal (v := controlsW 4 (fun i => first + i) 64 flag) ?_ ?_
  · unfold controlsW grid
    apply buildTable; intro i hi
    have hi16 : i < 16 := hi
    by_cases h8 : i < 8
    · refine ifLtTrue (Value.name rfl) (lit _ _ 8) h8 ?_
      have heq : ([(word (first + i % 4)).val, (word ((first + i % 4) / 2 ^ 32)).val,
          (word 64).val, (word flag).val]).getD (i / 4) 0 =
          (if i < 4 then (word (first + i)).val else (word ((first + (i - 4)) / 2 ^ 32)).val) := by
        by_cases h4 : i < 4
        · have hd : i / 4 = 0 := by omega
          have hm : i % 4 = i := by omega
          simp [h4, hd, hm]
        · have hd : i / 4 = 1 := by omega
          have hm : i % 4 = i - 4 := by omega
          simp [h4, hd, hm]
      rw [heq]
      exact useTable (n := 8) (i := i)
        (f := fun k => .word (if k < 4 then (word (first + k)).val else (word ((first + (k - 4)) / 2 ^ 32)).val))
        (Value.name (x := "ct") rfl) (Value.name (x := "i") rfl) h8
    · refine ifLtFalse (Value.name rfl) (lit _ _ 8) h8 ?_
      by_cases h12 : i < 12
      · refine ifLtTrue (Value.name rfl) (lit _ _ 12) h12 ?_
        have hd : i / 4 = 2 := by omega
        have hval : ([(word (first + i % 4)).val, (word ((first + i % 4) / 2 ^ 32)).val,
            (word 64).val, (word flag).val]).getD (i / 4) 0 = 64 % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]
        exact wordCall (lit _ _ 64)
      · refine ifLtFalse (Value.name rfl) (lit _ _ 12) h12 ?_
        have hd : i / 4 = 3 := by omega
        have hval : ([(word (first + i % 4)).val, (word ((first + i % 4) / 2 ^ 32)).val,
            (word 64).val, (word flag).val]).getD (i / 4) 0 = flag % 2 ^ 32 := by rw [hd]; rfl
        rw [hval]
        exact wordCall (Value.name rfl)
  · exact m3__group4_block_gives sh sa hs (fun i => block msg (off + 1024 * i) 64) (fun i => first + i) 64 flag
      (.cons (Value.name rfl) (.cons (m3__cols4_gives sa msg hb off hoff (.cons (Value.name rfl) .nil))
        (.cons (Value.name rfl) .nil)))

theorem m3__four_blocks_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hs : Nat → CV) (off first fl0 fl3 : Nat)
    (hoff : off + 3328 ≤ msg.length) :
    let h1 := fun i => (compress (hs i) (block msg (off + 1024 * i) 64) (first + i) 64 fl0).first
    let h2 := fun i => (compress (h1 i) (block msg (off + 64 + 1024 * i) 64) (first + i) 64 0).first
    let h3 := fun i => (compress (h2 i) (block msg (off + 128 + 1024 * i) 64) (first + i) 64 0).first
    let h4 := fun i => (compress (h3 i) (block msg (off + 192 + 1024 * i) 64) (first + i) 64 fl3).first
    Gives ds "m3__four_blocks" [cvsW 4 hs, bytesVal ((msg.drop off).take 3328), ctTab4 first, .int fl0, .int fl3]
      (cvsW 4 h4) := by
  intro h1 h2 h3 h4 _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_m3__four_blocks (by rfl) actual _).mpr
  have hlen : ((msg.drop off).take 3328).length = 3328 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hsub : ∀ d, d + 3136 ≤ 3328 →
      (((msg.drop off).take 3328).drop d).take 3136 = (msg.drop (off + d)).take 3136 := by
    intro d hd
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  refine bindVal (v := cvsW 4 h1) ?_ ?_
  · refine m3__step4_gives sh sa msg hb hs off first fl0 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
    have := hsub 0 (by decide); rw [Nat.add_zero] at this; rw [← this]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3136) (by decide) (by rw [hlen]; decide) rfl
  refine bindVal (v := cvsW 4 h2) ?_ ?_
  · refine m3__step4_gives sh sa msg hb h1 (off + 64) first 0 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil))))
    rw [← hsub 64 (by decide)]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 64) (lit _ _ 3200) (by decide) (by rw [hlen]; decide) rfl
  refine bindVal (v := cvsW 4 h3) ?_ ?_
  · refine m3__step4_gives sh sa msg hb h2 (off + 128) first 0 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil))))
    rw [← hsub 128 (by decide)]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 128) (lit _ _ 3264) (by decide) (by rw [hlen]; decide) rfl
  · refine m3__step4_gives sh sa msg hb h3 (off + 192) first fl3 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
    rw [← hsub 192 (by decide)]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 192) (lit _ _ 3328) (by decide) (by rw [hlen]; decide) rfl

theorem m3__leaves4_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat)
    (hoff : 1024 * first + 4096 ≤ msg.length) (ht : first + 4 ≤ 2 ^ 64) :
    Gives ds "m3__leaves4" [bytesVal ((msg.drop (1024 * first)).take 4096), .int first]
      (cvsW 4 (fun i => (operations msg).leaf (1024 * first + 1024 * i) 1024 false)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_m3__leaves4 (by rfl) actual _).mpr
  have hlen : ((msg.drop (1024 * first)).take 4096).length = 4096 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  have hsub : ∀ d, d + 3328 ≤ 4096 →
      (((msg.drop (1024 * first)).take 4096).drop d).take 3328 = (msg.drop (1024 * first + d)).take 3328 := by
    intro d hd
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  refine bindVal (v := cvsW 4 (fun _ => iv)) ?_ ?_
  · unfold cvsW grid
    apply buildTable; intro k hk
    have hk32 : k < 32 := hk
    exact selectWord (Value.name rfl) (divN (Value.name rfl) (lit _ _ 4) (by decide))
      (by simp [iv, CV.words, Quad.words]; omega)
  refine bindVal (v := tab 4 (fun k => .counter (first + k))) ?_ ?_
  · apply buildTable; intro k hk
    have hk4 : k < 4 := hk
    exact counterNat (addN (Value.name rfl) (Value.name rfl)) (by omega)
  refine bindVal (v := ctTab4 first) ?_ ?_
  · unfold ctTab4
    apply buildTable; intro k hk
    have hk8 : k < 8 := hk
    by_cases h4 : k < 4
    · refine ifLtTrue (Value.name rfl) (lit _ _ 4) h4 ?_
      simp only [h4, ↓reduceIte, word]
      exact loCall (useTable (n := 4) (f := fun j => .counter (first + j)) (i := k)
        (Value.name (x := "ctrs") rfl) (Value.name (x := "k") rfl) h4)
    · refine ifLtFalse (Value.name rfl) (lit _ _ 4) h4 ?_
      simp only [h4, ↓reduceIte, word]
      have hlt : (first + (k - 4)) / 2 ^ 32 < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      exact hiCall (useTable (n := 4) (f := fun j => .counter (first + j)) (i := k - 4)
        (Value.name (x := "ctrs") rfl) (subN (Value.name (x := "k") rfl) (lit _ _ 4) (by omega)) (by omega))
  let p (j : Nat) (i : Nat) : CV := prior (operations msg) (1024 * first + 1024 * i) j
  have hpStep : ∀ j b i, b = 64 * j →
      (compress (p j i) (block msg (1024 * first + b + 1024 * i) 64) (first + i) 64
        (if j = 0 then 1 else 0)).first = p (j + 1) i := by
    intro j b i hb
    have hdiv : (1024 * first + 1024 * i) / 1024 = first + i := by omega
    have hpos : 1024 * first + b + 1024 * i = 1024 * first + 1024 * i + 64 * j := by omega
    change (operations msg).block (p j i) (1024 * first + b + 1024 * i) 64 (first + i) (if j = 0 then 1 else 0) = _
    rw [hpos, ← hdiv]; rfl
  have hfn1 : (fun i =>
      let h1 := (compress iv (block msg (1024 * first + 1024 * i) 64) (first + i) 64 1).first
      let h2 := (compress h1 (block msg (1024 * first + 64 + 1024 * i) 64) (first + i) 64 0).first
      let h3 := (compress h2 (block msg (1024 * first + 128 + 1024 * i) 64) (first + i) 64 0).first
      (compress h3 (block msg (1024 * first + 192 + 1024 * i) 64) (first + i) 64 0).first) = p 4 := by
    funext i
    have h0 : (compress iv (block msg (1024 * first + 1024 * i) 64) (first + i) 64 1).first = p 1 i := by
      have := hpStep 0 0 i rfl
      simpa only [p, prior, operations, Nat.add_zero, ↓reduceIte] using this
    have h1 := hpStep 1 64 i rfl
    have h2 := hpStep 2 128 i rfl
    have h3 := hpStep 3 192 i rfl
    simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
               show (3 : Nat) ≠ 0 by decide, ↓reduceIte] at h1 h2 h3
    dsimp only; rw [h0, h1, h2, h3]
  refine bindVal (v := cvsW 4 (p 4)) ?_ ?_
  · rw [← congrArg (cvsW 4) hfn1]
    refine m3__four_blocks_gives sh sa msg hb (fun _ => iv) (1024 * first) first 1 0 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 1) (.cons (lit _ _ 0) .nil)))))
    have := hsub 0 (by omega); rw [Nat.add_zero] at this; rw [← this]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 3328) (by omega) (by rw [hlen]; omega) (by omega)
  have hfn2 : (fun i =>
      let h1 := (compress (p 4 i) (block msg (1024 * first + 256 + 1024 * i) 64) (first + i) 64 0).first
      let h2 := (compress h1 (block msg (1024 * first + 256 + 64 + 1024 * i) 64) (first + i) 64 0).first
      let h3 := (compress h2 (block msg (1024 * first + 256 + 128 + 1024 * i) 64) (first + i) 64 0).first
      (compress h3 (block msg (1024 * first + 256 + 192 + 1024 * i) 64) (first + i) 64 0).first) = p 8 := by
    funext i
    have h0 := hpStep 4 256 i rfl
    have h1 := hpStep 5 320 i rfl
    have h2 := hpStep 6 384 i rfl
    have h3 := hpStep 7 448 i rfl
    dsimp only
    rw [show 1024 * first + 256 + 64 + 1024 * i = 1024 * first + 320 + 1024 * i by omega,
        show 1024 * first + 256 + 128 + 1024 * i = 1024 * first + 384 + 1024 * i by omega,
        show 1024 * first + 256 + 192 + 1024 * i = 1024 * first + 448 + 1024 * i by omega]
    simp only [show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide,
               show (6 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 0 by decide, ↓reduceIte] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  refine bindVal (v := cvsW 4 (p 8)) ?_ ?_
  · rw [← congrArg (cvsW 4) hfn2]
    refine m3__four_blocks_gives sh sa msg hb (p 4) (1024 * first + 256) first 0 0 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 0) .nil)))))
    rw [← hsub 256 (by omega)]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 256) (lit _ _ 3584) (by omega) (by rw [hlen]; omega) (by omega)
  have hfn3 : (fun i =>
      let h1 := (compress (p 8 i) (block msg (1024 * first + 512 + 1024 * i) 64) (first + i) 64 0).first
      let h2 := (compress h1 (block msg (1024 * first + 512 + 64 + 1024 * i) 64) (first + i) 64 0).first
      let h3 := (compress h2 (block msg (1024 * first + 512 + 128 + 1024 * i) 64) (first + i) 64 0).first
      (compress h3 (block msg (1024 * first + 512 + 192 + 1024 * i) 64) (first + i) 64 0).first) = p 12 := by
    funext i
    have h0 := hpStep 8 512 i rfl
    have h1 := hpStep 9 576 i rfl
    have h2 := hpStep 10 640 i rfl
    have h3 := hpStep 11 704 i rfl
    dsimp only
    rw [show 1024 * first + 512 + 64 + 1024 * i = 1024 * first + 576 + 1024 * i by omega,
        show 1024 * first + 512 + 128 + 1024 * i = 1024 * first + 640 + 1024 * i by omega,
        show 1024 * first + 512 + 192 + 1024 * i = 1024 * first + 704 + 1024 * i by omega]
    simp only [show (8 : Nat) ≠ 0 by decide, show (9 : Nat) ≠ 0 by decide,
               show (10 : Nat) ≠ 0 by decide, show (11 : Nat) ≠ 0 by decide, ↓reduceIte] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  refine bindVal (v := cvsW 4 (p 12)) ?_ ?_
  · rw [← congrArg (cvsW 4) hfn3]
    refine m3__four_blocks_gives sh sa msg hb (p 8) (1024 * first + 512) first 0 0 (by omega)
      (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 0) .nil)))))
    rw [← hsub 512 (by omega)]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 512) (lit _ _ 3840) (by omega) (by rw [hlen]; omega) (by omega)
  have hfn4 : (fun i =>
      let h1 := (compress (p 12 i) (block msg (1024 * first + 768 + 1024 * i) 64) (first + i) 64 0).first
      let h2 := (compress h1 (block msg (1024 * first + 768 + 64 + 1024 * i) 64) (first + i) 64 0).first
      let h3 := (compress h2 (block msg (1024 * first + 768 + 128 + 1024 * i) 64) (first + i) 64 0).first
      (compress h3 (block msg (1024 * first + 768 + 192 + 1024 * i) 64) (first + i) 64 2).first) =
      (fun i => (operations msg).leaf (1024 * first + 1024 * i) 1024 false) := by
    funext i
    have h0 := hpStep 12 768 i rfl
    have h1 := hpStep 13 832 i rfl
    have h2 := hpStep 14 896 i rfl
    have hdiv : (1024 * first + 1024 * i) / 1024 = first + i := by omega
    dsimp only
    rw [show 1024 * first + 768 + 64 + 1024 * i = 1024 * first + 832 + 1024 * i by omega,
        show 1024 * first + 768 + 128 + 1024 * i = 1024 * first + 896 + 1024 * i by omega,
        show 1024 * first + 768 + 192 + 1024 * i = 1024 * first + 1024 * i + 960 by omega]
    simp only [show (12 : Nat) ≠ 0 by decide, show (13 : Nat) ≠ 0 by decide,
               show (14 : Nat) ≠ 0 by decide, ↓reduceIte] at h0 h1 h2
    rw [h0, h1, h2]
    change (operations msg).block (p 15 i) (1024 * first + 1024 * i + 960) 64 (first + i) 2 = _
    rw [← hdiv]; rfl
  rw [← congrArg (cvsW 4) hfn4]
  refine m3__four_blocks_gives sh sa msg hb (p 12) (1024 * first + 768) first 0 2 (by omega)
    (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 2) .nil)))))
  rw [← hsub 768 (by omega)]
  exact sliceBytesLen (Value.name rfl) (lit _ _ 768) (lit _ _ 4096) (by omega) (by rw [hlen]; omega) (by omega)

/-! ## 2. 4-Way Parallel Reduction (`group4` .. `arm_tree_at`, `block128_{l,r}64`, `tail_cv_spec`) -/

theorem group4_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat) (root : Bool)
    (hoff : 1024 * first + 4096 ≤ msg.length) (ht : first + 4 ≤ 2 ^ 64) :
    Gives ds "group4" [bytesVal ((msg.drop (1024 * first)).take 4096), .int first, .int (rootFlag root)]
      (cvVal (serial (operations msg) (1024 * first) 4096 root)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_group4 (by rfl) actual _).mpr
  let leafFn := fun i => (operations msg).leaf (1024 * first + 1024 * i) 1024 false
  let flatTab := tab 32 (fun k => .word ((leafFn (k / 8)).words.getD (k % 8) 0))
  have hflat : Gives ds "m3__leaves4_flat" [bytesVal ((msg.drop (1024 * first)).take 4096), .int first] flatTab := by
    intro _ _ actF
    apply (Value.call (by decide) (by decide) sa.h_m3__leaves4_flat (by rfl) actF _).mpr
    apply (Value.call (by decide) (by decide) sa.h_m3__untranspose4 (by rfl)
      (.cons (m3__leaves4_gives sh sa msg hb first hoff ht (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) .nil) _).mpr
    unfold flatTab
    apply buildTable; intro k hk
    have hk32 : k < 32 := hk
    exact gridAt (W := 4) (count := 8) (ws := fun i => (leafFn i).words) (i := k / 8) (j := k % 8)
      (Value.name (x := "cv") rfl)
      (addN (mulN (lit _ _ 4) (remN (Value.name (x := "k") rfl) (lit _ _ 8) (by decide)))
            (divN (Value.name (x := "k") rfl) (lit _ _ 8) (by decide))) (by omega) (by omega) rfl
  apply (Value.call (by decide) (by decide) sa.h_merge4_leaves (by rfl)
    (.cons (hflat (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) (.cons (Value.name rfl) .nil)) _).mpr
  have hcx : ∀ env, env.lookup "ls" = some flatTab → ∀ idx : Nat, idx < 4 →
      Value ds env (if idx = 0 then .each (.index (.name "ls") (.name "i")) "i" (.num 0) (.num 8)
        else .each (.index (.name "ls") (.bin "+" (.num ((8 * idx : Nat) : Int)) (.name "i"))) "i" (.num 0) (.num 8))
        (cvVal (leafFn idx)) := by
    intro env hls idx hidx
    rw [cvVal, wordsTab (n := 8) (by rfl)]
    split
    · next hz =>
      subst hz
      apply buildTable; intro i hi
      have hi8 : i < 8 := hi
      have hlu : (("i", Val.int i) :: env).lookup "ls" = some flatTab := by
        change List.lookup "ls" env = some flatTab; exact hls
      have hu := useTable (Value.name (defs := ds) hlu) (Value.name (x := "i") rfl) (by omega)
      have h1 : i / 8 = 0 := by omega
      have h2 : i % 8 = i := by omega
      rwa [h1, h2] at hu
    · apply buildTable; intro i hi
      have hi8 : i < 8 := hi
      have hlu : (("i", Val.int i) :: env).lookup "ls" = some flatTab := by
        change List.lookup "ls" env = some flatTab; exact hls
      have hu := useTable (Value.name (defs := ds) hlu) (addN (lit _ _ (8 * idx)) (Value.name (x := "i") rfl)) (by omega)
      have h1 : (8 * idx + i) / 8 = idx := by omega
      have h2 : (8 * idx + i) % 8 = i := by omega
      rwa [h1, h2] at hu
  refine bindVal (hcx _ rfl 0 (by decide)) ?_
  refine bindVal (hcx _ rfl 1 (by decide)) ?_
  refine bindVal (hcx _ rfl 2 (by decide)) ?_
  refine bindVal (hcx _ rfl 3 (by decide)) ?_
  have hser : serial (operations msg) (1024 * first) 4096 root =
      (compress iv (parentBlock
        (compress iv (parentBlock (leafFn 0) (leafFn 1)) 0 64 4).first
        (compress iv (parentBlock (leafFn 2) (leafFn 3)) 0 64 4).first)
        0 64 (rootFlag root + 4)).first := by
    have h4 : (4096 : Nat) = 1024 * 2 ^ 2 := rfl
    have h2 : (2048 : Nat) = 1024 * 2 ^ 1 := rfl
    rw [h4, serial_pow2, show 1024 * 2 ^ 1 = 2048 from rfl]
    rw [h2, serial_pow2, serial_pow2]
    simp only [Nat.pow_zero, Nat.mul_one]
    rw [serial_small _ _ 1024 false (Nat.le_refl _), serial_small _ _ 1024 false (Nat.le_refl _),
        serial_small _ _ 1024 false (Nat.le_refl _), serial_small _ _ 1024 false (Nat.le_refl _)]
    simp only [Ops.parent, rootFlag, operations, leafFn, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
      show 1024 * first + 1024 * 2 ^ 1 = 1024 * first + 1024 * 2 by omega,
      show 1024 * first + 1024 * 2 + 1024 = 1024 * first + 1024 * 3 by omega]
    rfl
  rw [hser]
  exact parent_value_gives sh _ _ (rootFlag root + 4) (by cases root <;> decide)
    (.cons (parent_value_gives sh (leafFn 0) (leafFn 1) 4 (by decide)
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil))))
    (.cons (parent_value_gives sh (leafFn 2) (leafFn 3) 4 (by decide)
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil))))
    (.cons (addN (Value.name rfl) (lit _ _ 4)) .nil)))

private theorem ops_merge (msg : List Nat) (l r : CV) (fl : Nat) :
    (operations msg).merge l r fl = (compress iv (parentBlock l r) 0 64 fl).first := rfl

private theorem serial_split_const (msg : List Nat) (pos p n h : Nat)
    (hn : n = 1024 * 2 ^ (p + 1)) (hh : h = 1024 * 2 ^ p) :
    serial (operations msg) pos n false =
      (compress iv (parentBlock (serial (operations msg) pos h false)
                                (serial (operations msg) (pos + h) h false)) 0 64 4).first := by
  rw [hn, serial_pow2, hh]; rfl

theorem group8_arm_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat)
    (hoff : 1024 * first + 8192 ≤ msg.length) (ht : first + 8 ≤ 2 ^ 64) :
    Gives ds "group8_arm" [bytesVal ((msg.drop (1024 * first)).take 8192), .int first]
      (cvVal (serial (operations msg) (1024 * first) 8192 false)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_group8_arm (by rfl) actual _).mpr
  have hlen : ((msg.drop (1024 * first)).take 8192).length = 8192 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  rw [serial_split_const msg (1024 * first) 2 8192 4096 rfl rfl,
      show 1024 * first + 4096 = 1024 * (first + 4) by omega]
  refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
  · refine group4_gives sh sa msg hb first false (by omega) (by omega) (.cons ?_ (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil)))
    have h0 : (((msg.drop (1024 * first)).take 8192).drop 0).take 4096 = (msg.drop (1024 * first)).take 4096 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 4096) (by omega) (by rw [hlen]; omega) (by omega)
  · refine group4_gives sh sa msg hb (first + 4) false
      (by rw [Nat.mul_add, Nat.add_assoc]; exact hoff)
      (by rw [Nat.add_assoc]; exact ht)
      (.cons ?_ (.cons (addN (Value.name rfl) (lit _ _ 4)) (.cons (lit _ _ 0) .nil)))
    have h1 : (((msg.drop (1024 * first)).take 8192).drop 4096).take 4096 = (msg.drop (1024 * (first + 4))).take 4096 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show 1024 * first + 4096 = 1024 * (first + 4) by omega]
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 4096) (lit _ _ 8192) (by omega) (by rw [hlen]; omega) (by omega)

theorem group16_arm_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat)
    (hoff : 1024 * first + 16384 ≤ msg.length) (ht : first + 16 ≤ 2 ^ 64) :
    Gives ds "group16_arm" [bytesVal ((msg.drop (1024 * first)).take 16384), .int first]
      (cvVal (serial (operations msg) (1024 * first) 16384 false)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_group16_arm (by rfl) actual _).mpr
  have hlen : ((msg.drop (1024 * first)).take 16384).length = 16384 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  rw [serial_split_const msg (1024 * first) 3 16384 8192 rfl rfl,
      show 1024 * first + 8192 = 1024 * (first + 8) by omega]
  refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
  · refine group8_arm_gives sh sa msg hb first (by omega) (by omega) (.cons ?_ (.cons (Value.name rfl) .nil))
    have h0 : (((msg.drop (1024 * first)).take 16384).drop 0).take 8192 = (msg.drop (1024 * first)).take 8192 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 8192) (by omega) (by rw [hlen]; omega) (by omega)
  · refine group8_arm_gives sh sa msg hb (first + 8)
      (by rw [Nat.mul_add, Nat.add_assoc]; exact hoff)
      (by rw [Nat.add_assoc]; exact ht)
      (.cons ?_ (.cons (addN (Value.name rfl) (lit _ _ 8)) .nil))
    have h1 : (((msg.drop (1024 * first)).take 16384).drop 8192).take 8192 = (msg.drop (1024 * (first + 8))).take 8192 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show 1024 * first + 8192 = 1024 * (first + 8) by omega]
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 8192) (lit _ _ 16384) (by omega) (by rw [hlen]; omega) (by omega)

theorem group32_arm_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (first : Nat)
    (hoff : 1024 * first + 32768 ≤ msg.length) (ht : first + 32 ≤ 2 ^ 64) :
    Gives ds "group32_arm" [bytesVal ((msg.drop (1024 * first)).take 32768), .int first]
      (cvVal (serial (operations msg) (1024 * first) 32768 false)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sa.h_group32_arm (by rfl) actual _).mpr
  have hlen : ((msg.drop (1024 * first)).take 32768).length = 32768 := by
    rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
  rw [serial_split_const msg (1024 * first) 4 32768 16384 rfl rfl,
      show 1024 * first + 16384 = 1024 * (first + 16) by omega]
  refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
  · refine group16_arm_gives sh sa msg hb first (by omega) (by omega) (.cons ?_ (.cons (Value.name rfl) .nil))
    have h0 : (((msg.drop (1024 * first)).take 32768).drop 0).take 16384 = (msg.drop (1024 * first)).take 16384 := by
      rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)]
    rw [← h0]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 16384) (by omega) (by rw [hlen]; omega) (by omega)
  · refine group16_arm_gives sh sa msg hb (first + 16)
      (by rw [Nat.mul_add, Nat.add_assoc]; exact hoff)
      (by rw [Nat.add_assoc]; exact ht)
      (.cons ?_ (.cons (addN (Value.name rfl) (lit _ _ 16)) .nil))
    have h1 : (((msg.drop (1024 * first)).take 32768).drop 16384).take 16384 = (msg.drop (1024 * (first + 16))).take 16384 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
          show 1024 * first + 16384 = 1024 * (first + 16) by omega]
    rw [← h1]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 16384) (lit _ _ 32768) (by omega) (by rw [hlen]; omega) (by omega)

theorem arm_tree_at_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (base_c len : Nat)
    (hol : 1024 * base_c + len ≤ msg.length) (hmsg : msg.length < 2 ^ 64) :
    ∀ k pos n (root : Bool),
      pos % 1024 = 0 →
      1 ≤ n → n ≤ 1024 * 2 ^ k →
      pos + n ≤ len →
      Gives ds "arm_tree_at"
        [bytesVal ((msg.drop (1024 * base_c)).take len), .int pos, .int n, .int ((1024 * 2 ^ k - 1 : Nat) : Int),
         .int base_c, .int (rootFlag root)]
        (cvVal (serial (operations msg) (1024 * base_c + pos) n root)) := by
  intro k
  induction k with
  | zero =>
    intro pos n root _ _ hn hpn _ _ actual
    apply (Value.call (by decide) (by decide) sa.h_arm_tree_at (by rfl) actual _).mpr
    have hn1024 : n ≤ 1024 := by simpa using hn
    refine ifLeOrEqTrue (Value.name rfl) (lit _ _ 1024) hn1024 ?_
    rw [serial_small _ _ _ _ hn1024]
    exact leaf_at_gives sh msg hb base_c len pos n root hn1024 hpn hol (by omega)
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
        (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
  | succ k' ih =>
    intro pos n root h1024 hn1 hnk hpn _ _ actual
    apply (Value.call (by decide) (by decide) sa.h_arm_tree_at (by rfl) actual _).mpr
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
      by_cases hn4096 : n = 4096
      · subst hn4096
        refine ifEqTrue (Value.name rfl) (lit _ _ 4096) rfl ?_
        have hpos_eq : 1024 * base_c + pos = 1024 * (base_c + pos / 1024) := by omega
        rw [hpos_eq]
        refine group4_gives sh sa msg hb (base_c + pos / 1024) root (by omega) (by omega)
          (.cons ?_ (.cons (addN (Value.name rfl) (divN (Value.name rfl) (lit _ _ 1024) (by decide)))
            (.cons (Value.name rfl) .nil)))
        have hsub : (((msg.drop (1024 * base_c)).take len).drop pos).take 4096 =
            (msg.drop (1024 * (base_c + pos / 1024))).take 4096 := by
          rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, hpos_eq]
        rw [← hsub]
        exact sliceBytesLen (Value.name rfl) (Value.name rfl) (addN (Value.name rfl) (lit _ _ 4096))
          (by omega) (by rw [hsrc_len]; omega) (by omega)
      · refine ifEqFalse (Value.name rfl) (lit _ _ 4096) hn4096 ?_
        have hpos2 : 0 < 2 ^ k' := Nat.two_pow_pos k'
        have hhalf : (1024 * 2 ^ (k' + 1) - 1) / 2 = 1024 * 2 ^ k' - 1 := by
          rw [Nat.pow_succ]; omega
        have hcut : (1024 * 2 ^ k' - 1) + 1 = 1024 * 2 ^ k' := by omega
        refine bindVal (v := .int ((1024 * 2 ^ k' - 1 : Nat) : Int)) ?_ ?_
        · have hd := divN (i := 1024 * 2 ^ (k' + 1) - 1) (Value.name (defs := ds) (env := d_arm_tree_at.params.zip
              [bytesVal ((msg.drop (1024 * base_c)).take len), .int pos, .int n, .int ((1024 * 2 ^ (k' + 1) - 1 : Nat) : Int),
               .int base_c, .int (rootFlag root)]) (x := "limit") rfl) (lit _ _ 2) (by decide)
          rwa [hhalf] at hd
        refine bindVal (v := .int ((1024 * 2 ^ k' : Nat) : Int)) ?_ ?_
        · have ha := addN (i := 1024 * 2 ^ k' - 1) (Value.name (defs := ds) (env := ("half", .int ((1024 * 2 ^ k' - 1 : Nat) : Int)) :: d_arm_tree_at.params.zip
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

theorem sideAndTail_arm {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hmsg : msg.length < 2 ^ 64) :
    SideAndTail ds msg := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hle _ _ actual
    apply (Value.call (by decide) (by decide) sa.h_block128_l64 (by rfl) actual _).mpr
    have hlen : ((msg.drop (k * 131072)).take 131072).length = 131072 := by
      rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
    have h128 : 1024 * (128 * k) + 131072 ≤ msg.length := by
      rw [← Nat.mul_assoc, show 1024 * 128 = 131072 from rfl, Nat.mul_comm 131072 k, ← Nat.succ_mul]; exact hle
    have hht : 128 * k + 128 ≤ 2 ^ 64 := by
      have : 1024 * (128 * k + 128) ≤ msg.length := by rw [Nat.mul_add]; exact h128
      omega
    rw [serial_split_const msg (131072 * k) 5 65536 32768 rfl rfl,
        show 131072 * k = 1024 * (128 * k) by omega,
        show 1024 * (128 * k) + 32768 = 1024 * (128 * k + 32) by omega]
    refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
    · refine group32_arm_gives sh sa msg hb (128 * k)
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) h128)
        (Nat.le_trans (Nat.add_le_add_left (by omega) _) hht)
        (.cons ?_ (.cons (mulN (lit _ _ 128) (Value.name rfl)) .nil))
      have h0 : (((msg.drop (k * 131072)).take 131072).drop 0).take 32768 = (msg.drop (1024 * (128 * k))).take 32768 := by
        rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega), show k * 131072 = 1024 * (128 * k) by omega]
      rw [← h0]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 32768) (by omega) (by rw [hlen]; omega) (by omega)
    · refine group32_arm_gives sh sa msg hb (128 * k + 32)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) h128)
        (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) hht)
        (.cons ?_ (.cons (addN (mulN (lit _ _ 128) (Value.name rfl)) (lit _ _ 32)) .nil))
      have h1 : (((msg.drop (k * 131072)).take 131072).drop 32768).take 32768 = (msg.drop (1024 * (128 * k + 32))).take 32768 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show k * 131072 + 32768 = 1024 * (128 * k + 32) by omega]
      rw [← h1]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 32768) (lit _ _ 65536) (by omega) (by rw [hlen]; omega) (by omega)
  · intro k hle _ _ actual
    apply (Value.call (by decide) (by decide) sa.h_block128_r64 (by rfl) actual _).mpr
    have hlen : ((msg.drop (k * 131072)).take 131072).length = 131072 := by
      rw [List.length_take, List.length_drop]; exact Nat.min_eq_left (by omega)
    have h128 : 1024 * (128 * k) + 131072 ≤ msg.length := by
      rw [← Nat.mul_assoc, show 1024 * 128 = 131072 from rfl, Nat.mul_comm 131072 k, ← Nat.succ_mul]; exact hle
    have hht : 128 * k + 128 ≤ 2 ^ 64 := by
      have : 1024 * (128 * k + 128) ≤ msg.length := by rw [Nat.mul_add]; exact h128
      omega
    rw [serial_split_const msg (131072 * k + 65536) 5 65536 32768 rfl rfl,
        show 131072 * k + 65536 = 1024 * (128 * k + 64) by omega,
        show 1024 * (128 * k + 64) + 32768 = 1024 * (128 * k + 96) by omega]
    refine parent_value_gives sh _ _ 4 (by decide) (.cons ?_ (.cons ?_ (.cons (lit _ _ 4) .nil)))
    · refine group32_arm_gives sh sa msg hb (128 * k + 64)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) h128)
        (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by omega) _) hht)
        (.cons ?_ (.cons (addN (mulN (lit _ _ 128) (Value.name rfl)) (lit _ _ 64)) .nil))
      have h0 : (((msg.drop (k * 131072)).take 131072).drop 65536).take 32768 = (msg.drop (1024 * (128 * k + 64))).take 32768 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show k * 131072 + 65536 = 1024 * (128 * k + 64) by omega]
      rw [← h0]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 65536) (lit _ _ 98304) (by omega) (by rw [hlen]; omega) (by omega)
    · refine group32_arm_gives sh sa msg hb (128 * k + 96)
        (by rw [Nat.mul_add, Nat.add_assoc]; exact h128)
        (by rw [Nat.add_assoc]; exact hht)
        (.cons ?_ (.cons (addN (mulN (lit _ _ 128) (Value.name rfl)) (lit _ _ 96)) .nil))
      have h1 : (((msg.drop (k * 131072)).take 131072).drop 98304).take 32768 = (msg.drop (1024 * (128 * k + 96))).take 32768 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop,
            show k * 131072 + 98304 = 1024 * (128 * k + 96) by omega]
      rw [← h1]
      exact sliceBytesLen (Value.name rfl) (lit _ _ 98304) (lit _ _ 131072) (by omega) (by rw [hlen]; omega) (by omega)
  · intro k tailLen root htot htl _ _ actual
    apply (Value.call (by decide) (by decide) sa.h_tail_cv_spec (by rfl) actual _).mpr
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
      have htr : Gives ds "arm_tree_at"
          [bytesVal ((msg.drop (1024 * (128 * k))).take tailLen), .int 0, .int tailLen,
           .int ((1024 * 2 ^ 7 - 1 : Nat) : Int), .int (128 * k), .int (rootFlag root)]
          (cvVal (serial (operations msg) (1024 * (128 * k) + 0) tailLen root)) :=
        arm_tree_at_gives sh sa msg hb (128 * k) tailLen (by omega) hmsg 7 0 tailLen root
          rfl (by omega) (by omega) (by omega)
      rw [Nat.add_zero, ← hmul] at htr
      exact htr (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons hlv
        (.cons (show Num ds _ (.num 131071) (1024 * 2 ^ 7 - 1) from lit _ _ 131071)
          (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))))

theorem outExpr_gives {ds : List Def} (sh : CommonShape ds) (sa : ArmShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hmsg : msg.length < 2 ^ 64) :
    Value ds [("stdin", bytesVal msg)] outExpr (bytesVal (b3stdinOutput msg)) :=
  FastB3Common.outExpr_gives sh msg hb hmsg (sideAndTail_arm sh sa msg hb hmsg)

end FastB3Arm
