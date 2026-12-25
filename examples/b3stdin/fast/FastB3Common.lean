import FastB3Defs

/-!
Shared bridge proofs for ALL 32 definitions identical between `carol_b3stdin_fast_arm64.acc`
and `carol_b3stdin_fast_x86_64.acc` (`m2__g` .. `hex64_nl`), parameterized only by the two
ISA-specific hooks (`SideAndTail`: `block128_l64`/`block128_r64` and `tail_cv_spec`).
-/

namespace FastB3Common
open Ode FastBlakeModel FastB3Eval FastB3CommonDefs

/-! ## 1. Compression (`m2__g`, `m2__round`, `m2__permute`, `m2__compress16`, `chaining_value`, `block_cv`, `parent_value`) -/

theorem m2__g_gives {ds : List Def} (sh : CommonShape ds) (q : Quad) (a b : Word) :
    Gives ds "m2__g" [quadVal q, .word a.val, .word b.val] (quadVal (q.mix a b)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_m2__g (by rfl) actual _).mpr
  exact ⟨14, rfl⟩

theorem m2__permute_gives {ds : List Def} (sh : CommonShape ds) (m : Block) :
    Gives ds "m2__permute" [blockVal m] (blockVal (permute m)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_m2__permute (by rfl) actual _).mpr
  exact ⟨4, rfl⟩

theorem m2__round_gives {ds : List Def} (sh : CommonShape ds) (s m : Block) :
    Gives ds "m2__round" [blockVal s, blockVal m] (blockVal (round s m)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_m2__round (by rfl) actual _).mpr
  refine bindVal (m2__g_gives sh ⟨s.a.x, s.b.x, s.c.x, s.d.x⟩ m.a.x m.a.y ⟨4, rfl⟩) ?_
  refine bindVal (m2__g_gives sh ⟨s.a.y, s.b.y, s.c.y, s.d.y⟩ m.a.z m.a.w ⟨4, rfl⟩) ?_
  refine bindVal (m2__g_gives sh ⟨s.a.z, s.b.z, s.c.z, s.d.z⟩ m.b.x m.b.y ⟨4, rfl⟩) ?_
  refine bindVal (m2__g_gives sh ⟨s.a.w, s.b.w, s.c.w, s.d.w⟩ m.b.z m.b.w ⟨4, rfl⟩) ?_
  let q := columns s m
  refine bindVal (m2__g_gives sh ⟨q.a.x, q.b.y, q.c.z, q.d.w⟩ m.c.x m.c.y ⟨4, rfl⟩) ?_
  refine bindVal (m2__g_gives sh ⟨q.b.x, q.c.y, q.d.z, q.a.w⟩ m.c.z m.c.w ⟨4, rfl⟩) ?_
  refine bindVal (m2__g_gives sh ⟨q.c.x, q.d.y, q.a.z, q.b.w⟩ m.d.x m.d.y ⟨4, rfl⟩) ?_
  refine bindVal (m2__g_gives sh ⟨q.d.x, q.a.y, q.b.z, q.c.w⟩ m.d.z m.d.w ⟨4, rfl⟩) ?_
  exact ⟨4, rfl⟩

theorem m2__compress16_gives {ds : List Def} (sh : CommonShape ds)
    (h : CV) (m : Block) (t n fl : Nat) (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    Gives ds "m2__compress16" [cvVal h, blockVal m, .counter t, .counter (n + 2 ^ 32 * fl)]
      (blockVal (compress h m t n fl)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_m2__compress16 (by rfl) actual _).mpr
  have hs0 : Value ds (d_m2__compress16.params.zip
      [cvVal h, blockVal m, .counter t, .counter (n + 2 ^ 32 * fl)])
      (.list (.cons (.index (.name "h") (.num 0)) (.cons (.index (.name "h") (.num 1))
        (.cons (.index (.name "h") (.num 2)) (.cons (.index (.name "h") (.num 3))
        (.cons (.index (.name "h") (.num 4)) (.cons (.index (.name "h") (.num 5))
        (.cons (.index (.name "h") (.num 6)) (.cons (.index (.name "h") (.num 7))
        (.cons (.call "word" (.cons (.num 1779033703) .nil))
        (.cons (.call "word" (.cons (.num 3144134277) .nil))
        (.cons (.call "word" (.cons (.num 1013904242) .nil))
        (.cons (.call "word" (.cons (.num 2773480762) .nil))
        (.cons (.call "lo" (.cons (.name "t") .nil))
        (.cons (.call "hi" (.cons (.name "t") .nil))
        (.cons (.call "lo" (.cons (.name "control") .nil))
        (.cons (.call "hi" (.cons (.name "control") .nil)) .nil)))))))))))))))))
      (blockVal (start h t n fl)) := by
    have hhi : t / 2 ^ 32 % 2 ^ 32 = t / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
    have hlo : (n + 2 ^ 32 * fl) % 2 ^ 32 = n := by omega
    have hhigh : (n + 2 ^ 32 * fl) / 2 ^ 32 = fl := by omega
    change Value ds _ _ (encoded (h.words ++ iv.lo.words ++
      [t % 2 ^ 32, t / 2 ^ 32 % 2 ^ 32, n % 2 ^ 32, fl % 2 ^ 32]))
    have hsame : [t % 2 ^ 32, t / 2 ^ 32, (n + 2 ^ 32 * fl) % 2 ^ 32, (n + 2 ^ 32 * fl) / 2 ^ 32] =
        [t % 2 ^ 32, t / 2 ^ 32 % 2 ^ 32, n % 2 ^ 32, fl % 2 ^ 32] := by
      rw [hhi, hlo, hhigh, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hf]
    rw [← hsame]
    exact ⟨5, rfl⟩
  let s0 := start h t n fl
  let s1 := round s0 m; let m1 := permute m
  let s2 := round s1 m1; let m2 := permute m1
  let s3 := round s2 m2; let m3 := permute m2
  let s4 := round s3 m3; let m4 := permute m3
  let s5 := round s4 m4; let m5 := permute m4
  let s6 := round s5 m5; let m6 := permute m5
  let s7 := round s6 m6
  refine bindVal hs0 ?_
  refine bindVal (m2__round_gives sh s0 m (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) ?_
  refine bindVal (m2__permute_gives sh m (.cons (Value.name rfl) .nil)) ?_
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

theorem chaining_value_gives {ds : List Def} (sh : CommonShape ds)
    (h : CV) (m : Block) (t n fl : Nat) (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    Gives ds "chaining_value" [cvVal h, blockVal m, .counter t, .int n, .int fl]
      (cvVal (compress h m t n fl).first) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_chaining_value (by rfl) actual _).mpr
  refine bindVal (m2__compress16_gives sh h m t n fl ht hn hf
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
      (.cons (counterNat (addN (Value.name rfl) (mulN (lit _ _ 4294967296) (Value.name rfl))) (by omega)) .nil))))) ?_
  have htab : cvVal (compress h m t n fl).first =
      tab 8 (fun i => .word ((compress h m t n fl).words.getD i 0)) := by
    rcases compress h m t n fl with ⟨a, b, c, d⟩
    rw [cvVal, Block.first, wordsTab (n := 8) (by rfl)]
    apply tabEq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => omega
  rw [htab]
  apply buildTable
  intro i hi
  have hi8 : i < 8 := hi
  exact selectWord (Value.name rfl) (Value.name rfl) (by
    rcases compress h m t n fl with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    simp [Block.words, Quad.words]; omega)

theorem block_cv_gives {ds : List Def} (sh : CommonShape ds)
    (h : CV) (bs : List Nat) (m : Block) (t n fl : Nat)
    (hlen : bs.length % 4 = 0) (hb : ∀ b ∈ bs, b < 256) (hw : wordsOfList bs = m.words)
    (ht : t < 2 ^ 64) (hn : n < 2 ^ 32) (hf : fl < 2 ^ 32) :
    Gives ds "block_cv" [cvVal h, bytesVal bs, .counter t, .int n, .int fl]
      (cvVal (compress h m t n fl).first) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_block_cv (by rfl) actual _).mpr
  refine chaining_value_gives sh h m t n fl ht hn hf
    (.cons (Value.name rfl) (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))
  rw [blockVal, ← hw]
  exact wordsCall (Value.name rfl) hlen hb

theorem parent_value_gives {ds : List Def} (sh : CommonShape ds)
    (l r : CV) (fl : Nat) (hf : fl < 2 ^ 32) :
    Gives ds "parent_value" [cvVal l, cvVal r, .int fl]
      (cvVal (compress iv (parentBlock l r) 0 64 fl).first) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_parent_value (by rfl) actual _).mpr
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  refine bindVal (v := blockVal (parentBlock l r)) ⟨4, rfl⟩ ?_
  let bs := (parentBlock l r).words.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]
  have hlen : bs.length % 4 = 0 := by
    rcases l with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rcases r with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    simp [bs, parentBlock, Block.words, Quad.words]
  have hlt : ∀ b ∈ bs, b < 256 := by
    intro b hb
    simp only [bs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨w, _, rfl | rfl | rfl | rfl⟩ <;> omega
  have hw : wordsOfList bs = (parentBlock l r).words :=
    wordsOfList_ofWords (block_words_lt (parentBlock l r))
  exact block_cv_gives sh iv bs (parentBlock l r) 0 64 fl hlen hlt hw (by decide) (by decide) hf
    (.cons (Value.name rfl) (.cons (bytesOfBlock (Value.name rfl))
      (.cons (counterNat (lit _ _ 0) (by decide)) (.cons (lit _ _ 64) (.cons (Value.name rfl) .nil)))))

/-! ## 2. Leaf & Small (`byte_at`, `padded`, `chain`, `leaf_at`, `small`) -/

theorem byte_at_gives {ds : List Def} (sh : CommonShape ds)
    (src : List Nat) (pos n j : Nat) (hpn : pos + n ≤ src.length) :
    Gives ds "byte_at" [bytesVal src, .int pos, .int n, .int j] (.int (byteAt src pos n j)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_byte_at (by rfl) actual _).mpr
  by_cases hj : j < n
  · refine ifLtTrue (Value.name rfl) (Value.name rfl) hj ?_
    have hlt : pos + j < src.length := by omega
    have hbe : byteAt src pos n j = src.getD (pos + j) 0 := by
      simp [byteAt, hj, List.getD, List.getElem?_eq_getElem hlt]
    rw [hbe]
    exact selectByte (Value.name rfl) (addN (Value.name rfl) (Value.name rfl)) hlt
  · refine ifLtFalse (Value.name rfl) (Value.name rfl) hj ?_
    simp only [byteAt, hj, ↓reduceIte]
    exact lit _ _ 0

theorem padded_gives {ds : List Def} (sh : CommonShape ds)
    (src : List Nat) (pos n : Nat) (hpn : pos + n ≤ src.length) :
    Gives ds "padded" [bytesVal src, .int pos, .int n]
      (bytesVal ((List.range 64).map (byteAt src pos n))) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_padded (by rfl) actual _).mpr
  apply buildBytes
  intro j _
  exact byte_at_gives sh src pos n j hpn
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))

theorem wordsOfList_padded (src : List Nat) (pos n : Nat) :
    wordsOfList ((List.range 64).map (byteAt src pos n)) = (block src pos n).words := by
  have hlen : ((List.range 64).map (byteAt src pos n)).length = 64 := by simp
  unfold wordsOfList
  rw [hlen]
  apply List.ext_getElem
  · simp [Block.words, Quad.words]
  intro j hj _
  have hj16 : j < 16 := by simpa using hj
  simp only [List.getElem_map, List.getElem_range]
  have hget : ∀ k, k < 4 → ((List.range 64).map (byteAt src pos n)).getD (4 * j + k) 0 =
      byteAt src pos n (4 * j + k) := by
    intro k hk
    have hlt : 4 * j + k < 64 := by omega
    simp [List.getD, hlt]
  have h0 : ((List.range 64).map (byteAt src pos n)).getD (4 * j) 0 = byteAt src pos n (4 * j) := by
    simpa using hget 0 (by decide)
  have hw : (little (fun i => ((List.range 64).map (byteAt src pos n)).getD i 0) j).val =
      (little (byteAt src pos n) j).val := by
    simp only [little, h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  rw [hw]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

theorem padded_lt256 {src : List Nat} (hb : ∀ b ∈ src, b < 256) (pos n : Nat) :
    ∀ b ∈ (List.range 64).map (byteAt src pos n), b < 256 := by
  intro b hm
  simp only [List.mem_map, List.mem_range] at hm
  rcases hm with ⟨j, _, rfl⟩
  unfold byteAt
  split
  · cases h : src[pos + j]? with
    | none => simp
    | some x => exact hb x (List.mem_of_getElem? h)
  · decide

theorem byteAt_slice {msg : List Nat} {off len pos n j : Nat}
    (hpn : pos + n ≤ len) (hol : off + len ≤ msg.length) :
    byteAt ((msg.drop off).take len) pos n j = byteAt msg (off + pos) n j := by
  unfold byteAt
  split
  · rename_i hj
    have h1 : pos + j < len := by omega
    have h2 : off + (pos + j) < msg.length := by omega
    simp only [List.getElem?_take, h1, ↓reduceIte, List.getElem?_drop,
      List.getElem?_eq_getElem h2, show off + pos + j = off + (pos + j) by omega]
  · rfl

theorem block_slice {msg : List Nat} {off len pos n : Nat}
    (hpn : pos + n ≤ len) (hol : off + len ≤ msg.length) :
    block ((msg.drop off).take len) pos n = block msg (off + pos) n := by
  unfold block
  have h : byteAt ((msg.drop off).take len) pos n = byteAt msg (off + pos) n := by
    funext j; exact byteAt_slice hpn hol
  rw [h]

theorem slice_lt256 {msg : List Nat} (hb : ∀ b ∈ msg, b < 256) (off len : Nat) :
    ∀ b ∈ (msg.drop off).take len, b < 256 := by
  intro b hm
  exact hb b (List.mem_of_mem_drop (List.mem_of_mem_take hm))

private def chainGo (msg : List Nat) (off t root : Nat) (cur : CV) (p rem st : Nat) : Nat → CV
  | 0 => (compress cur (block msg (off + p) rem) t rem (st + root + 2)).first
  | steps' + 1 =>
    chainGo msg off t root (compress cur (block msg (off + p) 64) t 64 st).first (p + 64) (rem - 64) 0 steps'

private theorem chain_ind {ds : List Def} (sh : CommonShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (off len : Nat) (hol : off + len ≤ msg.length) :
    ∀ k pos n (h : CV) (t start root : Nat),
      n ≤ 64 * (k + 1) →
      pos + n ≤ len →
      t < 2 ^ 64 → start ≤ 1 → root ≤ 8 →
      Gives ds "chain" [cvVal h, bytesVal ((msg.drop off).take len), .int pos, .int n, .int t, .int start, .int root]
        (cvVal (if n ≤ 64 then
            (compress h (block msg (off + pos) n) t n (start + root + 2)).first
          else
            chainGo msg off t root h pos n start ((n - 1) / 64))) := by
  intro k
  induction k with
  | zero =>
    intro pos n h t start root hn64 hpn ht hst hrt _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_chain (by rfl) actual _).mpr
    have hsrc_lt : ∀ b ∈ (msg.drop off).take len, b < 256 := slice_lt256 hb off len
    have hsrc_len : ((msg.drop off).take len).length = len := by simp; omega
    have hle64 : n ≤ 64 := by omega
    simp only [hle64, ↓reduceIte]
    by_cases hlt : n < 64
    · refine ifLtTrue (Value.name rfl) (lit _ _ 64) hlt ?_
      have hw : wordsOfList ((List.range 64).map (byteAt ((msg.drop off).take len) pos n)) =
          (block msg (off + pos) n).words := by
        rw [wordsOfList_padded, block_slice hpn hol]
      exact block_cv_gives sh h _ (block msg (off + pos) n) t n (start + root + 2)
        (by simp) (padded_lt256 hsrc_lt pos n) hw ht (by omega) (by omega)
        (.cons (Value.name rfl)
          (.cons (padded_gives sh ((msg.drop off).take len) pos n (by omega)
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))))
          (.cons (counterNat (Value.name rfl) ht)
          (.cons (Value.name rfl)
          (.cons (addN (addN (Value.name rfl) (Value.name rfl)) (lit _ _ 2)) .nil)))))
    · have heq64 : n = 64 := by omega
      subst heq64
      refine ifLtFalse (Value.name rfl) (lit _ _ 64) (by decide) ?_
      refine ifEqTrue (Value.name rfl) (lit _ _ 64) rfl ?_
      have hw : wordsOfList ((((msg.drop off).take len).drop pos).take 64) =
          (block msg (off + pos) 64).words := by
        rw [words_of_slice64 (by rw [hsrc_len]; omega), block_slice hpn hol]
      have hsl_len : ((((msg.drop off).take len).drop pos).take 64).length % 4 = 0 := by
        simp [hsrc_len]; omega
      refine block_cv_gives sh h _ (block msg (off + pos) 64) t 64 (start + root + 2)
        hsl_len (slice_lt256 hsrc_lt pos 64) hw ht (by decide) (by omega)
        (.cons (Value.name rfl) (.cons ?_ (.cons (counterNat (Value.name rfl) ht)
          (.cons (lit _ _ 64) (.cons (addN (addN (Value.name rfl) (Value.name rfl)) (lit _ _ 2)) .nil)))))
      exact sliceBytesLen (Value.name rfl) (Value.name rfl) (addN (Value.name rfl) (lit _ _ 64))
        (by omega) (by rw [hsrc_len]; omega) (by omega)
  | succ k' ih =>
    intro pos n h t start root hnk hpn ht hst hrt _ _ actual
    by_cases hle64 : n ≤ 64
    · exact ih pos n h t start root (by omega) hpn ht hst hrt actual
    · apply (Value.call (by decide) (by decide) sh.h_chain (by rfl) actual _).mpr
      have hsrc_lt : ∀ b ∈ (msg.drop off).take len, b < 256 := slice_lt256 hb off len
      have hsrc_len : ((msg.drop off).take len).length = len := by simp; omega
      refine ifLtFalse (Value.name rfl) (lit _ _ 64) (by omega) ?_
      refine ifEqFalse (Value.name rfl) (lit _ _ 64) (by omega) ?_
      have hw : wordsOfList ((((msg.drop off).take len).drop pos).take 64) =
          (block msg (off + pos) 64).words := by
        rw [words_of_slice64 (by rw [hsrc_len]; omega), block_slice (by omega) hol]
      have hsl_len : ((((msg.drop off).take len).drop pos).take 64).length % 4 = 0 := by
        simp [hsrc_len]; omega
      let x := (compress h (block msg (off + pos) 64) t 64 start).first
      refine bindVal (v := cvVal x) ?_ ?_
      · refine block_cv_gives sh h _ (block msg (off + pos) 64) t 64 start
          hsl_len (slice_lt256 hsrc_lt pos 64) hw ht (by decide) (by omega)
          (.cons (Value.name rfl) (.cons ?_ (.cons (counterNat (Value.name rfl) ht)
            (.cons (lit _ _ 64) (.cons (Value.name rfl) .nil)))))
        exact sliceBytesLen (Value.name rfl) (Value.name rfl) (addN (Value.name rfl) (lit _ _ 64))
          (by omega) (by rw [hsrc_len]; omega) (by omega)
      · have hstep : (n - 1) / 64 = (n - 64 - 1) / 64 + 1 := by omega
        simp only [hle64, ↓reduceIte]
        by_cases hrem : n - 64 ≤ 64
        · have h0 : (n - 64 - 1) / 64 = 0 := by omega
          have heq : chainGo msg off t root h pos n start ((n - 1) / 64) =
              (if n - 64 ≤ 64 then
                (compress x (block msg (off + (pos + 64)) (n - 64)) t (n - 64) (0 + root + 2)).first
              else chainGo msg off t root x (pos + 64) (n - 64) 0 ((n - 64 - 1) / 64)) := by
            rw [hstep, chainGo, h0]; simp only [hrem, ↓reduceIte, chainGo, x]
          rw [heq]
          exact ih (pos + 64) (n - 64) x t 0 root (by omega) (by omega) ht (by decide) hrt
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 64))
              (.cons (subN (Value.name rfl) (lit _ _ 64) (by omega))
                (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (Value.name rfl) .nil)))))))
        · have heq : chainGo msg off t root h pos n start ((n - 1) / 64) =
              (if n - 64 ≤ 64 then
                (compress x (block msg (off + (pos + 64)) (n - 64)) t (n - 64) (0 + root + 2)).first
              else chainGo msg off t root x (pos + 64) (n - 64) 0 ((n - 64 - 1) / 64)) := by
            rw [hstep, chainGo]; simp only [hrem, ↓reduceIte]; rfl
          rw [heq]
          exact ih (pos + 64) (n - 64) x t 0 root (by omega) (by omega) ht (by decide) hrt
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (addN (Value.name rfl) (lit _ _ 64))
              (.cons (subN (Value.name rfl) (lit _ _ 64) (by omega))
                (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (Value.name rfl) .nil)))))))

private theorem go_eq_leaf (msg : List Nat) (off pos n : Nat) (root : Bool)
    (hn : n ≤ 1024) :
    (if n ≤ 64 then
        (compress iv (block msg (off + pos) n) ((off + pos) / 1024) n (1 + rootFlag root + 2)).first
      else
        chainGo msg off ((off + pos) / 1024) (rootFlag root) iv pos n 1 ((n - 1) / 64)) =
      (operations msg).leaf (off + pos) n root := by
  unfold Ops.leaf
  by_cases h64 : n ≤ 64
  · have hj0 : (n - 1) / 64 = 0 := by omega
    simp only [h64, ↓reduceIte, hj0, prior, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, operations]
  · simp only [h64, ↓reduceIte]
    have hgo : ∀ steps idx rem,
        rem = n - 64 * idx →
        steps = (n - 1) / 64 - idx →
        idx ≤ (n - 1) / 64 →
        chainGo msg off ((off + pos) / 1024) (rootFlag root)
          (prior (operations msg) (off + pos) idx) (pos + 64 * idx) rem (if idx = 0 then 1 else 0) steps =
          (operations msg).block (prior (operations msg) (off + pos) ((n - 1) / 64))
            (off + pos + 64 * ((n - 1) / 64)) (n - 64 * ((n - 1) / 64)) ((off + pos) / 1024)
            ((if (n - 1) / 64 = 0 then 1 else 0) + rootFlag root + 2) := by
      intro steps
      induction steps with
      | zero =>
        intro idx rem hrem hst hle
        have hidx : idx = (n - 1) / 64 := by omega
        subst hidx; subst hrem
        simp only [chainGo, operations, Nat.add_assoc]
      | succ steps' ih =>
        intro idx rem hrem hst hle
        have hnext := ih (idx + 1) (rem - 64) (by omega) (by omega) (by omega)
        have h1 : off + (pos + 64 * idx) = off + pos + 64 * idx := by omega
        have h2 : pos + 64 * idx + 64 = pos + 64 * (idx + 1) := by omega
        have h3 : (if idx + 1 = 0 then 1 else 0) = 0 := by simp
        rw [h3] at hnext
        simpa only [chainGo, prior, operations, h1, h2] using hnext
    have := hgo ((n - 1) / 64) 0 n (by omega) (by omega) (Nat.zero_le _)
    simpa [prior, operations] using this

theorem leaf_at_gives {ds : List Def} (sh : CommonShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (base_c len pos n : Nat) (root : Bool)
    (hn : n ≤ 1024) (hpn : pos + n ≤ len)
    (hol : 1024 * base_c + len ≤ msg.length) (ht : base_c + pos / 1024 < 2 ^ 64) :
    let src := (msg.drop (1024 * base_c)).take len
    Gives ds "leaf_at" [bytesVal src, .int pos, .int n, .int base_c, .int (rootFlag root)]
      (cvVal ((operations msg).leaf (1024 * base_c + pos) n root)) := by
  intro src _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_leaf_at (by rfl) actual _).mpr
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  have hdiv : (1024 * base_c + pos) / 1024 = base_c + pos / 1024 := by omega
  have hgl := go_eq_leaf msg (1024 * base_c) pos n root hn
  rw [hdiv] at hgl
  rw [← hgl]
  exact chain_ind sh msg hb (1024 * base_c) len hol 15 pos n iv (base_c + pos / 1024) 1 (rootFlag root)
    (by omega) hpn ht (by decide) (by cases root <;> decide)
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
      (.cons (addN (Value.name rfl) (divN (Value.name rfl) (lit _ _ 1024) (by decide)))
        (.cons (lit _ _ 1) (.cons (Value.name rfl) .nil)))))))

theorem small_gives {ds : List Def} (sh : CommonShape ds)
    (src : List Nat) (hb : ∀ b ∈ src, b < 256) (hlen : src.length ≤ 64) :
    Gives ds "small" [bytesVal src] (cvVal (serial (operations src) 0 src.length true)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_small (by rfl) actual _).mpr
  refine bindVal (v := cvVal iv) ⟨4, rfl⟩ ?_
  have hwordsPad : ∀ (k : Nat), src.length = 4 * k → k ≤ 16 →
      tab 16 (fun i => if i < k then .word ((wordsOfList ((src.drop 0).take (4 * k))).getD i 0) else .word 0) =
        blockVal (block src 0 src.length) := by
    intro k hk hk16
    rw [blockVal, wordsTab (n := 16) (by rfl)]
    apply tabEq; intro i hi
    have hsrc : (src.drop 0).take (4 * k) = src := by rw [List.drop_zero, ← hk, List.take_length]
    rw [hsrc]
    have hget : ∀ j, j < 16 → (block src 0 src.length).words.getD j 0 = (little (byteAt src 0 src.length) j).val := by
      intro j hj; match j with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => rfl | _+16 => omega
    rw [hget i hi]
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte, wordsOfList, hk, show 4 * k / 4 = k by omega, List.getD,
        List.getElem?_map, List.getElem?_range hik, Option.map_some, Option.getD_some]
      congr 1; unfold little; dsimp only
      have hba : ∀ r, r < 4 → src[4 * i + r]?.getD 0 = byteAt src 0 (4 * k) (4 * i + r) := by
        intro r hr; simp [byteAt, show 4 * i + r < 4 * k by omega]
      have h0 : src[4 * i]?.getD 0 = byteAt src 0 (4 * k) (4 * i) := by simpa using hba 0 (by decide)
      rw [h0, hba 1 (by decide), hba 2 (by decide), hba 3 (by decide)]
    · simp only [hik, ↓reduceIte]
      congr 1; unfold little
      have hba : ∀ r, byteAt src 0 src.length (4 * i + r) = 0 := by
        intro r; simp [byteAt, show ¬ 4 * i + r < src.length by omega]
      have h0 : byteAt src 0 src.length (4 * i) = 0 := by simpa using hba 0
      rw [h0, hba 1, hba 2, hba 3]; rfl
  refine bindVal (v := blockVal (block src 0 src.length)) ?_ ?_
  · by_cases h64 : src.length = 64
    · refine ifEqTrue (lenBytes (Value.name rfl)) (lit _ _ 64) h64 ?_
      have heq : wordsOfList ((src.drop 0).take 64) = (block src 0 src.length).words := by
        rw [h64, words_of_slice64 (by omega)]
      rw [blockVal, ← heq]
      refine wordsCall ?_ (by simp [h64]) (slice_lt256 hb 0 64)
      exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 64) (by decide) (by omega) rfl
    · refine ifEqFalse (lenBytes (Value.name rfl)) (lit _ _ 64) h64 ?_
      by_cases h48 : src.length = 48
      · refine ifEqTrue (lenBytes (Value.name rfl)) (lit _ _ 48) h48 ?_
        refine bindVal (v := encoded (wordsOfList ((src.drop 0).take 48))) ?_ ?_
        · refine wordsCall ?_ (by simp [h48]) (slice_lt256 hb 0 48)
          exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 48) (by decide) (by omega) rfl
        · rw [← hwordsPad 12 h48 (by decide)]
          apply buildTable; intro i hi
          by_cases h12 : i < 12
          · refine ifLtTrue (Value.name rfl) (lit _ _ 12) h12 ?_
            simp only [h12, ↓reduceIte]
            exact selectWord (Value.name rfl) (Value.name rfl) (by simp [wordsOfList, h48]; omega)
          · refine ifLtFalse (Value.name rfl) (lit _ _ 12) h12 ?_
            simp only [h12, ↓reduceIte]
            exact wordNat (lit _ _ 0) (by decide)
      · refine ifEqFalse (lenBytes (Value.name rfl)) (lit _ _ 48) h48 ?_
        by_cases h32 : src.length = 32
        · refine ifEqTrue (lenBytes (Value.name rfl)) (lit _ _ 32) h32 ?_
          refine bindVal (v := encoded (wordsOfList ((src.drop 0).take 32))) ?_ ?_
          · refine wordsCall ?_ (by simp [h32]) (slice_lt256 hb 0 32)
            exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 32) (by decide) (by omega) rfl
          · rw [← hwordsPad 8 h32 (by decide)]
            apply buildTable; intro i hi
            by_cases h8 : i < 8
            · refine ifLtTrue (Value.name rfl) (lit _ _ 8) h8 ?_
              simp only [h8, ↓reduceIte]
              exact selectWord (Value.name rfl) (Value.name rfl) (by simp [wordsOfList, h32]; omega)
            · refine ifLtFalse (Value.name rfl) (lit _ _ 8) h8 ?_
              simp only [h8, ↓reduceIte]
              exact wordNat (lit _ _ 0) (by decide)
        · refine ifEqFalse (lenBytes (Value.name rfl)) (lit _ _ 32) h32 ?_
          by_cases h16 : src.length = 16
          · refine ifEqTrue (lenBytes (Value.name rfl)) (lit _ _ 16) h16 ?_
            refine bindVal (v := encoded (wordsOfList ((src.drop 0).take 16))) ?_ ?_
            · refine wordsCall ?_ (by simp [h16]) (slice_lt256 hb 0 16)
              exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lit _ _ 16) (by decide) (by omega) rfl
            · rw [← hwordsPad 4 h16 (by decide)]
              apply buildTable; intro i hi
              by_cases h4 : i < 4
              · refine ifLtTrue (Value.name rfl) (lit _ _ 4) h4 ?_
                simp only [h4, ↓reduceIte]
                exact selectWord (Value.name rfl) (Value.name rfl) (by simp [wordsOfList, h16]; omega)
              · refine ifLtFalse (Value.name rfl) (lit _ _ 4) h4 ?_
                simp only [h4, ↓reduceIte]
                exact wordNat (lit _ _ 0) (by decide)
          · refine ifEqFalse (lenBytes (Value.name rfl)) (lit _ _ 16) h16 ?_
            by_cases h0 : src.length = 0
            · refine ifEqTrue (lenBytes (Value.name rfl)) (lit _ _ 0) h0 ?_
              have hzp := hwordsPad 0 h0 (by decide)
              simp only [Nat.not_lt_zero, ↓reduceIte] at hzp
              rw [← hzp]
              apply buildTable; intro _ _; exact wordNat (lit _ _ 0) (by decide)
            · refine ifEqFalse (lenBytes (Value.name rfl)) (lit _ _ 0) h0 ?_
              rw [blockVal, ← wordsOfList_padded src 0 src.length]
              exact wordsCall (padded_gives sh src 0 src.length (by omega)
                (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lenBytes (Value.name rfl)) .nil))))
                (by simp) (padded_lt256 hb 0 src.length)
  · rw [serial_small _ 0 src.length true (by omega)]
    have hj0 : (src.length - 1) / 64 = 0 := by omega
    simp only [Ops.leaf, hj0, prior, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, ↓reduceIte, rootFlag, operations]
    exact chaining_value_gives sh iv (block src 0 src.length) 0 src.length 11
      (by decide) (by omega) (by decide)
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (counterNat (lit _ _ 0) (by decide))
        (.cons (lenBytes (Value.name rfl)) (.cons (lit _ _ 11) .nil)))))

/-! ## 3. 128 KiB Delayed-Pair Streaming State Machine (`empty_state` .. `b3_hash`) -/

def encodeState (st : StreamState CV) : List Nat :=
  (List.range 1792).map fun j =>
    if j < 1728 then (serialize (st.slots (j / 32))).getD (j % 32) 0
    else if j < 1760 then (serialize st.left64).getD (j - 1728) 0
    else (serialize st.right64).getD (j - 1760) 0

def stateSlot (st : StreamState CV) (s : Nat) : CV :=
  if s < 54 then st.slots s else if s = 54 then st.left64 else st.right64

theorem encodeState_len (st : StreamState CV) : (encodeState st).length = 1792 := by
  simp [encodeState]

theorem empty_state_gives {ds : List Def} (sh : CommonShape ds) :
    Gives ds "empty_state" []
      (bytesVal (encodeState { slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV })) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_empty_state (by rfl) actual _).mpr
  have hser : ∀ i, i < 32 → (serialize zeroCV).getD i 0 = 0 := by
    intro i hi
    have h0 : serialize zeroCV = List.replicate 32 0 := rfl
    rw [h0]; simp only [List.getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]
  have heq : encodeState { slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV } =
      (List.range 1792).map (fun _ => 0) := by
    unfold encodeState
    apply List.map_congr_left
    intro j hj
    have hjlt : j < 1792 := List.mem_range.mp hj
    split
    · exact hser (j % 32) (by omega)
    · split
      · exact hser (j - 1728) (by omega)
      · exact hser (j - 1760) (by omega)
  rw [heq]
  apply buildBytes
  intro _ _
  exact remN (lit _ _ 0) (lit _ _ 256) (by decide)

theorem slot_byte_gives {ds : List Def} (sh : CommonShape ds)
    (st : StreamState CV) (s i : Nat) (hs : s < 56) (hi : i < 32) :
    Gives ds "slot_byte" [bytesVal (encodeState st), .int s, .int i]
      (.int ((serialize (stateSlot st s)).getD i 0)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_slot_byte (by rfl) actual _).mpr
  have hlt : 32 * s + i < 1792 := by omega
  have hget : (serialize (stateSlot st s)).getD i 0 = (encodeState st).getD (32 * s + i) 0 := by
    simp only [encodeState, List.getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
    by_cases h54 : s < 54
    · have h1 : 32 * s + i < 1728 := by omega
      have hd : (32 * s + i) / 32 = s := by omega
      have hm : (32 * s + i) % 32 = i := by omega
      simp [stateSlot, h54, h1, hd, hm]
    · by_cases he54 : s = 54
      · subst he54
        have h1 : ¬ 32 * 54 + i < 1728 := by omega
        have h2 : 32 * 54 + i < 1760 := by omega
        simp [stateSlot, h1, h2, show 32 * 54 + i - 1728 = i by omega]
      · have hs55 : s = 55 := by omega
        subst hs55
        have h1 : ¬ 32 * 55 + i < 1728 := by omega
        have h2 : ¬ 32 * 55 + i < 1760 := by omega
        simp [stateSlot, h1, h2, show 32 * 55 + i - 1760 = i by omega]
  rw [hget]
  exact selectByte (Value.name rfl) (addN (mulN (lit _ _ 32) (Value.name rfl)) (Value.name rfl))
    (by rw [encodeState_len]; exact hlt)

theorem slot_bytes_gives {ds : List Def} (sh : CommonShape ds)
    (st : StreamState CV) (s : Nat) (hs : s < 56) :
    Gives ds "slot_bytes" [bytesVal (encodeState st), .int s]
      (bytesVal (serialize (stateSlot st s))) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_slot_bytes (by rfl) actual _).mpr
  have heq : serialize (stateSlot st s) =
      (List.range 32).map (fun i => (serialize (stateSlot st s)).getD i 0) := by
    apply List.ext_getElem
    · simp [serialize_length]
    intro i hi _
    have hi32 : i < 32 := by rw [serialize_length] at hi; exact hi
    simp [List.getD, hi32, serialize_length]
  rw [heq]
  apply buildBytes
  intro i hi
  exact slot_byte_gives sh st s i hs hi
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))

theorem slot_parent_gives {ds : List Def} (sh : CommonShape ds) (msg : List Nat)
    (st : StreamState CV) (s : Nat) (right : CV) (fl : Nat) (hs : s < 56) (hf : fl < 2 ^ 32) :
    Gives ds "slot_parent" [bytesVal (encodeState st), .int s, cvVal right, .int fl]
      (cvVal ((operations msg).merge (stateSlot st s) right fl)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_slot_parent (by rfl) actual _).mpr
  refine parent_value_gives sh (stateSlot st s) right fl hf
    (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))
  unfold cvVal; rw [← wordsOfBytes_CV (cv := stateSlot st s)]
  exact wordsCall (slot_bytes_gives sh st s hs (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))
    (by rw [serialize_length]) (serialize_lt256 _)

theorem carry_cv_gives {ds : List Def} (sh : CommonShape ds) (msg : List Nat)
    (st : StreamState CV) :
    ∀ fuel (lvl rem : Nat) (cv : CV),
      lvl + fuel = 54 →
      Gives ds "carry_cv" [cvVal cv, bytesVal (encodeState st), .int rem, .int lvl]
        (cvVal (carryWalk (operations msg) st.slots cv rem lvl fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl rem cv h54 _ _ actual
    have hl : lvl = 54 := by omega
    subst hl
    apply (Value.call (by decide) (by decide) sh.h_carry_cv (by rfl) actual _).mpr
    exact ifGeTrue (Value.name rfl) (lit _ _ 54) (Nat.le_refl _) (Value.name rfl)
  | succ fuel' ih =>
    intro lvl rem cv h54 _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_carry_cv (by rfl) actual _).mpr
    refine ifGeFalse (Value.name rfl) (lit _ _ 54) (by omega) ?_
    by_cases hpar : rem % 2 = 0
    · refine ifEqTrue (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
      simp only [carryWalk, hpar, beq_self_eq_true, ↓reduceIte]
      exact Value.name rfl
    · have hev : (rem % 2 == 0) = false := by simp [hpar]
      refine ifEqFalse (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
      simp only [carryWalk, hev, Bool.false_eq_true, ↓reduceIte]
      have hsl : stateSlot st lvl = st.slots lvl := by simp [stateSlot, show lvl < 54 by omega]
      refine ih (lvl + 1) (rem / 2) ((operations msg).merge (st.slots lvl) cv 4) (by omega)
        (.cons ?_ (.cons (Value.name rfl) (.cons (divN (Value.name rfl) (lit _ _ 2) (by decide))
          (.cons (addN (Value.name rfl) (lit _ _ 1)) .nil))))
      rw [← hsl]
      exact slot_parent_gives sh msg st lvl cv 4 (by omega) (by decide)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil))))

theorem target_lvl_gives {ds : List Def} (sh : CommonShape ds) :
    ∀ fuel (lvl rem : Nat),
      lvl + fuel = 54 →
      Gives ds "target_lvl" [.int rem, .int lvl] (.int (targetLvl rem lvl fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl rem h54 _ _ actual
    have hl : lvl = 54 := by omega
    subst hl
    apply (Value.call (by decide) (by decide) sh.h_target_lvl (by rfl) actual _).mpr
    exact ifGeTrue (Value.name rfl) (lit _ _ 54) (Nat.le_refl _) (lit _ _ 54)
  | succ fuel' ih =>
    intro lvl rem h54 _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_target_lvl (by rfl) actual _).mpr
    refine ifGeFalse (Value.name rfl) (lit _ _ 54) (by omega) ?_
    by_cases hpar : rem % 2 = 0
    · refine ifEqTrue (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
      simp only [targetLvl, hpar, beq_self_eq_true, ↓reduceIte]
      exact Value.name rfl
    · have hev : (rem % 2 == 0) = false := by simp [hpar]
      refine ifEqFalse (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
      simp only [targetLvl, hev, Bool.false_eq_true, ↓reduceIte]
      exact ih (lvl + 1) (rem / 2) (by omega)
        (.cons (divN (Value.name rfl) (lit _ _ 2) (by decide)) (.cons (addN (Value.name rfl) (lit _ _ 1)) .nil))

theorem merge_root_gives {ds : List Def} (sh : CommonShape ds) (msg : List Nat)
    (st : StreamState CV) :
    ∀ fuel (lvl rem : Nat) (cv : CV),
      lvl + fuel = 54 →
      Gives ds "merge_root" [cvVal cv, bytesVal (encodeState st), .int rem, .int lvl]
        (cvVal (mergeRoot (operations msg) st.slots cv rem lvl fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl rem cv h54 _ _ actual
    have hl : lvl = 54 := by omega
    subst hl
    apply (Value.call (by decide) (by decide) sh.h_merge_root (by rfl) actual _).mpr
    exact ifGeTrue (Value.name rfl) (lit _ _ 54) (Nat.le_refl _) (Value.name rfl)
  | succ fuel' ih =>
    intro lvl rem cv h54 _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_merge_root (by rfl) actual _).mpr
    refine ifGeFalse (Value.name rfl) (lit _ _ 54) (by omega) ?_
    by_cases hr0 : rem = 0
    · subst hr0
      refine ifEqTrue (Value.name rfl) (lit _ _ 0) rfl ?_
      simp only [mergeRoot, beq_self_eq_true, ↓reduceIte]
      exact Value.name rfl
    · have hr0B : (rem == 0) = false := by simp [hr0]
      refine ifEqFalse (Value.name rfl) (lit _ _ 0) hr0 ?_
      by_cases hpar : rem % 2 = 0
      · refine ifEqTrue (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
        simp only [mergeRoot, hr0B, Bool.false_eq_true, ↓reduceIte, hpar, beq_self_eq_true]
        exact ih (lvl + 1) (rem / 2) cv (by omega)
          (.cons (Value.name rfl) (.cons (Value.name rfl)
            (.cons (divN (Value.name rfl) (lit _ _ 2) (by decide)) (.cons (addN (Value.name rfl) (lit _ _ 1)) .nil))))
      · have hev : (rem % 2 == 0) = false := by simp [hpar]
        refine ifEqFalse (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
        have hsl : stateSlot st lvl = st.slots lvl := by simp [stateSlot, show lvl < 54 by omega]
        by_cases hr1 : rem = 1
        · subst hr1
          refine ifEqTrue (Value.name rfl) (lit _ _ 1) rfl ?_
          simp only [mergeRoot, hr0B, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          rw [← hsl]
          exact slot_parent_gives sh msg st lvl cv 12 (by omega) (by decide)
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 12) .nil))))
        · have hr1B : (rem == 1) = false := by simp [hr1]
          refine ifEqFalse (Value.name rfl) (lit _ _ 1) hr1 ?_
          simp only [mergeRoot, hr0B, hev, hr1B, Bool.false_eq_true, ↓reduceIte]
          refine ih (lvl + 1) (rem / 2) ((operations msg).merge (st.slots lvl) cv 4) (by omega)
            (.cons ?_ (.cons (Value.name rfl)
              (.cons (divN (Value.name rfl) (lit _ _ 2) (by decide)) (.cons (addN (Value.name rfl) (lit _ _ 1)) .nil))))
          rw [← hsl]
          exact slot_parent_gives sh msg st lvl cv 4 (by omega) (by decide)
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil))))

theorem finish_carry_merge_gives {ds : List Def} (sh : CommonShape ds) (msg : List Nat)
    (st : StreamState CV) :
    ∀ fuel (lvl rem : Nat) (prev tcv : CV),
      lvl + fuel = 54 →
      Gives ds "finish_carry_merge" [cvVal prev, cvVal tcv, bytesVal (encodeState st), .int rem, .int lvl]
        (cvVal (finishCarryMerge (operations msg) st.slots prev tcv rem lvl fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl rem prev tcv h54 _ _ actual
    have hl : lvl = 54 := by omega
    subst hl
    apply (Value.call (by decide) (by decide) sh.h_finish_carry_merge (by rfl) actual _).mpr
    exact ifGeTrue (Value.name rfl) (lit _ _ 54) (Nat.le_refl _) (Value.name rfl)
  | succ fuel' ih =>
    intro lvl rem prev tcv h54 _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_finish_carry_merge (by rfl) actual _).mpr
    refine ifGeFalse (Value.name rfl) (lit _ _ 54) (by omega) ?_
    by_cases hpar : rem % 2 = 0
    · refine ifEqTrue (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
      by_cases hr0 : rem = 0
      · subst hr0
        refine ifEqTrue (Value.name rfl) (lit _ _ 0) rfl ?_
        simp only [finishCarryMerge, beq_self_eq_true, ↓reduceIte, operations]
        exact parent_value_gives sh prev tcv 12 (by decide)
          (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 12) .nil)))
      · have hr0B : (rem == 0) = false := by simp [hr0]
        refine ifEqFalse (Value.name rfl) (lit _ _ 0) hr0 ?_
        simp only [finishCarryMerge, hpar, beq_self_eq_true, ↓reduceIte, hr0B, Bool.false_eq_true]
        exact merge_root_gives sh msg st fuel' (lvl + 1) (rem / 2)
          ((operations msg).merge prev tcv 4) (by omega)
          (.cons (parent_value_gives sh prev tcv 4 (by decide)
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil))))
            (.cons (Value.name rfl)
              (.cons (divN (Value.name rfl) (lit _ _ 2) (by decide)) (.cons (addN (Value.name rfl) (lit _ _ 1)) .nil))))
    · have hev : (rem % 2 == 0) = false := by simp [hpar]
      refine ifEqFalse (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hpar ?_
      simp only [finishCarryMerge, hev, Bool.false_eq_true, ↓reduceIte]
      have hsl : stateSlot st lvl = st.slots lvl := by simp [stateSlot, show lvl < 54 by omega]
      refine ih (lvl + 1) (rem / 2) ((operations msg).merge (st.slots lvl) prev 4) tcv (by omega)
        (.cons ?_ (.cons (Value.name rfl) (.cons (Value.name rfl)
          (.cons (divN (Value.name rfl) (lit _ _ 2) (by decide)) (.cons (addN (Value.name rfl) (lit _ _ 1)) .nil)))))
      rw [← hsl]
      exact slot_parent_gives sh msg st lvl prev 4 (by omega) (by decide)
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (lit _ _ 4) .nil))))

theorem put_state_gives {ds : List Def} (sh : CommonShape ds)
    (st : StreamState CV) (car lb rb : CV) (tgt : Nat) :
    let st' : StreamState CV :=
      { slots := fun lvl => if lvl = tgt then car else if lvl < tgt then zeroCV else st.slots lvl,
        left64 := lb, right64 := rb }
    Gives ds "put_state"
      [bytesVal (encodeState st), bytesVal (serialize car), bytesVal (serialize lb), bytesVal (serialize rb), .int tgt]
      (bytesVal (encodeState st')) := by
  intro st' _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_put_state (by rfl) actual _).mpr
  have hser0 : ∀ i, i < 32 → (serialize zeroCV).getD i 0 = 0 := by
    intro i hi
    have h0 : serialize zeroCV = List.replicate 32 0 := rfl
    rw [h0]; simp only [List.getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]
  unfold encodeState
  apply buildBytes
  intro j hj
  have hj1792 : j < 1792 := hj
  apply (Value.call (by decide) (by decide) sh.h_put_state_byte (by rfl)
    (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
      (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))))) _).mpr
  by_cases h1728 : j < 1728
  · refine ifLtTrue (Value.name rfl) (lit _ _ 1728) h1728 ?_
    by_cases hlt : j < tgt * 32
    · refine ifLtTrue (Value.name rfl) (mulN (Value.name rfl) (lit _ _ 32)) hlt ?_
      have hdiv : j / 32 < tgt := by omega
      have hne : j / 32 ≠ tgt := by omega
      simp only [st', h1728, ↓reduceIte, hne, hdiv, hser0 (j % 32) (by omega)]
      exact lit _ _ 0
    · refine ifLtFalse (Value.name rfl) (mulN (Value.name rfl) (lit _ _ 32)) hlt ?_
      by_cases heq : j < tgt * 32 + 32
      · refine ifLtTrue (Value.name rfl)
            (addN (mulN (Value.name rfl) (lit _ _ 32)) (lit _ _ 32)) heq ?_
        have hdiv : j / 32 = tgt := by omega
        have hmod : j % 32 = j - tgt * 32 := by omega
        simp only [st', h1728, ↓reduceIte, hdiv, hmod]
        exact selectByte (Value.name rfl)
          (subN (Value.name rfl) (mulN (Value.name rfl) (lit _ _ 32)) (by omega))
          (by rw [serialize_length]; omega)
      · refine ifLtFalse (Value.name rfl)
            (addN (mulN (Value.name rfl) (lit _ _ 32)) (lit _ _ 32)) heq ?_
        have hne : j / 32 ≠ tgt := by omega
        have hnl : ¬ j / 32 < tgt := by omega
        have hget : (serialize (st.slots (j / 32))).getD (j % 32) 0 = (encodeState st).getD j 0 := by
          simp [encodeState, List.getD, hj1792, h1728]
        simp only [st', h1728, ↓reduceIte, hne, hnl, hget]
        exact selectByte (Value.name rfl) (Value.name rfl) (by rw [encodeState_len]; exact hj1792)
  · refine ifLtFalse (Value.name rfl) (lit _ _ 1728) h1728 ?_
    by_cases h1760 : j < 1760
    · refine ifLtTrue (Value.name rfl) (lit _ _ 1760) h1760 ?_
      simp only [st', h1728, h1760, ↓reduceIte]
      exact selectByte (Value.name rfl) (subN (Value.name rfl) (lit _ _ 1728) (by omega))
        (by rw [serialize_length]; omega)
    · refine ifLtFalse (Value.name rfl) (lit _ _ 1760) h1760 ?_
      simp only [st', h1728, h1760, ↓reduceIte]
      exact selectByte (Value.name rfl) (subN (Value.name rfl) (lit _ _ 1760) (by omega))
        (by rw [serialize_length]; omega)

/-- The only two ISA-specific hooks needed to bridge either arm64 NEON or x86-64 AVX-512. -/
structure SideAndTail (ds : List Def) (msg : List Nat) : Prop where
  h_l64 : ∀ k, (k + 1) * 131072 ≤ msg.length →
    Gives ds "block128_l64" [bytesVal ((msg.drop (k * 131072)).take 131072), .int k]
      (cvVal (serial (operations msg) (131072 * k) 65536 false))
  h_r64 : ∀ k, (k + 1) * 131072 ≤ msg.length →
    Gives ds "block128_r64" [bytesVal ((msg.drop (k * 131072)).take 131072), .int k]
      (cvVal (serial (operations msg) (131072 * k + 65536) 65536 false))
  h_tail : ∀ k tailLen (root : Bool),
    131072 * k + tailLen = msg.length → tailLen < 131072 →
    Gives ds "tail_cv_spec"
      [bytesVal ((msg.drop (131072 * k)).take tailLen), .int (128 * k), .int (rootFlag root)]
      (cvVal (serial (operations msg) (131072 * k) tailLen root))

theorem b3_state128_gives {ds : List Def} (sh : CommonShape ds)
    (msg : List Nat) (hsat : SideAndTail ds msg) :
    ∀ k, k * 131072 ≤ msg.length → k < 2 ^ 47 →
      ∃ st : StreamState CV, State128Inv (operations msg) k st ∧
        Gives ds "b3_state128" [bytesVal msg, .int k] (bytesVal (encodeState st)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨{ slots := fun _ => zeroCV, left64 := zeroCV, right64 := zeroCV }, Or.inl rfl, ?_⟩
    intro _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_b3_state128 (by rfl) actual _).mpr
    exact ifEqTrue (Value.name rfl) (lit _ _ 0) rfl (empty_state_gives sh .nil)
  | succ k ih =>
    intro hle hklt
    have hk_le : k * 131072 ≤ (k + 1) * 131072 := Nat.mul_le_mul_right 131072 (Nat.le_succ k)
    have hk_diff : (k + 1) * 131072 - k * 131072 = 131072 := by rw [Nat.succ_mul, Nat.add_sub_cancel_left]
    obtain ⟨st, hinv, hst_gives⟩ := ih (Nat.le_trans hk_le hle) (Nat.lt_of_succ_lt hklt)
    let l64 := serial (operations msg) (131072 * k) 65536 false
    let r64 := serial (operations msg) (131072 * k + 65536) 65536 false
    let st' := stepState128 (operations msg) zeroCV st k l64 r64
    have hinv' : State128Inv (operations msg) (k + 1) st' :=
      stepState128_inv (operations msg) zeroCV st k l64 r64 (by omega) hinv rfl rfl
    refine ⟨st', hinv', ?_⟩
    intro _ _ actual
    apply (Value.call (by decide) (by decide) sh.h_b3_state128 (by rfl) actual _).mpr
    refine ifEqFalse (Value.name rfl) (lit _ _ 0) (by omega) ?_
    let carCV : CV := if k = 0 then zeroCV
      else carryWalk (operations msg) st.slots ((operations msg).merge st.left64 st.right64 4) (k - 1) 7 47
    let tgt : Nat := if k = 0 then 54 else targetLvl (k - 1) 7 47
    let stNext : StreamState CV :=
      { slots := fun lvl => if lvl = tgt then carCV else if lvl < tgt then zeroCV else st.slots lvl,
        left64 := l64, right64 := r64 }
    have hsteq : encodeState st' = encodeState stNext := by
      by_cases hk0 : k = 0
      · subst hk0
        unfold encodeState
        apply List.map_congr_left
        intro j hj
        have hjlt : j < 1792 := List.mem_range.mp hj
        by_cases h1728 : j < 1728
        · have hd : j / 32 < 54 := by omega
          have hne : j / 32 ≠ 54 := by omega
          simp [st', stNext, stepState128, tgt, h1728, hd, hne]
        · simp [st', stNext, stepState128, h1728]
      · simp [st', stNext, stepState128, carCV, tgt, hk0]
    rw [hsteq]
    have hstore : Gives ds "store128_spec"
        [bytesVal (encodeState st), bytesVal (serialize carCV), bytesVal (serialize l64), bytesVal (serialize r64), .int k]
        (bytesVal (encodeState stNext)) := by
      intro _ _ actS
      apply (Value.call (by decide) (by decide) sh.h_store128_spec (by rfl) actS _).mpr
      refine put_state_gives sh st carCV l64 r64 tgt
        (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons ?_ .nil)))))
      apply (Value.call (by decide) (by decide) sh.h_step128_tgt (by rfl) (.cons (Value.name rfl) .nil) _).mpr
      by_cases hk0 : k = 0
      · subst hk0
        exact ifEqTrue (Value.name rfl) (lit _ _ 0) rfl (lit _ _ 54)
      · refine ifEqFalse (Value.name rfl) (lit _ _ 0) hk0 ?_
        simp only [tgt, hk0, ↓reduceIte]
        exact target_lvl_gives sh 47 7 (k - 1) (by decide)
          (.cons (subN (Value.name rfl) (lit _ _ 1) (by omega)) (.cons (lit _ _ 7) .nil))
    have hcarry : Gives ds "carry_prev_spec" [bytesVal (encodeState st), .int k] (cvVal carCV) := by
      intro _ _ actC
      apply (Value.call (by decide) (by decide) sh.h_carry_prev_spec (by rfl) actC _).mpr
      by_cases hk0 : k = 0
      · subst hk0
        refine ifEqTrue (Value.name rfl) (lit _ _ 0) rfl ?_
        simp only [carCV, ↓reduceIte]
        exact ⟨4, rfl⟩
      · refine ifEqFalse (Value.name rfl) (lit _ _ 0) hk0 ?_
        simp only [carCV, hk0, ↓reduceIte]
        refine carry_cv_gives sh msg st 47 7 (k - 1) ((operations msg).merge st.left64 st.right64 4) (by decide)
          (.cons ?_ (.cons (Value.name rfl) (.cons (subN (Value.name rfl) (lit _ _ 1) (by omega)) (.cons (lit _ _ 7) .nil))))
        have h54 : st.left64 = stateSlot st 54 := rfl
        have h55 : st.right64 = stateSlot st 55 := rfl
        rw [h54, h55]
        refine slot_parent_gives sh msg st 54 (stateSlot st 55) 4 (by decide) (by decide)
          (.cons (Value.name rfl) (.cons (lit _ _ 54) (.cons ?_ (.cons (lit _ _ 4) .nil))))
        rw [cvVal, ← wordsOfBytes_CV]
        exact wordsCall (slot_bytes_gives sh st 55 (by decide) (.cons (Value.name rfl) (.cons (lit _ _ 55) .nil)))
          (by rw [serialize_length]) (serialize_lt256 _)
    have hside0 : Gives ds "side64_spec" [bytesVal ((msg.drop (k * 131072)).take 131072), .int k, .int 0] (cvVal l64) := by
      intro _ _ act0
      apply (Value.call (by decide) (by decide) sh.h_side64_spec (by rfl) act0 _).mpr
      exact ifEqTrue (Value.name rfl) (lit _ _ 0) rfl
        (hsat.h_l64 k hle (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))
    have hside1 : Gives ds "side64_spec" [bytesVal ((msg.drop (k * 131072)).take 131072), .int k, .int 1] (cvVal r64) := by
      intro _ _ act1
      apply (Value.call (by decide) (by decide) sh.h_side64_spec (by rfl) act1 _).mpr
      exact ifEqFalse (Value.name rfl) (lit _ _ 0) (by decide)
        (hsat.h_r64 k hle (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)))
    have hsub : ∀ env, env.lookup "k" = some (.int (k + 1)) → Num ds env (.bin "-" (.name "k") (.num 1)) k := by
      intro env hlk
      have h1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have h2 : Num ds env (.bin "-" (.name "k") (.num 1)) ((k + 1) - 1) :=
        subN (Value.name (defs := ds) hlk) (lit ds env 1) h1
      simpa only [Nat.add_sub_cancel] using h2
    refine hstore (.cons ?_ (.cons (bytesOfCV (hcarry (.cons ?_ (.cons (hsub _ rfl) .nil))))
      (.cons (bytesOfCV (hside0 (.cons ?_ (.cons (hsub _ rfl) (.cons (lit _ _ 0) .nil)))))
      (.cons (bytesOfCV (hside1 (.cons ?_ (.cons (hsub _ rfl) (.cons (lit _ _ 1) .nil)))))
      (.cons (hsub _ rfl) .nil)))))
    · exact hst_gives (.cons (Value.name rfl) (.cons (hsub _ rfl) .nil))
    · exact hst_gives (.cons (Value.name rfl) (.cons (hsub _ rfl) .nil))
    · exact sliceBytesLen (Value.name rfl) (mulN (hsub _ rfl) (lit _ _ 131072)) (mulN (Value.name rfl) (lit _ _ 131072))
        hk_le hle hk_diff
    · exact sliceBytesLen (Value.name rfl) (mulN (hsub _ rfl) (lit _ _ 131072)) (mulN (Value.name rfl) (lit _ _ 131072))
        hk_le hle hk_diff

private theorem finish128_spec_gives {ds : List Def} (sh : CommonShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hsat : SideAndTail ds msg)
    (k : Nat) (st : StreamState CV) (tailLen : Nat)
    (htot : 131072 * k + tailLen = msg.length) (htl : tailLen < 131072) (hklt : k < 2 ^ 47)
    (hinv : State128Inv (operations msg) k st) :
    Gives ds "finish128_spec"
      [bytesVal (encodeState st), bytesVal ((msg.drop (131072 * k)).take tailLen), .int k]
      (cvVal (serial (operations msg) 0 msg.length true)) := by
  intro _ _ act'
  apply (Value.call (by decide) (by decide) sh.h_finish128_spec (by rfl) act' _).mpr
  have hblen : ((msg.drop (131072 * k)).take tailLen).length = tailLen := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    refine ifEqTrue (Value.name rfl) (lit _ _ 0) rfl ?_
    have htl_eq : tailLen = msg.length := by omega
    have hbuf : (msg.drop (131072 * 0)).take tailLen = msg := by
      rw [Nat.mul_zero, List.drop_zero, htl_eq, List.take_length]
    by_cases h64 : tailLen ≤ 64
    · refine ifLeTrue (lenBytes (Value.name rfl)) (lit _ _ 64) (by rw [hblen]; exact h64) ?_
      refine small_gives sh msg hb (by omega) (.cons ?_ .nil)
      exact Value.name (by change some (bytesVal ((msg.drop (131072 * 0)).take tailLen)) = some (bytesVal msg); rw [hbuf])
    · refine ifLeFalse (lenBytes (Value.name rfl)) (lit _ _ 64) (by rw [hblen]; exact h64) ?_
      rw [← htl_eq]
      exact hsat.h_tail 0 tailLen true htot htl
        (.cons (Value.name rfl) (.cons (lit _ _ 0) (.cons (lit _ _ 8) .nil)))
  · refine ifEqFalse (Value.name rfl) (lit _ _ 0) hk0 ?_
    have hfin := finishState128_eq_serial (operations msg) st k tailLen
      (serial (operations msg) (131072 * k) tailLen false) hklt htl hinv
      ⟨fun h0 => absurd h0 hk0, fun _ _ => rfl⟩
    rw [htot] at hfin
    rw [← hfin]
    unfold finishState128
    simp only [hk0, ↓reduceIte]
    have h54 : st.left64 = stateSlot st 54 := rfl
    have h55 : st.right64 = stateSlot st 55 := rfl
    by_cases htl0 : tailLen = 0
    · subst htl0
      refine ifEqTrue (lenBytes (Value.name rfl)) (lit _ _ 0) hblen ?_
      simp only [↓reduceIte]
      by_cases hk1 : k = 1
      · subst hk1
        refine ifEqTrue (Value.name rfl) (lit _ _ 1) rfl ?_
        simp only [↓reduceIte]
        rw [h54, h55]
        refine slot_parent_gives sh msg st 54 (stateSlot st 55) 12 (by decide) (by decide)
          (.cons (Value.name rfl) (.cons (lit _ _ 54) (.cons ?_ (.cons (lit _ _ 12) .nil))))
        unfold cvVal; rw [← wordsOfBytes_CV (cv := stateSlot st 55)]
        exact wordsCall (slot_bytes_gives sh st 55 (by decide) (.cons (Value.name rfl) (.cons (lit _ _ 55) .nil)))
          (by rw [serialize_length]) (serialize_lt256 _)
      · refine ifEqFalse (Value.name rfl) (lit _ _ 1) hk1 ?_
        simp only [hk1, ↓reduceIte]
        refine bindVal (v := cvVal ((operations msg).merge st.left64 st.right64 4)) ?_ ?_
        · rw [h54, h55]
          refine slot_parent_gives sh msg st 54 (stateSlot st 55) 4 (by decide) (by decide)
            (.cons (Value.name rfl) (.cons (lit _ _ 54) (.cons ?_ (.cons (lit _ _ 4) .nil))))
          unfold cvVal; rw [← wordsOfBytes_CV (cv := stateSlot st 55)]
          exact wordsCall (slot_bytes_gives sh st 55 (by decide) (.cons (Value.name rfl) (.cons (lit _ _ 55) .nil)))
            (by rw [serialize_length]) (serialize_lt256 _)
        · exact merge_root_gives sh msg st 47 7 (k - 1) ((operations msg).merge st.left64 st.right64 4) (by decide)
            (.cons (Value.name rfl) (.cons (Value.name rfl)
              (.cons (subN (Value.name rfl) (lit _ _ 1) (by omega)) (.cons (lit _ _ 7) .nil))))
    · refine ifEqFalse (lenBytes (Value.name rfl)) (lit _ _ 0) (by rw [hblen]; exact htl0) ?_
      simp only [htl0, ↓reduceIte]
      refine bindVal (v := cvVal ((operations msg).merge st.left64 st.right64 4)) ?_ ?_
      · rw [h54, h55]
        refine slot_parent_gives sh msg st 54 (stateSlot st 55) 4 (by decide) (by decide)
          (.cons (Value.name rfl) (.cons (lit _ _ 54) (.cons ?_ (.cons (lit _ _ 4) .nil))))
        unfold cvVal; rw [← wordsOfBytes_CV (cv := stateSlot st 55)]
        exact wordsCall (slot_bytes_gives sh st 55 (by decide) (.cons (Value.name rfl) (.cons (lit _ _ 55) .nil)))
          (by rw [serialize_length]) (serialize_lt256 _)
      · refine bindVal (v := cvVal (serial (operations msg) (131072 * k) tailLen false)) ?_ ?_
        · exact hsat.h_tail k tailLen false htot htl
            (.cons (Value.name rfl) (.cons (mulN (lit _ _ 128) (Value.name rfl)) (.cons (lit _ _ 0) .nil)))
        · exact finish_carry_merge_gives sh msg st 47 7 (k - 1)
            ((operations msg).merge st.left64 st.right64 4)
            (serial (operations msg) (131072 * k) tailLen false) (by decide)
            (.cons (Value.name rfl) (.cons (Value.name rfl) (.cons (Value.name rfl)
              (.cons (subN (Value.name rfl) (lit _ _ 1) (by omega)) (.cons (lit _ _ 7) .nil)))))

theorem b3_hash_gives {ds : List Def} (sh : CommonShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hmsg : msg.length < 2 ^ 64)
    (hsat : SideAndTail ds msg) :
    Gives ds "b3_hash" [bytesVal msg] (cvVal (serial (operations msg) 0 msg.length true)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_b3_hash (by rfl) actual _).mpr
  by_cases hlt : msg.length < 131072
  · refine ifLtTrue (lenBytes (Value.name rfl)) (lit _ _ 131072) hlt ?_
    obtain ⟨st0, hinv0, hst0⟩ := b3_state128_gives sh msg hsat 0 (Nat.zero_le _) (by decide)
    refine finish128_spec_gives sh msg hb hsat 0 st0 msg.length (by omega) hlt (by decide) hinv0
      (.cons (hst0 (.cons (Value.name rfl) (.cons (lit _ _ 0) .nil))) (.cons ?_ (.cons (lit _ _ 0) .nil)))
    simp only [Nat.mul_zero]
    exact sliceBytesLen (Value.name rfl) (lit _ _ 0) (lenBytes (Value.name rfl))
      (Nat.zero_le _) (Nat.le_refl _) (Nat.sub_zero _)
  · refine ifLtFalse (lenBytes (Value.name rfl)) (lit _ _ 131072) hlt ?_
    let k := msg.length / 131072
    have hklt : k < 2 ^ 47 := Nat.div_lt_of_lt_mul (by omega)
    have hkle : k * 131072 ≤ msg.length := by rw [Nat.mul_comm]; exact Nat.mul_div_le msg.length 131072
    have htot : 131072 * k + (msg.length - 131072 * k) = msg.length := by
      have : 131072 * k ≤ msg.length := Nat.mul_div_le msg.length 131072; omega
    have hrem : msg.length - 131072 * k < 131072 := by
      have := Nat.mod_lt msg.length (show 0 < 131072 by decide)
      have := Nat.div_add_mod msg.length 131072
      omega
    refine bindVal (v := .int k) (divN (lenBytes (Value.name rfl)) (lit _ _ 131072) (by decide)) ?_
    obtain ⟨stk, hinvk, hstk⟩ := b3_state128_gives sh msg hsat k hkle hklt
    refine finish128_spec_gives sh msg hb hsat k stk (msg.length - 131072 * k) htot hrem hklt hinvk
      (.cons (hstk (.cons (Value.name rfl) (.cons (Value.name rfl) .nil))) (.cons ?_ (.cons (Value.name rfl) .nil)))
    have hmul : 131072 * k = k * 131072 := Nat.mul_comm ..
    rw [hmul]
    exact sliceBytesLen (Value.name rfl) (mulN (Value.name rfl) (lit _ _ 131072)) (lenBytes (Value.name rfl))
      hkle (Nat.le_refl _) rfl

/-! ## 4. Lowercase Hex Formatting & Top-Level Output Expression -/

theorem hex_digit_gives {ds : List Def} (sh : CommonShape ds) (n : Nat) (hn : n < 16) :
    Gives ds "hex_digit" [.int n] (.int (FastBlakeModel.hexDigit n)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_hex_digit (by rfl) actual _).mpr
  by_cases h10 : n < 10
  · refine ifLtTrue (Value.name rfl) (lit _ _ 10) h10 ?_
    simp only [FastBlakeModel.hexDigit, h10, ↓reduceIte]
    rw [← Nat.mod_eq_of_lt (show 48 + n < 256 by omega)]
    exact remN (addN (lit _ _ 48) (Value.name rfl)) (lit _ _ 256) (by decide)
  · refine ifLtFalse (Value.name rfl) (lit _ _ 10) h10 ?_
    simp only [FastBlakeModel.hexDigit, h10, ↓reduceIte]
    rw [← Nat.mod_eq_of_lt (show 87 + n < 256 by omega)]
    exact remN (addN (lit _ _ 87) (Value.name rfl)) (lit _ _ 256) (by decide)

theorem hex64_nl_gives {ds : List Def} (sh : CommonShape ds)
    (d : List Nat) (hdlen : d.length = 32) (hdb : ∀ b ∈ d, b < 256) :
    Gives ds "hex64_nl" [bytesVal d] (bytesVal (hex64Nl d)) := by
  intro _ _ actual
  apply (Value.call (by decide) (by decide) sh.h_hex64_nl (by rfl) actual _).mpr
  unfold hex64Nl
  apply buildBytes
  intro i hi
  have hi65 : i < 65 := hi
  apply (Value.call (by decide) (by decide) sh.h_hex64_byte (by rfl)
    (.cons (Value.name rfl) (.cons (Value.name rfl) .nil)) _).mpr
  by_cases h64 : i = 64
  · subst h64
    exact ifEqTrue (Value.name rfl) (lit _ _ 64) rfl (lit _ _ 10)
  · have h64B : (i == 64) = false := by simp [h64]
    refine ifEqFalse (Value.name rfl) (lit _ _ 64) h64 ?_
    have hd_lt : i / 2 < d.length := by omega
    have hb_lt : d.getD (i / 2) 0 < 256 := by
      simp only [List.getD, List.getElem?_eq_getElem hd_lt, Option.getD_some]
      exact hdb _ (List.getElem_mem hd_lt)
    by_cases hev : i % 2 = 0
    · refine ifEqTrue (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hev ?_
      simp only [h64B, Bool.false_eq_true, ↓reduceIte, hev, beq_self_eq_true]
      exact hex_digit_gives sh (d.getD (i / 2) 0 / 16) (by omega)
        (.cons (divN (selectByte (Value.name rfl) (divN (Value.name rfl) (lit _ _ 2) (by decide)) hd_lt)
          (lit _ _ 16) (by decide)) .nil)
    · have hevB : (i % 2 == 0) = false := by simp [hev]
      refine ifEqFalse (remN (Value.name rfl) (lit _ _ 2) (by decide)) (lit _ _ 0) hev ?_
      simp only [h64B, hevB, Bool.false_eq_true, ↓reduceIte]
      exact hex_digit_gives sh (d.getD (i / 2) 0 % 16) (by omega)
        (.cons (remN (selectByte (Value.name rfl) (divN (Value.name rfl) (lit _ _ 2) (by decide)) hd_lt)
          (lit _ _ 16) (by decide)) .nil)

def outExpr : SExpr :=
  .call "hex64_nl" (.cons (.call "bytes_of" (.cons (.call "b3_hash" (.cons (.name "stdin") .nil)) .nil)) .nil)

theorem outExpr_gives {ds : List Def} (sh : CommonShape ds)
    (msg : List Nat) (hb : ∀ b ∈ msg, b < 256) (hmsg : msg.length < 2 ^ 64)
    (hsat : SideAndTail ds msg) :
    Value ds [("stdin", bytesVal msg)] outExpr (bytesVal (b3stdinOutput msg)) := by
  exact hex64_nl_gives sh (digest msg) (serialize_length _) (serialize_lt256 _)
    (.cons (bytesOfCV (b3_hash_gives sh msg hb hmsg hsat (.cons (Value.name rfl) .nil))) .nil)

end FastB3Common
