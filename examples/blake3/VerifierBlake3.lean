import Specified
import Blake3

/-!
# The IDs that the verifier in Lean gives are BLAKE3 hashes as specified

`accord-verify-lean` finds the ID of a contract with a BLAKE3 of its own, `proof-core/Blake3.lean`. `hash_eq` says that it is the specified one, for every
file: the number whose 52 letters and digits are the ID is that of the 32 bytes of the specified hash, the first byte the highest.
-/

namespace VerifierBlake3
open Specified

theorem mix_eq (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : a ≠ d) (n4 : b ≠ c) (n5 : b ≠ d) (n6 : c ≠ d) :
    Ode.Blake3.mix v.toArray a b c d x y = (Blake3.G v a b c d x y).toArray := by
  obtain ⟨ga, gb, gc, gd, rest⟩ := G_at v x y n1 n2 n3 n4 n5 n6
  have at_ (i : Fin 16) : v.toArray[i.val]! = v[i] := by rw [getElem!_pos v.toArray i.val (by simp)]; simp
  unfold Ode.Blake3.mix
  simp only [at_]
  apply Array.ext (by simp)
  intro i h1 h2
  obtain ⟨k, rfl⟩ : ∃ k : Fin 16, k.val = i := ⟨⟨i, by simpa using h2⟩, rfl⟩
  rw [show (Blake3.G v a b c d x y).toArray[k.val] = (Blake3.G v a b c d x y)[k] by simp]
  have set_ (xs : Array UInt32) (j : Fin 16) (u : UInt32) (n : xs.size = 16) (h) : (xs.set! j.val u)[k.val]'h = if j = k then u else xs[k.val]'(by omega) := by
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds (show k.val < xs.size by omega), Fin.val_inj]
  rw [set_ _ _ _ (by simp), set_ _ _ _ (by simp), set_ _ _ _ (by simp), set_ _ _ _ (by simp)]
  by_cases ed : d = k
  · subst ed; rw [ite_eq_left rfl, gd]; rfl
  rw [ite_eq_right ed]
  by_cases ec : c = k
  · subst ec; rw [ite_eq_left rfl, gc]; rfl
  rw [ite_eq_right ec]
  by_cases eb : b = k
  · subst eb; rw [ite_eq_left rfl, gb]; rfl
  rw [ite_eq_right eb]
  by_cases ea : a = k
  · subst ea; rw [ite_eq_left rfl, ga]; rfl
  rw [ite_eq_right ea, rest k (Ne.symm ea) (Ne.symm eb) (Ne.symm ec) (Ne.symm ed)]
  simp

theorem round_eq (v m : Vector UInt32 16) : Ode.Blake3.round v.toArray m.toArray = (turn v m).toArray := by
  have at_ (i : Fin 16) : m.toArray[i.val]! = m[i] := by rw [getElem!_pos m.toArray i.val (by simp)]; simp
  have g (v : Vector UInt32 16) (i : Fin 8) (a b c d : Fin 16) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : a ≠ d) (n4 : b ≠ c) (n5 : b ≠ d) (n6 : c ≠ d) :
      Ode.Blake3.mix v.toArray a b c d m.toArray[2 * i.val]! m.toArray[2 * i.val + 1]! = (Blake3.G v a b c d m[(⟨2 * i.val, by omega⟩ : Fin 16)] m[(⟨2 * i.val + 1, by omega⟩ : Fin 16)]).toArray := by
    rw [at_ ⟨2 * i.val, by omega⟩, at_ ⟨2 * i.val + 1, by omega⟩, mix_eq v a b c d _ _ n1 n2 n3 n4 n5 n6]
  unfold Ode.Blake3.round
  dsimp only
  have g0 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 0 4 8 12 m.toArray[2 * 0]! m.toArray[2 * 0 + 1]! = (Blake3.G v 0 4 8 12 m[0] m[1]).toArray :=
    g v 0 0 4 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 1 5 9 13 m.toArray[2 * 1]! m.toArray[2 * 1 + 1]! = (Blake3.G v 1 5 9 13 m[2] m[3]).toArray :=
    g v 1 1 5 9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 2 6 10 14 m.toArray[2 * 2]! m.toArray[2 * 2 + 1]! = (Blake3.G v 2 6 10 14 m[4] m[5]).toArray :=
    g v 2 2 6 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g3 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 3 7 11 15 m.toArray[2 * 3]! m.toArray[2 * 3 + 1]! = (Blake3.G v 3 7 11 15 m[6] m[7]).toArray :=
    g v 3 3 7 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g4 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 0 5 10 15 m.toArray[2 * 4]! m.toArray[2 * 4 + 1]! = (Blake3.G v 0 5 10 15 m[8] m[9]).toArray :=
    g v 4 0 5 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g5 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 1 6 11 12 m.toArray[2 * 5]! m.toArray[2 * 5 + 1]! = (Blake3.G v 1 6 11 12 m[10] m[11]).toArray :=
    g v 5 1 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g6 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 2 7 8 13 m.toArray[2 * 6]! m.toArray[2 * 6 + 1]! = (Blake3.G v 2 7 8 13 m[12] m[13]).toArray :=
    g v 6 2 7 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g7 (v : Vector UInt32 16) : Ode.Blake3.mix v.toArray 3 4 9 14 m.toArray[2 * 7]! m.toArray[2 * 7 + 1]! = (Blake3.G v 3 4 9 14 m[14] m[15]).toArray :=
    g v 7 3 4 9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  rfl

theorem sixteen (v : Vector UInt32 16) : ∃ a b c d e f g h i j k l m n o p, v = #v[a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] :=
  ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15], by
    obtain ⟨⟨l⟩, e⟩ := v
    match l, e with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl⟩

theorem eight (v : Vector UInt32 8) : ∃ a b c d e f g h, v = #v[a, b, c, d, e, f, g, h] :=
  ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], by
    obtain ⟨⟨l⟩, e⟩ := v
    match l, e with
    | [_, _, _, _, _, _, _, _], _ => rfl⟩

/-- A node of the verifier's tree that is one of the specification's. -/
structure Is (n : Ode.Blake3.Node) (m : Blake3.Node) : Prop where
  cv : n.cv = m.h.toArray
  block : n.block = m.m.toArray
  counter : n.counter.toUInt64 = m.t
  len : UInt32.ofNat n.len = m.len
  flags : n.flags = m.flags

/-- Two lists of words are the same if they have the same word at every place. -/
theorem same {k : Nat} (f : Nat → UInt32) (v : Vector UInt32 k) (e : ∀ i : Fin k, f i.val = v[i]) : (Array.range k).map f = v.toArray :=
  Array.ext (by simp) fun i h1 h2 => by simp only [Array.getElem_map, Array.getElem_range]; exact e ⟨i, by simpa using h2⟩

theorem order_eq (m : Vector UInt32 16) : (Ode.Blake3.order.map fun i => m.toArray[i]!) = (Blake3.PERMUTE m).toArray := by
  have o : ∀ i : Fin 16, Ode.Blake3.order[i.val]'i.isLt = Blake3.PERMUTATION[i].val := by decide
  refine Array.ext (by simp [Ode.Blake3.order]) fun i h1 h2 => ?_
  have hi : i < 16 := by simpa using h2
  rw [Array.getElem_map, show Ode.Blake3.order[i] = _ from o ⟨i, hi⟩]
  simp [Blake3.PERMUTE]

theorem rounds_eq : ∀ (l : List Nat) (v m : Vector UInt32 16),
    (l.foldl (fun (x : Array UInt32 × Array UInt32) _ => (Ode.Blake3.round x.1 x.2, Ode.Blake3.order.map fun i => x.2[i]!)) (v.toArray, m.toArray)).1 = (turns l.length v m).toArray
  | [], _, _ => rfl
  | _ :: l, v, m => by rw [List.foldl_cons, List.length_cons, turns]; dsimp only; rw [round_eq, order_eq]; exact rounds_eq l _ _

/-- What a node gives: its chaining value, or as the root the first half of the first output. -/
theorem out_eq {n : Ode.Blake3.Node} {m : Blake3.Node} (e : Is n m) (r : Bool) :
    n.out r = (Blake3.first8 (Blake3.BLAKE3_COMPRESS m.h m.m m.t m.len (m.flags ||| rootBit r))).toArray := by
  have f : (if r then n.flags ||| 8 else n.flags) = m.flags ||| rootBit r := by
    rw [e.flags]; cases r
    · apply UInt32.toNat_inj.mp; simp [rootBit]
    · rfl
  have low : UInt32.ofNat n.counter = Blake3.low m.t := by rw [← e.counter]; apply UInt32.toNat_inj.mp; simp [Blake3.low, Nat.toUInt64]
  have high : UInt32.ofNat (n.counter / 4294967296) = Blake3.high m.t := by
    rw [← e.counter]; apply UInt32.toNat_inj.mp; simp [Blake3.high, Nat.toUInt64, Nat.shiftRight_eq_div_pow]; omega
  have b : n.cv ++ Ode.Blake3.iv.extract 0 4 ++ #[UInt32.ofNat n.counter, UInt32.ofNat (n.counter / 4294967296), UInt32.ofNat n.len, if r then n.flags ||| 8 else n.flags] =
      (begin_ m.h m.t m.len (m.flags ||| rootBit r)).toArray := by
    rw [f, low, high, e.len, e.cv]
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, h⟩ := eight m.h
    rw [h]; rfl
  have last (v : Vector UInt32 16) : ((Array.range 8).map fun i => v.toArray[i]! ^^^ v.toArray[i + 8]!) = (Blake3.first8 (end_ v m.h)).toArray := by
    refine same _ _ fun i => ?_
    have e := (folds_at m.h (List.finRange 8) v i (List.nodup_finRange 8)).1
    rw [last_eq, ite_eq_left (List.mem_finRange i)] at e
    simp only [Blake3.first8, Fin.getElem_fin, Vector.getElem_ofFn]
    refine Eq.trans ?_ e.symm
    rw [getElem!_pos v.toArray i.val (by simp; omega), getElem!_pos v.toArray (i.val + 8) (by simp; omega)]
    simp [Blake3.lo, Blake3.hi]
  unfold Ode.Blake3.Node.out
  dsimp only
  rw [b, e.block, compress_is]
  exact (congrArg (fun a : Array UInt32 => (Array.range 8).map fun i => a[i]! ^^^ a[i + 8]!) (rounds_eq (List.range 7) _ m.m)).trans (last _)

/-- A byte of a part of a file; past the end of the part it is zero. -/
theorem get_part (b : ByteArray) (a e k : Nat) (h : e ≤ b.size) : (b.extract a e).get! k = if k < e - a then b.get! (a + k) else 0 := by
  have g : ∀ (b : ByteArray) k, b.get! k = (b.data[k]?).getD 0 := fun b k => by
    simp only [ByteArray.get!, getElem!_def]; cases b.data[k]? <;> rfl
  rw [g, g, ByteArray.data_extract, Array.getElem?_extract, show b.data.size = b.size from rfl, Nat.min_eq_left h]
  split <;> rfl

theorem words_eq (b : ByteArray) (a n j : Nat) (h : a + n ≤ b.size) (le : 64 * j ≤ n) :
    Ode.Blake3.words b (a + 64 * j) (min 64 (n - 64 * j)) = (Blake3.wordsLE (b.extract a (a + n)) (64 * j) 16).toArray := by
  refine same _ _ fun i => ?_
  obtain ⟨i, hi⟩ := i
  have byte (k : Nat) (hk : k < 4) : (if 4 * i + k < min 64 (n - 64 * j) then UInt32.ofNat (b.get! (a + 64 * j + (4 * i + k))).toNat else 0) =
      ((b.extract a (a + n)).get! (64 * j + 4 * i + k)).toUInt32 := by
    rw [get_part b _ _ _ h]
    by_cases c : 64 * j + 4 * i + k < a + n - a
    · rw [ite_eq_left c, ite_eq_left (by omega), show a + 64 * j + (4 * i + k) = a + (64 * j + 4 * i + k) by omega]
      apply UInt32.toNat_inj.mp; simp
    · rw [ite_eq_right c, ite_eq_right (by omega)]; rfl
  simp only [Blake3.wordsLE, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [show ∀ x y, (if 4 * i < x then y else 0 : UInt32) = if 4 * i + 0 < x then y else 0 from fun _ _ => rfl, show a + 64 * j + 4 * i = a + 64 * j + (4 * i + 0) from rfl, byte 0 (by omega), byte 1 (by omega), byte 2 (by omega), byte 3 (by omega)]
  have z : ∀ x : UInt32, x <<< (8 * 0).toUInt32 = x := fun x => by apply UInt32.toNat_inj.mp; simp
  rw [z]; rfl

/-- Block `k` of a chunk of `n` bytes, with the chaining value of the blocks before it. -/
def blockNode (b : ByteArray) (i n : Nat) (cv : Array UInt32) (k : Nat) : Ode.Blake3.Node where
  cv := cv
  block := Ode.Blake3.words b (1024 * i + 64 * k) (min 64 (n - 64 * k))
  counter := i
  len := min 64 (n - 64 * k)
  flags := (if k == 0 then 1 else 0) ||| (if k + 1 == (n - 1) / 64 + 1 then 2 else 0)

/-- **A chunk.** -/
theorem chunk_eq (b : ByteArray) (i n e : Nat) (le : n ≤ 1024) (h_ : 1024 * i + n ≤ b.size) (he : min e b.size = 1024 * i + n) :
    Is (Ode.Blake3.chunk b (1024 * i) n i) (Blake3.chunkNode Blake3.IV 0 (b.extract (1024 * i) e) i) := by
  have ex : b.extract (1024 * i) e = b.extract (1024 * i) (1024 * i + n) := by
    apply ByteArray.ext; rw [ByteArray.data_extract, ByteArray.data_extract]
    apply Array.ext_getElem?; intro k
    rw [Array.getElem?_extract, Array.getElem?_extract, show b.data.size = b.size from rfl, he, Nat.min_eq_left h_]
  have sz : (b.extract (1024 * i) (1024 * i + n)).size = n := by rw [ByteArray.size_extract]; omega
  obtain ⟨c, hc⟩ : ∃ c, c = b.extract (1024 * i) (1024 * i + n) := ⟨_, rfl⟩
  rw [ex, ← hc, chunk_node c i n (hc ▸ sz)]
  have blocks : max 1 ((n + 63) / 64) = (n - 1) / 64 + 1 := by omega
  have f (k : Nat) : ((if k == 0 then 1 else 0) ||| (if k + 1 == (n - 1) / 64 + 1 then 2 else 0) : UInt32) = flagsOf ((n - 1) / 64) k := by
    unfold flagsOf; simp only [beq_iff_eq]; split <;> split <;> rfl
  have node (h : Vector UInt32 8) (k : Nat) (hk : k ≤ (n - 1) / 64) :
      Is (blockNode b i n h.toArray k)
        { h := h, m := Blake3.wordsLE c (64 * k) 16, t := i.toUInt64, len := (min 64 (n - 64 * k)).toUInt32, flags := flagsOf ((n - 1) / 64) k } :=
    ⟨rfl, by rw [hc]; exact words_eq b _ n k h_ (by omega), rfl, rfl, f k⟩
  have before : ∀ k, k ≤ (n - 1) / 64 → (List.range k).foldl (fun cv k => (blockNode b i n cv k).out false) Ode.Blake3.iv =
      ((List.range' 0 k).foldl (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE c (64 * j) 16) i.toUInt64 64 (flagsOf ((n - 1) / 64) j))) Blake3.IV).toArray := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), out_eq (node _ k (by omega)), List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, no_root,
        Nat.zero_add, show min 64 (n - 64 * k) = 64 by omega]
      rfl
  have same : Ode.Blake3.chunk b (1024 * i) n i = blockNode b i n ((List.range ((n - 1) / 64)).foldl (fun cv k => (blockNode b i n cv k).out false) Ode.Blake3.iv) ((n - 1) / 64) := by
    unfold Ode.Blake3.chunk; dsimp only; rw [blocks]; rfl
  rw [same, before _ (Nat.le_refl _)]
  have last := node ((List.range' 0 ((n - 1) / 64)).foldl (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE c (64 * j) 16) i.toUInt64 64 (flagsOf ((n - 1) / 64) j))) Blake3.IV) _ (Nat.le_refl _)
  rw [show min 64 (n - 64 * ((n - 1) / 64)) = n - 64 * ((n - 1) / 64) by omega] at last
  exact last

/-- The chunks of a file, as the specification makes them. -/
def chunksOf (b : ByteArray) : Array Blake3.Node :=
  (Array.range (max 1 ((b.size + 1023) / 1024))).map fun i => Blake3.chunkNode Blake3.IV 0 (b.extract (1024 * i) (1024 * (i + 1))) i

theorem parent_eq {l r : Ode.Blake3.Node} {l' r' : Blake3.Node} (hl : Is l l') (hr : Is r r') :
    Is { cv := Ode.Blake3.iv, block := l.out false ++ r.out false, counter := 0, len := 64, flags := 4 } (Blake3.parentNode Blake3.IV 0 l'.cv r'.cv) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  show l.out false ++ r.out false = (l'.cv ++ r'.cv).toArray
  rw [out_eq hl, out_eq hr, no_root, no_root, Vector.toArray_append]; rfl

/-- **The tree**, over `n` bytes from chunk `i`, which are whole chunks or go to the end of the file. -/
theorem tree_eq (b : ByteArray) (n i : Nat) (h : 1024 * i + n ≤ b.size) (whole : n % 1024 = 0 ∧ 0 < n ∨ 1024 * i + n = b.size) (some_ : 0 < n ∨ i = 0) :
    Is (Ode.Blake3.tree b (1024 * i) n i) (Blake3.tree.go Blake3.IV 0 (chunksOf b) i (max 1 ((n + 1023) / 1024))) := by
  induction n using Nat.strongRecOn generalizing i with
  | _ n ih =>
    rw [Ode.Blake3.tree]
    by_cases s : n ≤ 1024
    · rw [dite_eq_left s, show max 1 ((n + 1023) / 1024) = 1 by omega, Blake3.tree.go, dite_eq_left (Nat.le_refl 1)]
      have l : i < max 1 ((b.size + 1023) / 1024) := by omega
      rw [show (chunksOf b)[i]! = Blake3.chunkNode Blake3.IV 0 (b.extract (1024 * i) (1024 * (i + 1))) i by simp [chunksOf, l]]
      exact chunk_eq b i n (1024 * (i + 1)) s h (by omega)
    · have hn : ¬ max 1 ((n + 1023) / 1024) ≤ 1 := by omega
      have k : max 1 ((n + 1023) / 1024) - 1 = (n - 1) / 1024 := by omega
      have hpos : (n - 1) / 1024 ≠ 0 := by omega
      have high := Nat.log2_self_le hpos
      have low := Nat.two_pow_pos ((n - 1) / 1024).log2
      have lc : Blake3.leftCount (max 1 ((n + 1023) / 1024)) = 2 ^ ((n - 1) / 1024).log2 := by unfold Blake3.leftCount; rw [k]
      rw [dite_eq_right s, Blake3.tree.go, dite_eq_right hn]
      simp only [lc]
      obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ ((n - 1) / 1024).log2 := ⟨_, rfl⟩
      rw [← hp] at high low ⊢
      have L := ih (1024 * p) (by omega) i (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      have R := ih (n - 1024 * p) (by omega) (i + p) (by omega) (by omega) (Or.inl (by omega))
      rw [show max 1 ((1024 * p + 1023) / 1024) = p by omega] at L
      rw [show max 1 ((n - 1024 * p + 1023) / 1024) = max 1 ((n + 1023) / 1024) - p by omega, show 1024 * (i + p) = 1024 * i + 1024 * p by omega] at R
      rw [show 1024 * p / 1024 = p by omega]
      exact parent_eq L R

/-- The number that some bytes are, the first the highest. -/
def number (bytes : List UInt8) : Nat := bytes.foldl (fun n b => n * 256 + b.toNat) 0

theorem words_number (v : Vector UInt32 16) :
    (Blake3.first8 v).toArray.foldl (fun (n : Nat) (w : UInt32) =>
      let w := w.toNat
      (((n * 256 + w % 256) * 256 + w / 256 % 256) * 256 + w / 65536 % 256) * 256 + w / 16777216) 0 =
    number ((Blake3.bytesLE (v.toList ++ [])).extract 0 32).data.toList := by
  have f : Blake3.first8 v = #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, e⟩ := eight (Blake3.first8 v)
    have at_ (i : Fin 8) : (Blake3.first8 v)[i] = v[Blake3.lo i] := by simp [Blake3.first8]
    rw [e] at at_ ⊢
    rw [show y0 = v[0] from at_ 0, show y1 = v[1] from at_ 1, show y2 = v[2] from at_ 2, show y3 = v[3] from at_ 3, show y4 = v[4] from at_ 4, show y5 = v[5] from at_ 5, show y6 = v[6] from at_ 6, show y7 = v[7] from at_ 7]
  rw [f]
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, rfl⟩ := sixteen v
  have four (n : Nat) (w : UInt32) (l : List UInt8) : (w.toUInt8 :: (w >>> 8).toUInt8 :: (w >>> 16).toUInt8 :: (w >>> 24).toUInt8 :: l).foldl (fun n b => n * 256 + b.toNat) n =
      l.foldl (fun n b => n * 256 + b.toNat) ((((n * 256 + w.toNat % 256) * 256 + w.toNat / 256 % 256) * 256 + w.toNat / 65536 % 256) * 256 + w.toNat / 16777216) := by
    have lt := w.toNat_lt
    have e : w.toNat / 16777216 % 256 = w.toNat / 16777216 := Nat.mod_eq_of_lt (by omega)
    have b0 : w.toUInt8.toNat = w.toNat % 256 := by simp
    have b1 : (w >>> 8).toUInt8.toNat = w.toNat / 256 % 256 := by simp [Nat.shiftRight_eq_div_pow]
    have b2 : (w >>> 16).toUInt8.toNat = w.toNat / 65536 % 256 := by simp [Nat.shiftRight_eq_div_pow]
    have b3 : (w >>> 24).toUInt8.toNat = w.toNat / 16777216 % 256 := by simp [Nat.shiftRight_eq_div_pow]
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, b0, b1, b2, b3, e]
  simp only [Blake3.bytesLE, ByteArray.data_extract, List.extract_toArray, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  unfold number
  show _ = (x0.toUInt8 :: (x0 >>> 8).toUInt8 :: (x0 >>> 16).toUInt8 :: (x0 >>> 24).toUInt8 :: x1.toUInt8 :: (x1 >>> 8).toUInt8 :: (x1 >>> 16).toUInt8 :: (x1 >>> 24).toUInt8 ::
    x2.toUInt8 :: (x2 >>> 8).toUInt8 :: (x2 >>> 16).toUInt8 :: (x2 >>> 24).toUInt8 :: x3.toUInt8 :: (x3 >>> 8).toUInt8 :: (x3 >>> 16).toUInt8 :: (x3 >>> 24).toUInt8 ::
    x4.toUInt8 :: (x4 >>> 8).toUInt8 :: (x4 >>> 16).toUInt8 :: (x4 >>> 24).toUInt8 :: x5.toUInt8 :: (x5 >>> 8).toUInt8 :: (x5 >>> 16).toUInt8 :: (x5 >>> 24).toUInt8 ::
    x6.toUInt8 :: (x6 >>> 8).toUInt8 :: (x6 >>> 16).toUInt8 :: (x6 >>> 24).toUInt8 :: x7.toUInt8 :: (x7 >>> 8).toUInt8 :: (x7 >>> 16).toUInt8 :: (x7 >>> 24).toUInt8 :: []).foldl _ 0
  rw [four, four, four, four, four, four, four, four]
  rfl

/-- **The hash that names a contract is BLAKE3 as specified**, for every file. -/
theorem hash_eq (b : ByteArray) : Ode.Blake3.hash b = number (Blake3.hash b).data.toList := by
  have t := tree_eq b b.size 0 (by omega) (Or.inr (by omega)) (Or.inr rfl)
  obtain ⟨n, hn⟩ : ∃ n, n = Blake3.tree.go Blake3.IV 0 (chunksOf b) 0 (max 1 ((b.size + 1023) / 1024)) := ⟨_, rfl⟩
  have tree : Blake3.tree Blake3.IV 0 (chunksOf b) = n := by rw [hn]; unfold Blake3.tree; congr 1; simp [chunksOf]
  rw [← hn] at t
  have counts : n.t = Nat.toUInt64 0 := by
    rw [← t.counter]; unfold Ode.Blake3.tree; split <;> rfl
  have o := out_eq t true
  unfold Ode.Blake3.hash
  rw [show Ode.Blake3.tree b 0 b.size 0 = Ode.Blake3.tree b (1024 * 0) b.size 0 from rfl, o, counts]
  unfold Blake3.hash Blake3.blake3
  show _ = number (Blake3.output (Blake3.tree Blake3.IV 0 (chunksOf b)) 32).data.toList
  rw [tree]
  exact words_number (Blake3.BLAKE3_COMPRESS n.h n.m (Nat.toUInt64 0) n.len (n.flags ||| Blake3.ROOT))

#print axioms hash_eq

end VerifierBlake3
