import Blake3Spec
import Blake3Words

/-!
# The BLAKE3 of the proofs is the one that is specified

`Blake3Spec.lean` beside this file is the specification of BLAKE3 (c2sp.org/BLAKE3) in Lean. It comes from BLAKE3-Servil and is taken unchanged: a test knows the
file by its hash. Its compression function is generated from the pseudocode of the specification; the tree is written by hand, each definition below the text
that it follows.

The first section is what a theorem about a program speaks of: `blake3`, the hash as it is specified. The others show that `Blake3Words.digest`, which the
proofs use, gives the same hash for every message: first the compression of one block, then the chunks and the tree.
-/

namespace Specified
open Blake3Words

/-- A message, a list of numbers below 256, as the specification has it. -/
def message (msg : List Nat) : ByteArray := ⟨(msg.map Nat.toUInt8).toArray⟩

/-- The BLAKE3 hash of a message, 32 bytes, by the specification. -/
def blake3 (msg : List Nat) : List Nat := (Blake3.hash (message msg)).data.toList.map UInt8.toNat

/-! ## The compression -/

/-- A 32-bit word of the one as one of the other. -/
def W (x : UInt32) : Word := ⟨x.toNat, x.toNat_lt⟩

theorem W_add (x y : UInt32) : W (x + y) = W x + W y := by
  apply Fin.ext; simp [W, Fin.val_add, UInt32.toNat_add]

theorem W_xor (x y : UInt32) : W (x ^^^ y) = xorW (W x) (W y) := by
  apply Fin.ext; simp [W, xorW]

/-- A turn to the right: the two halves have no bit in common, so `|||` is a sum. -/
theorem W_rotr (x : UInt32) (n : Fin 33) (h0 : 0 < n.val) (h : n.val < 32) : W (Blake3.rotr x n.val) = rotate (W x) n := by
  apply Fin.ext
  have hx := x.toNat_lt
  have e1 : n.val.toUInt32.toNat = n.val := by simp [Nat.toUInt32]; omega
  have e2 : (32 - n.val).toUInt32.toNat = 32 - n.val := by simp [Nat.toUInt32]; omega
  show (Blake3.rotr x n.val).toNat = x.toNat / 2 ^ n.val + x.toNat % 2 ^ n.val * 2 ^ (32 - n.val)
  unfold Blake3.rotr
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, e1, e2, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : 32 - n.val < 32),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have p : (2 : Nat) ^ 32 = 2 ^ n.val * 2 ^ (32 - n.val) := by rw [← Nat.pow_add]; congr 1; omega
  have low : x.toNat / 2 ^ n.val < 2 ^ (32 - n.val) := Nat.div_lt_of_lt_mul (by rw [← p]; exact hx)
  rw [p, Nat.mul_mod_mul_right, Nat.or_comm, Nat.mul_comm (x.toNat % 2 ^ n.val), ← Nat.two_pow_add_eq_or_of_lt low]
  omega

/-- Four words of the state as one quarter of ours. -/
def quad (v : Vector UInt32 16) (a b c d : Fin 16) : Quad := ⟨W v[a], W v[b], W v[c], W v[d]⟩

theorem put (v : Vector UInt32 16) (i : Fin 16) (e : UInt32) : (v.set i e)[i] = e ∧ ∀ j : Fin 16, j ≠ i → (v.set i e)[j] = v[j] :=
  ⟨by simp, fun j h => by simp only [Fin.getElem_fin, Vector.getElem_set, show ¬ i.val = j.val from fun e => h (Fin.ext e.symm), ite_false]⟩

/-- What `G` leaves in the four places that it is given, and that it leaves the others. -/
theorem G_at (v : Vector UInt32 16) {a b c d : Fin 16} (x y : UInt32) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : a ≠ d) (n4 : b ≠ c) (n5 : b ≠ d) (n6 : c ≠ d) :
    let a1 := v[a] + v[b] + x
    let d1 := Blake3.rotr (v[d] ^^^ a1) 16
    let c1 := v[c] + d1
    let b1 := Blake3.rotr (v[b] ^^^ c1) 12
    let a2 := a1 + b1 + y
    let d2 := Blake3.rotr (d1 ^^^ a2) 8
    let c2 := c1 + d2
    let w := Blake3.G v a b c d x y
    w[a] = a2 ∧ w[b] = Blake3.rotr (b1 ^^^ c2) 7 ∧ w[c] = c2 ∧ w[d] = d2 ∧ ∀ i : Fin 16, i ≠ a → i ≠ b → i ≠ c → i ≠ d → w[i] = v[i] := by
  intro a1 d1 c1 b1 a2 d2 c2 w
  obtain ⟨v1, e1⟩ : ∃ u, u = v.set a (v[a] + v[b] + x) := ⟨_, rfl⟩
  obtain ⟨v2, e2⟩ : ∃ u, u = v1.set d (Blake3.rotr (v1[d] ^^^ v1[a]) 16) := ⟨_, rfl⟩
  obtain ⟨v3, e3⟩ : ∃ u, u = v2.set c (v2[c] + v2[d]) := ⟨_, rfl⟩
  obtain ⟨v4, e4⟩ : ∃ u, u = v3.set b (Blake3.rotr (v3[b] ^^^ v3[c]) 12) := ⟨_, rfl⟩
  obtain ⟨v5, e5⟩ : ∃ u, u = v4.set a (v4[a] + v4[b] + y) := ⟨_, rfl⟩
  obtain ⟨v6, e6⟩ : ∃ u, u = v5.set d (Blake3.rotr (v5[d] ^^^ v5[a]) 8) := ⟨_, rfl⟩
  obtain ⟨v7, e7⟩ : ∃ u, u = v6.set c (v6[c] + v6[d]) := ⟨_, rfl⟩
  obtain ⟨v8, e8⟩ : ∃ u, u = v7.set b (Blake3.rotr (v7[b] ^^^ v7[c]) 7) := ⟨_, rfl⟩
  have g : Blake3.G v a b c d x y = v8 := by subst e8 e7 e6 e5 e4 e3 e2 e1; rfl
  have p1 := e1 ▸ put v a (v[a] + v[b] + x)
  have p2 := e2 ▸ put v1 d (Blake3.rotr (v1[d] ^^^ v1[a]) 16)
  have p3 := e3 ▸ put v2 c (v2[c] + v2[d])
  have p4 := e4 ▸ put v3 b (Blake3.rotr (v3[b] ^^^ v3[c]) 12)
  have p5 := e5 ▸ put v4 a (v4[a] + v4[b] + y)
  have p6 := e6 ▸ put v5 d (Blake3.rotr (v5[d] ^^^ v5[a]) 8)
  have p7 := e7 ▸ put v6 c (v6[c] + v6[d])
  have p8 := e8 ▸ put v7 b (Blake3.rotr (v7[b] ^^^ v7[c]) 7)
  clear e1 e2 e3 e4 e5 e6 e7 e8
  rw [show w = v8 from g]
  have A1 : v1[a] = a1 := p1.1
  have D2 : v2[d] = d1 := by rw [p2.1, p1.2 d n3.symm, A1]
  have C3 : v3[c] = c1 := by rw [p3.1, D2, p2.2 c n6, p1.2 c n2.symm]
  have B4 : v4[b] = b1 := by rw [p4.1, C3, p3.2 b n4, p2.2 b n5, p1.2 b n1.symm]
  have A5 : v5[a] = a2 := by rw [p5.1, B4, p4.2 a n1, p3.2 a n2, p2.2 a n3, A1]
  have D6 : v6[d] = d2 := by rw [p6.1, A5, p5.2 d n3.symm, p4.2 d n5.symm, p3.2 d n6.symm, D2]
  have C7 : v7[c] = c2 := by rw [p7.1, D6, p6.2 c n6, p5.2 c n2.symm, p4.2 c n4.symm, C3]
  refine ⟨?_, ?_, ?_, ?_, fun i h1 h2 h3 h4 => ?_⟩
  · rw [p8.2 a n1, p7.2 a n2, p6.2 a n3, A5]
  · rw [p8.1, C7, p7.2 b n4, p6.2 b n5, p5.2 b n1.symm, B4]
  · rw [p8.2 c n4.symm, C7]
  · rw [p8.2 d n5.symm, p7.2 d n6.symm, D6]
  · rw [p8.2 i h2, p7.2 i h3, p6.2 i h4, p5.2 i h1, p4.2 i h2, p3.2 i h3, p2.2 i h4, p1.2 i h1]

/-- The same in the words of the proofs. -/
theorem G_mix (v : Vector UInt32 16) {a b c d : Fin 16} (x y : UInt32) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : a ≠ d) (n4 : b ≠ c) (n5 : b ≠ d) (n6 : c ≠ d) :
    quad (Blake3.G v a b c d x y) a b c d = (quad v a b c d).mix (W x) (W y) ∧
    ∀ i : Fin 16, i ≠ a → i ≠ b → i ≠ c → i ≠ d → (Blake3.G v a b c d x y)[i] = v[i] := by
  obtain ⟨ga, gb, gc, gd, rest⟩ := G_at v x y n1 n2 n3 n4 n5 n6
  have r16 : ∀ z, W (Blake3.rotr z 16) = rotate (W z) 16 := fun z => W_rotr z 16 (by decide) (by decide)
  have r12 : ∀ z, W (Blake3.rotr z 12) = rotate (W z) 12 := fun z => W_rotr z 12 (by decide) (by decide)
  have r8 : ∀ z, W (Blake3.rotr z 8) = rotate (W z) 8 := fun z => W_rotr z 8 (by decide) (by decide)
  have r7 : ∀ z, W (Blake3.rotr z 7) = rotate (W z) 7 := fun z => W_rotr z 7 (by decide) (by decide)
  refine ⟨?_, rest⟩
  unfold quad Quad.mix
  rw [ga, gb, gc, gd]
  simp only [W_add, W_xor, r16, r12, r8, r7]

/-- The sixteen words of the state, or of a message block, as ours. -/
def V (v : Vector UInt32 16) : Block := ⟨quad v 0 1 2 3, quad v 4 5 6 7, quad v 8 9 10 11, quad v 12 13 14 15⟩

/-- Four uses of `G` on places that have nothing in common: each works on what stood there before them all. -/
theorem four (v : Vector UInt32 16) (x0 y0 x1 y1 x2 y2 x3 y3 : UInt32) (a b c d : Fin 4 → Fin 16)
    (apart : ∀ i, a i ≠ b i ∧ a i ≠ c i ∧ a i ≠ d i ∧ b i ≠ c i ∧ b i ≠ d i ∧ c i ≠ d i)
    (others : ∀ i j, i ≠ j → ∀ k ∈ [a i, b i, c i, d i], k ≠ a j ∧ k ≠ b j ∧ k ≠ c j ∧ k ≠ d j) :
    let v1 := Blake3.G v (a 0) (b 0) (c 0) (d 0) x0 y0
    let v2 := Blake3.G v1 (a 1) (b 1) (c 1) (d 1) x1 y1
    let v3 := Blake3.G v2 (a 2) (b 2) (c 2) (d 2) x2 y2
    let v4 := Blake3.G v3 (a 3) (b 3) (c 3) (d 3) x3 y3
    quad v4 (a 0) (b 0) (c 0) (d 0) = (quad v (a 0) (b 0) (c 0) (d 0)).mix (W x0) (W y0) ∧
    quad v4 (a 1) (b 1) (c 1) (d 1) = (quad v (a 1) (b 1) (c 1) (d 1)).mix (W x1) (W y1) ∧
    quad v4 (a 2) (b 2) (c 2) (d 2) = (quad v (a 2) (b 2) (c 2) (d 2)).mix (W x2) (W y2) ∧
    quad v4 (a 3) (b 3) (c 3) (d 3) = (quad v (a 3) (b 3) (c 3) (d 3)).mix (W x3) (W y3) := by
  intro v1 v2 v3 v4
  have keeps : ∀ (u : Vector UInt32 16) (x y : UInt32) (i j : Fin 4), i ≠ j →
      quad (Blake3.G u (a j) (b j) (c j) (d j) x y) (a i) (b i) (c i) (d i) = quad u (a i) (b i) (c i) (d i) := fun u x y i j ne => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := apart j
    have o := (G_mix u x y h1 h2 h3 h4 h5 h6).2
    have at_ := fun k (hk : k ∈ [a i, b i, c i, d i]) => let ⟨p, q, r, s⟩ := others i j ne k hk; o k p q r s
    unfold quad
    rw [at_ (a i) (by simp), at_ (b i) (by simp), at_ (c i) (by simp), at_ (d i) (by simp)]
  have mixes : ∀ (u : Vector UInt32 16) (x y : UInt32) (j : Fin 4),
      quad (Blake3.G u (a j) (b j) (c j) (d j) x y) (a j) (b j) (c j) (d j) = (quad u (a j) (b j) (c j) (d j)).mix (W x) (W y) := fun u x y j => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := apart j
    exact (G_mix u x y h1 h2 h3 h4 h5 h6).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [keeps _ _ _ 0 3 (by decide), keeps _ _ _ 0 2 (by decide), keeps _ _ _ 0 1 (by decide), mixes]
  · rw [keeps _ _ _ 1 3 (by decide), keeps _ _ _ 1 2 (by decide), mixes, keeps _ _ _ 1 0 (by decide)]
  · rw [keeps _ _ _ 2 3 (by decide), mixes, keeps _ _ _ 2 1 (by decide), keeps _ _ _ 2 0 (by decide)]
  · rw [mixes, keeps _ _ _ 3 2 (by decide), keeps _ _ _ 3 1 (by decide), keeps _ _ _ 3 0 (by decide)]

/-- One round of the specification. -/
def turn (v m : Vector UInt32 16) : Vector UInt32 16 :=
  let v := Blake3.G v 0 4 8 12 m[0] m[1]
  let v := Blake3.G v 1 5 9 13 m[2] m[3]
  let v := Blake3.G v 2 6 10 14 m[4] m[5]
  let v := Blake3.G v 3 7 11 15 m[6] m[7]
  let v := Blake3.G v 0 5 10 15 m[8] m[9]
  let v := Blake3.G v 1 6 11 12 m[10] m[11]
  let v := Blake3.G v 2 7 8 13 m[12] m[13]
  Blake3.G v 3 4 9 14 m[14] m[15]

theorem turn_eq (v m : Vector UInt32 16) : V (turn v m) = round (V v) (V m) := by
  have col := four v m[0] m[1] m[2] m[3] m[4] m[5] m[6] m[7] (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + 4, by omega⟩) (fun i => ⟨i.val + 8, by omega⟩) (fun i => ⟨i.val + 12, by omega⟩)
    (by decide) (by decide)
  dsimp only at col
  obtain ⟨u, hu⟩ : ∃ u, u = Blake3.G (Blake3.G (Blake3.G (Blake3.G v 0 4 8 12 m[0] m[1]) 1 5 9 13 m[2] m[3]) 2 6 10 14 m[4] m[5]) 3 7 11 15 m[6] m[7] := ⟨_, rfl⟩
  have dia := four u m[8] m[9] m[10] m[11] m[12] m[13] m[14] m[15] (fun i => ⟨i.val, by omega⟩) (fun i => ⟨(i.val + 1) % 4 + 4, by omega⟩) (fun i => ⟨(i.val + 2) % 4 + 8, by omega⟩)
    (fun i => ⟨(i.val + 3) % 4 + 12, by omega⟩) (by decide) (by decide)
  dsimp only at dia
  have t : turn v m = Blake3.G (Blake3.G (Blake3.G (Blake3.G u 0 5 10 15 m[8] m[9]) 1 6 11 12 m[10] m[11]) 2 7 8 13 m[12] m[13]) 3 4 9 14 m[14] m[15] := by rw [hu]; rfl
  obtain ⟨w, hw⟩ : ∃ w, w = turn v m := ⟨_, rfl⟩
  have c0 : quad u 0 4 8 12 = (quad v 0 4 8 12).mix (W m[0]) (W m[1]) := by rw [hu]; exact col.1
  have c1 : quad u 1 5 9 13 = (quad v 1 5 9 13).mix (W m[2]) (W m[3]) := by rw [hu]; exact col.2.1
  have c2 : quad u 2 6 10 14 = (quad v 2 6 10 14).mix (W m[4]) (W m[5]) := by rw [hu]; exact col.2.2.1
  have c3 : quad u 3 7 11 15 = (quad v 3 7 11 15).mix (W m[6]) (W m[7]) := by rw [hu]; exact col.2.2.2
  have d0 : quad w 0 5 10 15 = (quad u 0 5 10 15).mix (W m[8]) (W m[9]) := by rw [hw, t]; exact dia.1
  have d1 : quad w 1 6 11 12 = (quad u 1 6 11 12).mix (W m[10]) (W m[11]) := by rw [hw, t]; exact dia.2.1
  have d2 : quad w 2 7 8 13 = (quad u 2 7 8 13).mix (W m[12]) (W m[13]) := by rw [hw, t]; exact dia.2.2.1
  have d3 : quad w 3 4 9 14 = (quad u 3 4 9 14).mix (W m[14]) (W m[15]) := by rw [hw, t]; exact dia.2.2.2
  rw [← hw]
  have cols : columns (V v) (V m) = ⟨quad u 0 4 8 12, quad u 1 5 9 13, quad u 2 6 10 14, quad u 3 7 11 15⟩ := by rw [c0, c1, c2, c3]; rfl
  show V w = diagonals (columns (V v) (V m)) (V m)
  rw [cols]
  have dias : diagonals ⟨quad u 0 4 8 12, quad u 1 5 9 13, quad u 2 6 10 14, quad u 3 7 11 15⟩ (V m) =
      (let a := (quad u 0 5 10 15).mix (W m[8]) (W m[9]); let b := (quad u 1 6 11 12).mix (W m[10]) (W m[11])
       let c := (quad u 2 7 8 13).mix (W m[12]) (W m[13]); let d := (quad u 3 4 9 14).mix (W m[14]) (W m[15])
       ⟨⟨a.x, b.x, c.x, d.x⟩, ⟨d.y, a.y, b.y, c.y⟩, ⟨c.z, d.z, a.z, b.z⟩, ⟨b.w, c.w, d.w, a.w⟩⟩) := rfl
  rw [dias, ← d0, ← d1, ← d2, ← d3]; rfl

theorem permute_eq (m : Vector UInt32 16) : V (Blake3.PERMUTE m) = permute (V m) := by
  have p : ∀ i : Fin 16, (Blake3.PERMUTE m)[i] = m[Blake3.PERMUTATION[i]] := fun i => by simp [Blake3.PERMUTE]
  unfold V quad permute
  simp only [p]
  rfl

/-- A chaining value, or a key, as ours. -/
def H (h : Vector UInt32 8) : CV := ⟨⟨W h[0], W h[1], W h[2], W h[3]⟩, ⟨W h[4], W h[5], W h[6], W h[7]⟩⟩

/-- `n` rounds, the message permuted after each. -/
def turns : Nat → Vector UInt32 16 → Vector UInt32 16 → Vector UInt32 16
  | 0, v, _ => v
  | n + 1, v, m => turns n (turn v m) (Blake3.PERMUTE m)

theorem turns_eq : ∀ (n : Nat) (v m : Vector UInt32 16), V (turns n v m) = rounds n (V v) (V m)
  | 0, _, _ => rfl
  | n + 1, v, m => by rw [turns, turns_eq n, turn_eq, permute_eq]; rfl

def begin_ (h : Vector UInt32 8) (t : UInt64) (len flags : UInt32) : Vector UInt32 16 :=
  #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], Blake3.IV[0], Blake3.IV[1], Blake3.IV[2], Blake3.IV[3], Blake3.low t, Blake3.high t, len, flags]

def end_ (v : Vector UInt32 16) (h : Vector UInt32 8) : Vector UInt32 16 :=
  #v[v[0] ^^^ v[8], v[1] ^^^ v[9], v[2] ^^^ v[10], v[3] ^^^ v[11], v[4] ^^^ v[12], v[5] ^^^ v[13], v[6] ^^^ v[14], v[7] ^^^ v[15],
     v[8] ^^^ h[0], v[9] ^^^ h[1], v[10] ^^^ h[2], v[11] ^^^ h[3], v[12] ^^^ h[4], v[13] ^^^ h[5], v[14] ^^^ h[6], v[15] ^^^ h[7]]

/-- The loop over the rounds, whatever it counts with. -/
theorem loop_eq : ∀ (l : List Nat) (v m : Vector UInt32 16),
    (l.foldl (fun (b : Vector UInt32 16 × Vector UInt32 16) _ => (turn b.1 b.2, Blake3.PERMUTE b.2)) (v, m)).1 = turns l.length v m
  | [], _, _ => rfl
  | _ :: l, v, m => by rw [List.foldl_cons, List.length_cons, turns]; exact loop_eq l _ _

/-- One turn of the last loop. -/
def fold1 (h : Vector UInt32 8) (b : Vector UInt32 16) (i : Fin 8) : Vector UInt32 16 :=
  let u := b.set (Blake3.lo i) (b[Blake3.lo i] ^^^ b[Blake3.hi i])
  u.set (Blake3.hi i) (u[Blake3.hi i] ^^^ h[i])

/-- It changes the places `i` and `i + 8`, and no others. -/
theorem fold1_at (h : Vector UInt32 8) (b : Vector UInt32 16) (i j : Fin 8) :
    (fold1 h b i)[Blake3.lo j] = (if j = i then b[Blake3.lo j] ^^^ b[Blake3.hi j] else b[Blake3.lo j]) ∧
    (fold1 h b i)[Blake3.hi j] = (if j = i then b[Blake3.hi j] ^^^ h[j] else b[Blake3.hi j]) := by
  have lh : ∀ a c : Fin 8, Blake3.lo a ≠ Blake3.hi c := fun a c e => by have := Fin.val_eq_of_eq e; simp [Blake3.lo, Blake3.hi] at this; omega
  have ll : ∀ a c : Fin 8, a ≠ c → Blake3.lo a ≠ Blake3.lo c := fun a c n e => n (Fin.ext (by have := Fin.val_eq_of_eq e; simpa [Blake3.lo] using this))
  have hh : ∀ a c : Fin 8, a ≠ c → Blake3.hi a ≠ Blake3.hi c := fun a c n e => n (Fin.ext (by have := Fin.val_eq_of_eq e; simpa [Blake3.hi] using this))
  obtain ⟨p1, p2⟩ := put b (Blake3.lo i) (b[Blake3.lo i] ^^^ b[Blake3.hi i])
  obtain ⟨q1, q2⟩ := put (b.set (Blake3.lo i) (b[Blake3.lo i] ^^^ b[Blake3.hi i])) (Blake3.hi i)
    ((b.set (Blake3.lo i) (b[Blake3.lo i] ^^^ b[Blake3.hi i]))[Blake3.hi i] ^^^ h[i])
  unfold fold1
  by_cases e : j = i
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact ⟨(q2 _ (lh j j)).trans p1, q1.trans (congrArg (· ^^^ h[j]) (p2 _ (lh j j).symm))⟩
  · rw [ite_eq_right e, ite_eq_right e]
    exact ⟨(q2 _ (lh j i)).trans (p2 _ (ll j i e)), (q2 _ (hh j i e)).trans (p2 _ (lh i j).symm)⟩

theorem folds_at (h : Vector UInt32 8) : ∀ (l : List (Fin 8)) (b : Vector UInt32 16) (j : Fin 8), l.Nodup →
    (l.foldl (fold1 h) b)[Blake3.lo j] = (if j ∈ l then b[Blake3.lo j] ^^^ b[Blake3.hi j] else b[Blake3.lo j]) ∧
    (l.foldl (fold1 h) b)[Blake3.hi j] = (if j ∈ l then b[Blake3.hi j] ^^^ h[j] else b[Blake3.hi j])
  | [], b, j, _ => by simp
  | i :: l, b, j, n => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp n
    obtain ⟨r1, r2⟩ := folds_at h l (fold1 h b i) j n2
    obtain ⟨s1, s2⟩ := fold1_at h b i j
    rw [List.foldl_cons, r1, r2, s1, s2]
    by_cases e : j = i
    · subst e; simp [n1]
    · simp [e]

theorem last_eq (v : Vector UInt32 16) (h : Vector UInt32 8) : (List.finRange 8).foldl (fold1 h) v = end_ v h := by
  have at_ := fun j => folds_at h (List.finRange 8) v j (List.nodup_finRange 8)
  simp only [List.mem_finRange, ite_true] at at_
  apply Vector.ext
  intro i hi
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (at_ 0).1
  · exact (at_ 1).1
  · exact (at_ 2).1
  · exact (at_ 3).1
  · exact (at_ 4).1
  · exact (at_ 5).1
  · exact (at_ 6).1
  · exact (at_ 7).1
  · exact (at_ 0).2
  · exact (at_ 1).2
  · exact (at_ 2).2
  · exact (at_ 3).2
  · exact (at_ 4).2
  · exact (at_ 5).2
  · exact (at_ 6).2
  · exact (at_ 7).2

theorem compress_is (h : Vector UInt32 8) (m : Vector UInt32 16) (t : UInt64) (len flags : UInt32) :
    Blake3.BLAKE3_COMPRESS h m t len flags = end_ (turns 7 (begin_ h t len flags) m) h := by
  have b : (((((((((((((((((Vector.replicate 16 (0 : UInt32)).set 0 h[0]).set 1 h[1]).set 2 h[2]).set 3 h[3]).set 4 h[4]).set 5 h[5]).set 6 h[6]).set 7 h[7]).set 8 Blake3.IV[0]).set 9 Blake3.IV[1]).set 10 Blake3.IV[2]).set 11
      Blake3.IV[3]).set 12 (Blake3.low t)).set 13 (Blake3.high t)).set 14 len).set 15 flags) = begin_ h t len flags := rfl
  unfold Blake3.BLAKE3_COMPRESS
  simp only [b, Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  refine (last_eq _ h).trans ?_
  exact congrArg (fun u => end_ u h) (loop_eq [0, 1, 2, 3, 4, 5, 6] _ m)

theorem begin_eq (h : Vector UInt32 8) (t : UInt64) (len flags : UInt32) : V (begin_ h t len flags) = start (H h) t.toNat len.toNat flags.toNat := by
  have low : W (Blake3.low t) = word t.toNat := by apply Fin.ext; simp [W, Blake3.low, word]
  have high : W (Blake3.high t) = word (t.toNat / 2 ^ 32) := by apply Fin.ext; simp [W, Blake3.high, word, Nat.shiftRight_eq_div_pow]
  have small : ∀ x : UInt32, W x = word x.toNat := fun x => by apply Fin.ext; simp [W, word, Nat.mod_eq_of_lt x.toNat_lt]
  show (⟨_, _, _, ⟨W (Blake3.low t), W (Blake3.high t), W len, W flags⟩⟩ : Block) = _
  rw [low, high, small len, small flags]; rfl

theorem end_eq (v : Vector UInt32 16) (h : Vector UInt32 8) : V (end_ v h) = finish (V v) (H h) := by
  have e : ∀ x y, xorW (W x) (W y) = W (x ^^^ y) := fun x y => (W_xor x y).symm
  simp only [finish, Quad.xor, V, quad, H, e]
  rfl

/-- **The compression of the proof is the one that is specified.** -/
theorem compress_eq (h : Vector UInt32 8) (m : Vector UInt32 16) (t : UInt64) (len flags : UInt32) :
    V (Blake3.BLAKE3_COMPRESS h m t len flags) = compress (H h) (V m) t.toNat len.toNat flags.toNat := by
  rw [compress_is, end_eq, turns_eq, begin_eq]; rfl

/-! ## The bytes of a message, a chunk, the tree -/

theorem message_size (msg : List Nat) : (message msg).size = msg.length := by simp [message, ByteArray.size]

/-- A byte of a part of the message; past the end of the part it is zero. -/
theorem get_part (msg : List Nat) (small : ∀ b ∈ msg, b < 256) (a e k : Nat) (h : e ≤ msg.length) :
    (((message msg).extract a e).get! k).toNat = if k < e - a then msg[a + k]?.getD 0 else 0 := by
  have g : ∀ (b : ByteArray) k, b.get! k = (b.data[k]?).getD 0 := fun b k => by
    simp only [ByteArray.get!, getElem!_def]; cases b.data[k]? <;> rfl
  rw [g, ByteArray.data_extract, Array.getElem?_extract]
  have s : (message msg).data.size = msg.length := message_size msg
  rw [s, Nat.min_eq_left h]
  by_cases c : k < e - a
  · rw [ite_eq_left c, ite_eq_left c]
    have l : a + k < msg.length := by omega
    simp only [message, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, Option.getD_some]
    have := small _ (List.getElem_mem l)
    simp [Nat.toUInt8]; omega
  · rw [ite_eq_right c, ite_eq_right c]; rfl

/-- Four bytes, the least first, as one word. -/
theorem word_of (a b c d : UInt8) :
    W ((a.toUInt32 <<< (8 * 0).toUInt32) ||| (b.toUInt32 <<< (8 * 1).toUInt32) ||| (c.toUInt32 <<< (8 * 2).toUInt32) ||| (d.toUInt32 <<< (8 * 3).toUInt32)) =
      word (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat) := by
  apply Fin.ext
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  have e0 : (8 * 0).toUInt32.toNat = 0 := rfl
  have e1 : (8 * 1).toUInt32.toNat = 8 := rfl
  have e2 : (8 * 2).toUInt32.toNat = 16 := rfl
  have e3 : (8 * 3).toUInt32.toNat = 24 := rfl
  show (UInt32.toNat _) = _
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, e0, e1, e2, e3, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  have m1 : a.toNat * 2 ^ (0 % 32) % 2 ^ 32 = a.toNat := by rw [show (2 : Nat) ^ (0 % 32) = 1 from rfl]; omega
  have m2 : b.toNat * 2 ^ (8 % 32) % 2 ^ 32 = 2 ^ 8 * b.toNat := by rw [show (2 : Nat) ^ (8 % 32) = 256 from rfl]; omega
  have m3 : c.toNat * 2 ^ (16 % 32) % 2 ^ 32 = 2 ^ 16 * c.toNat := (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (by decide)) (by decide))).trans (Nat.mul_comm _ _)
  have m4 : d.toNat * 2 ^ (24 % 32) % 2 ^ 32 = 2 ^ 24 * d.toNat := (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd (by decide)) (by decide))).trans (Nat.mul_comm _ _)
  rw [m1, m2, m3, m4, Nat.or_comm a.toNat, ← Nat.two_pow_add_eq_or_of_lt (by omega : a.toNat < 2 ^ 8), Nat.or_comm _ (2 ^ 16 * c.toNat),
    ← Nat.two_pow_add_eq_or_of_lt (by omega : 2 ^ 8 * b.toNat + a.toNat < 2 ^ 16), Nat.or_comm _ (2 ^ 24 * d.toNat),
    ← Nat.two_pow_add_eq_or_of_lt (by omega : 2 ^ 16 * c.toNat + (2 ^ 8 * b.toNat + a.toNat) < 2 ^ 24)]
  simp [word]; omega

/-- A block of a chunk, filled up with zeros. -/
theorem block_eq (msg : List Nat) (small : ∀ b ∈ msg, b < 256) (a e j : Nat) (h : e ≤ msg.length) (le : a + 64 * j ≤ e) :
    V (Blake3.wordsLE ((message msg).extract a e) (64 * j) 16) = block msg (a + 64 * j) (min 64 (e - (a + 64 * j))) := by
  have w : ∀ q : Fin 16, W (Blake3.wordsLE ((message msg).extract a e) (64 * j) 16)[q] = little (byteAt msg (a + 64 * j) (min 64 (e - (a + 64 * j)))) q.val := fun q => by
    have b : ∀ k, k < 4 → (((message msg).extract a e).get! (64 * j + 4 * q.val + k)).toNat = byteAt msg (a + 64 * j) (min 64 (e - (a + 64 * j))) (4 * q.val + k) := fun k hk => by
      rw [get_part msg small a e _ h]; unfold byteAt
      have := q.isLt
      by_cases c : 64 * j + 4 * q.val + k < e - a
      · rw [ite_eq_left c, ite_eq_left (by omega)]; congr 2; omega
      · rw [ite_eq_right c, ite_eq_right (by omega)]
    simp only [Blake3.wordsLE, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [word_of, b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega)]; rfl
  unfold V quad
  simp only [w]
  rfl

/-- The counter counts modulo `2^64` in both. -/
theorem counter (h : CV) (m : Block) (t : Nat) (n f : Nat) : compress h m t.toUInt64.toNat n f = compress h m t n f := by
  have e : t.toUInt64.toNat = t % 2 ^ 64 := by simp [Nat.toUInt64]
  have a : word (t % 2 ^ 64) = word t := by apply Fin.ext; simp only [word]; omega
  have b : word (t % 2 ^ 64 / 2 ^ 32) = word (t / 2 ^ 32) := by apply Fin.ext; simp only [word]; omega
  unfold compress start; rw [e, a, b]

theorem first_eq (v : Vector UInt32 16) : H (Blake3.first8 v) = (V v).first := by
  simp only [H, Blake3.first8, Vector.getElem_ofFn]; rfl

/-- The compression in the proof's terms, first eight words, with `t`, `len` and `flags` as numbers. -/
theorem step_eq (h : Vector UInt32 8) (m : Vector UInt32 16) (t : Nat) (len flags : UInt32) :
    H (Blake3.first8 (Blake3.BLAKE3_COMPRESS h m t.toUInt64 len flags)) = (compress (H h) (V m) t len.toNat flags.toNat).first := by
  rw [first_eq, compress_eq, counter]

/-- What is added to the flags of a root. -/
def rootBit (r : Bool) : UInt32 := if r then Blake3.ROOT else 0

/-- The chaining value of a node; of a root, the first half of its first output. -/
def value (n : Blake3.Node) (r : Bool) : CV := H (Blake3.first8 (Blake3.BLAKE3_COMPRESS n.h n.m n.t n.len (n.flags ||| rootBit r)))

theorem no_root (f : UInt32) : f ||| rootBit false = f := by apply UInt32.toNat_inj.mp; simp [rootBit]

theorem value_cv (n : Blake3.Node) : value n false = H n.cv := by unfold value Blake3.Node.cv; rw [no_root]

theorem iv_eq : H Blake3.IV = iv := rfl

/-- The flags of block `j` of a chunk of `k + 1` blocks. -/
def flagsOf (k j : Nat) : UInt32 := 0 ||| (if j = 0 then Blake3.CHUNK_START else 0) ||| (if j + 1 = k + 1 then Blake3.CHUNK_END else 0)

theorem flags_eq (k j : Nat) (r : Bool) :
    (flagsOf k j ||| rootBit r).toNat = (if j = 0 then 1 else 0) + rootFlag r + (if j = k then 2 else 0) := by
  unfold flagsOf rootBit rootFlag
  have e : (j + 1 = k + 1) = (j = k) := by simp
  simp only [e]
  split <;> split <;> cases r <;> rfl

/-- The blocks of a chunk before its last. -/
theorem prior_eq (msg : List Nat) (small : ∀ b ∈ msg, b < 256) (i n : Nat) (h : 1024 * i + n ≤ msg.length) :
    ∀ k, k ≤ (n - 1) / 64 →
      H ((List.range' 0 k).foldl (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE ((message msg).extract (1024 * i) (1024 * i + n)) (64 * j) 16)
        i.toUInt64 64 (flagsOf ((n - 1) / 64) j))) Blake3.IV) = prior (operations msg) (1024 * i) k
  | 0, _ => iv_eq
  | k + 1, le => by
    have f := flags_eq ((n - 1) / 64) k false
    rw [no_root, ite_eq_right (by omega : ¬ k = (n - 1) / 64)] at f
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, step_eq, prior_eq msg small i n h k (by omega), Nat.zero_add, f,
      block_eq msg small _ _ k h (by omega), show min 64 (1024 * i + n - (1024 * i + 64 * k)) = 64 by omega]
    show _ = (compress _ (block msg (1024 * i + 64 * k) 64) (1024 * i / 1024) 64 _).first
    rw [Nat.mul_div_cancel_left i (by omega : 0 < 1024)]
    rfl

/-- A chunk of `n` bytes: its last block, after the blocks before it. -/
theorem chunk_node (c : ByteArray) (i n : Nat) (sz : c.size = n) : Blake3.chunkNode Blake3.IV 0 c i =
    { h := (List.range' 0 ((n - 1) / 64)).foldl (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE c (64 * j) 16) i.toUInt64 64 (flagsOf ((n - 1) / 64) j))) Blake3.IV
      m := Blake3.wordsLE c (64 * ((n - 1) / 64)) 16, t := i.toUInt64, len := (n - 64 * ((n - 1) / 64)).toUInt32, flags := flagsOf ((n - 1) / 64) ((n - 1) / 64) } := by
  have blocks : Blake3.blockCount n = (n - 1) / 64 + 1 := by unfold Blake3.blockCount; omega
  unfold Blake3.chunkNode
  simp only [sz, blocks, Nat.add_sub_cancel, Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, flagsOf]

theorem leaf_eq (msg : List Nat) (small : ∀ b ∈ msg, b < 256) (i n : Nat) (r : Bool) (le : n ≤ 1024) (h : 1024 * i + n ≤ msg.length) (e : Nat)
    (he : min e msg.length = 1024 * i + n) :
    value (Blake3.chunkNode Blake3.IV 0 ((message msg).extract (1024 * i) e) i) r = (operations msg).leaf (1024 * i) n r := by
  have ex : (message msg).extract (1024 * i) e = (message msg).extract (1024 * i) (1024 * i + n) := by
    apply ByteArray.ext; rw [ByteArray.data_extract, ByteArray.data_extract]
    apply Array.ext_getElem?; intro k
    have s : (message msg).data.size = msg.length := message_size msg
    rw [Array.getElem?_extract, Array.getElem?_extract, s, he, Nat.min_eq_left h]
  have sz : ((message msg).extract (1024 * i) (1024 * i + n)).size = n := by rw [ByteArray.size_extract, message_size]; omega
  have len : (n - 64 * ((n - 1) / 64)).toUInt32.toNat = n - 64 * ((n - 1) / 64) := by simp [Nat.toUInt32]; omega
  rw [ex, chunk_node _ i n sz]
  unfold value
  rw [step_eq, prior_eq msg small i n h _ (Nat.le_refl _), len, flags_eq, block_eq msg small _ _ _ h (by omega), ite_eq_left rfl,
    show min 64 (1024 * i + n - (1024 * i + 64 * ((n - 1) / 64))) = n - 64 * ((n - 1) / 64) by omega]
  show _ = (compress _ (block msg (1024 * i + 64 * ((n - 1) / 64)) (n - 64 * ((n - 1) / 64))) (1024 * i / 1024) _ _).first
  rw [Nat.mul_div_cancel_left i (by omega : 0 < 1024)]

/-- The chunks of a message, as the specification makes them. -/
def chunks (msg : List Nat) : Array Blake3.Node :=
  (Array.range (max 1 ((msg.length + 1023) / 1024))).map fun i => Blake3.chunkNode Blake3.IV 0 ((message msg).extract (1024 * i) (1024 * (i + 1))) i

/-- A parent of two nodes. -/
theorem parent_eq (msg : List Nat) (x y : Vector UInt32 8) (r : Bool) :
    value (Blake3.parentNode Blake3.IV 0 x y) r = (operations msg).parent (H x) (H y) r := by
  have m : V (x ++ y) = parentBlock (H x) (H y) := by
    have l : ∀ i (h : i < 8), (x ++ y)[i]'(by omega) = x[i] := fun i h => Vector.getElem_append_left h
    have g : ∀ i (h : i < 8), (x ++ y)[8 + i]'(by omega) = y[i] := fun i h => by rw [Vector.getElem_append_right (by omega) (by omega)]; congr 1; omega
    unfold V quad parentBlock H
    congr 1
    · exact congr (congr (congr (congrArg Quad.mk (congrArg W (l 0 (by omega)))) (congrArg W (l 1 (by omega)))) (congrArg W (l 2 (by omega)))) (congrArg W (l 3 (by omega)))
    · exact congr (congr (congr (congrArg Quad.mk (congrArg W (l 4 (by omega)))) (congrArg W (l 5 (by omega)))) (congrArg W (l 6 (by omega)))) (congrArg W (l 7 (by omega)))
    · exact congr (congr (congr (congrArg Quad.mk (congrArg W (g 0 (by omega)))) (congrArg W (g 1 (by omega)))) (congrArg W (g 2 (by omega)))) (congrArg W (g 3 (by omega)))
    · exact congr (congr (congr (congrArg Quad.mk (congrArg W (g 4 (by omega)))) (congrArg W (g 5 (by omega)))) (congrArg W (g 6 (by omega)))) (congrArg W (g 7 (by omega)))
  have f : ((0 ||| Blake3.PARENT) ||| rootBit r).toNat = rootFlag r + 4 := by cases r <;> rfl
  show H (Blake3.first8 (Blake3.BLAKE3_COMPRESS Blake3.IV (x ++ y) (Nat.toUInt64 0) 64 ((0 ||| Blake3.PARENT) ||| rootBit r))) = _
  rw [step_eq, m, f]; rfl

/-- **The tree.** Over `b` bytes from chunk `i`, which are whole chunks or go to the end of the message. -/
theorem tree_eq (msg : List Nat) (small : ∀ b ∈ msg, b < 256) (r : Bool) (b i : Nat) (h : 1024 * i + b ≤ msg.length)
    (whole : b % 1024 = 0 ∧ 0 < b ∨ 1024 * i + b = msg.length) (some_ : 0 < b ∨ i = 0) :
    value (Blake3.tree.go Blake3.IV 0 (chunks msg) i (max 1 ((b + 1023) / 1024))) r = serial (operations msg) (1024 * i) b r := by
  induction b using Nat.strongRecOn generalizing i r with
  | _ b ih =>
    by_cases s : b ≤ 1024
    · have one : max 1 ((b + 1023) / 1024) = 1 := by omega
      rw [one, Blake3.tree.go, dite_eq_left (Nat.le_refl 1), serial_small _ _ _ _ s, ← leaf_eq msg small i b r s h (1024 * (i + 1)) (by omega)]
      have l : i < max 1 ((msg.length + 1023) / 1024) := by omega
      congr 1
      simp [chunks, l]
    · have hn : ¬ max 1 ((b + 1023) / 1024) ≤ 1 := by omega
      have k : max 1 ((b + 1023) / 1024) - 1 = (b - 1) / 1024 := by omega
      have hpos : (b - 1) / 1024 ≠ 0 := by omega
      have high := Nat.log2_self_le hpos
      have low := Nat.two_pow_pos ((b - 1) / 1024).log2
      have c : cut b = 1024 * 2 ^ ((b - 1) / 1024).log2 := rfl
      have lc : Blake3.leftCount (max 1 ((b + 1023) / 1024)) = 2 ^ ((b - 1) / 1024).log2 := by unfold Blake3.leftCount; rw [k]
      rw [Blake3.tree.go, dite_eq_right hn, serial_split _ _ _ _ (by omega)]
      simp only [lc]
      rw [parent_eq msg, c]
      obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ ((b - 1) / 1024).log2 := ⟨_, rfl⟩
      rw [← hp] at high low ⊢
      have L := ih (1024 * p) (by omega) false i (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      have R := ih (b - 1024 * p) (by omega) false (i + p) (by omega) (by omega) (Or.inl (by omega))
      rw [value_cv, show max 1 ((1024 * p + 1023) / 1024) = p by omega] at L
      rw [value_cv, show max 1 ((b - 1024 * p + 1023) / 1024) = max 1 ((b + 1023) / 1024) - p by omega, show 1024 * (i + p) = 1024 * i + 1024 * p by omega] at R
      rw [L, R]

/-- The first 32 bytes of what the specification writes out: the first eight words, the least byte of each first. -/
theorem bytes_eq (v : Vector UInt32 16) (rest : List UInt32) :
    ((Blake3.bytesLE (v.toList ++ rest)).extract 0 32).data.toList.map UInt8.toNat = serialize (V v).first := by
  obtain ⟨⟨l⟩, e⟩ := v
  match l, e with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15], _ =>
    have b : ∀ x : UInt32, [x.toUInt8.toNat, (x >>> 8).toUInt8.toNat, (x >>> 16).toUInt8.toNat, (x >>> 24).toUInt8.toNat] =
        [(W x).val % 256, (W x).val / 256 % 256, (W x).val / 65536 % 256, (W x).val / 16777216 % 256] := fun x => by
      simp [W, Nat.shiftRight_eq_div_pow]
    let q := fun x : UInt32 => [x.toUInt8.toNat, (x >>> 8).toUInt8.toNat, (x >>> 16).toUInt8.toNat, (x >>> 24).toUInt8.toNat]
    simp only [Blake3.bytesLE, ByteArray.data_extract, List.extract_toArray, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    have r : ∀ x, q x = [(W x).val % 256, (W x).val / 256 % 256, (W x).val / 65536 % 256, (W x).val / 16777216 % 256] := b
    show q x0 ++ (q x1 ++ (q x2 ++ (q x3 ++ (q x4 ++ (q x5 ++ (q x6 ++ (q x7 ++ []))))))) = _
    simp only [r]
    rfl

/-- **The hash of a message as it is specified is the one of the proof**, for every message. -/
theorem blake3_eq (msg : List Nat) (small : ∀ b ∈ msg, b < 256) : blake3 msg = digest msg := by
  have t := tree_eq msg small true msg.length 0 (by omega) (Or.inr (by omega)) (Or.inr rfl)
  obtain ⟨n, hn⟩ : ∃ n, n = Blake3.tree.go Blake3.IV 0 (chunks msg) 0 (max 1 ((msg.length + 1023) / 1024)) := ⟨_, rfl⟩
  have tree : Blake3.tree Blake3.IV 0 (chunks msg) = n := by rw [hn]; unfold Blake3.tree; congr 1; simp [chunks]
  have counts : n.t = Nat.toUInt64 0 := by
    rw [hn]
    by_cases s : msg.length ≤ 1024
    · rw [show max 1 ((msg.length + 1023) / 1024) = 1 by omega, Blake3.tree.go, dite_eq_left (Nat.le_refl 1)]
      have l : 0 < max 1 ((msg.length + 1023) / 1024) := by omega
      rw [show (chunks msg)[0]! = Blake3.chunkNode Blake3.IV 0 ((message msg).extract (1024 * 0) (1024 * (0 + 1))) 0 by simp [chunks, l]]
      simp only [Blake3.chunkNode, Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    · rw [Blake3.tree.go, dite_eq_right (by omega)]; rfl
  unfold digest
  rw [← show 1024 * 0 = 0 from rfl, ← t, ← hn]
  unfold blake3 Blake3.hash Blake3.blake3
  rw [message_size]
  show ((Blake3.output (Blake3.tree Blake3.IV 0 (chunks msg)) 32).data.toList.map UInt8.toNat) = _
  rw [tree]
  unfold Blake3.output value
  rw [first_eq, counts]
  exact bytes_eq (Blake3.BLAKE3_COMPRESS n.h n.m (Nat.toUInt64 0) n.len (n.flags ||| Blake3.ROOT)) []

end Specified
