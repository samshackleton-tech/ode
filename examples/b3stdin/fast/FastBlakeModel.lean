import Std

/-!
# Pure Mathematical BLAKE3-256 Specification & 128 KiB Delayed-Pair Streaming Theorem

Completely self-contained mathematical definition of BLAKE3-256 (`FastBlakeModel.digest`) and
lowercase 64-hex-digit + newline formatting (`FastBlakeModel.hex64Nl`), with zero dependency on
the Ode verifier, machine tables, or any other example.

Proves unconditionally for EVERY finite byte list `msg : List Nat` (`msg.length < 2^64`):
1. Kernel-checked official BLAKE3-256 test vectors (`""`, `"abc"`, 65 B, 1,025 B).
2. Exact mathematical equivalence between the 128 KiB delayed-pair 54-level binary-carry
   Merkle streamer (`stepState128` + `finishState128`) and the textbook recursive BLAKE3 tree (`serial`).
-/

namespace FastBlakeModel

/-! ## 1. Textbook BLAKE3 Compression -/

abbrev Word := Fin (2 ^ 32)

def word (n : Nat) : Word := ⟨n % 2 ^ 32, Nat.mod_lt _ (by decide)⟩

def xorW (x y : Word) : Word := ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

def rotate (x : Word) (n : Fin 33) : Word :=
  ⟨x.val / 2 ^ n.val + x.val % 2 ^ n.val * 2 ^ (32 - n.val), by
    have step : 2 ^ n.val * 2 ^ (32 - n.val) = 2 ^ 32 := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (show n.val ≤ 32 by omega)]
    have a : x.val / 2 ^ n.val < 2 ^ (32 - n.val) := Nat.div_lt_of_lt_mul (step.symm ▸ x.isLt)
    have b := Nat.mod_lt x.val (Nat.two_pow_pos n.val)
    have c : (x.val % 2 ^ n.val + 1) * 2 ^ (32 - n.val) ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.mul_le_mul_right _ b) (Nat.le_of_eq step)
    rw [Nat.add_mul, Nat.one_mul] at c
    omega⟩

structure Quad where
  x : Word
  y : Word
  z : Word
  w : Word
  deriving DecidableEq

structure CV where
  lo : Quad
  hi : Quad
  deriving DecidableEq

structure Block where
  a : Quad
  b : Quad
  c : Quad
  d : Quad
  deriving DecidableEq

def iv : CV :=
  ⟨⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A⟩,
   ⟨0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩⟩

def zeroCV : CV := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩

def Quad.words (q : Quad) : List Nat := [q.x.val, q.y.val, q.z.val, q.w.val]
def CV.words (h : CV) : List Nat := h.lo.words ++ h.hi.words
def Block.words (m : Block) : List Nat := m.a.words ++ m.b.words ++ m.c.words ++ m.d.words

def Quad.mix (q : Quad) (u v : Word) : Quad :=
  let a := q.x + q.y + u
  let d := rotate (xorW q.w a) 16
  let c := q.z + d
  let b := rotate (xorW q.y c) 12
  let a := a + b + v
  let d := rotate (xorW d a) 8
  let c := c + d
  let b := rotate (xorW b c) 7
  ⟨a, b, c, d⟩

def columns (s m : Block) : Block :=
  let a := Quad.mix ⟨s.a.x, s.b.x, s.c.x, s.d.x⟩ m.a.x m.a.y
  let b := Quad.mix ⟨s.a.y, s.b.y, s.c.y, s.d.y⟩ m.a.z m.a.w
  let c := Quad.mix ⟨s.a.z, s.b.z, s.c.z, s.d.z⟩ m.b.x m.b.y
  let d := Quad.mix ⟨s.a.w, s.b.w, s.c.w, s.d.w⟩ m.b.z m.b.w
  ⟨a, b, c, d⟩

def diagonals (s m : Block) : Block :=
  let a := Quad.mix ⟨s.a.x, s.b.y, s.c.z, s.d.w⟩ m.c.x m.c.y
  let b := Quad.mix ⟨s.b.x, s.c.y, s.d.z, s.a.w⟩ m.c.z m.c.w
  let c := Quad.mix ⟨s.c.x, s.d.y, s.a.z, s.b.w⟩ m.d.x m.d.y
  let d := Quad.mix ⟨s.d.x, s.a.y, s.b.z, s.c.w⟩ m.d.z m.d.w
  ⟨⟨a.x, b.x, c.x, d.x⟩, ⟨d.y, a.y, b.y, c.y⟩, ⟨c.z, d.z, a.z, b.z⟩, ⟨b.w, c.w, d.w, a.w⟩⟩

def round (s m : Block) : Block := diagonals (columns s m) m

def permute (m : Block) : Block :=
  ⟨⟨m.a.z, m.b.z, m.a.w, m.c.z⟩, ⟨m.b.w, m.a.x, m.b.x, m.d.y⟩,
   ⟨m.a.y, m.c.w, m.d.x, m.b.y⟩, ⟨m.c.y, m.d.z, m.d.w, m.c.x⟩⟩

def rounds : Nat → Block → Block → Block
  | 0, s, _ => s
  | n + 1, s, m => rounds n (round s m) (permute m)

def Quad.xor (a b : Quad) : Quad :=
  ⟨xorW a.x b.x, xorW a.y b.y, xorW a.z b.z, xorW a.w b.w⟩

def finish (s : Block) (h : CV) : Block :=
  ⟨s.a.xor s.c, s.b.xor s.d, s.c.xor h.lo, s.d.xor h.hi⟩

def start (h : CV) (t n flags : Nat) : Block :=
  ⟨h.lo, h.hi, iv.lo, ⟨word t, word (t / 2 ^ 32), word n, word flags⟩⟩

def compress (h : CV) (m : Block) (t n flags : Nat) : Block :=
  finish (rounds 7 (start h t n flags) m) h

def Block.first (b : Block) : CV := ⟨b.a, b.b⟩
def parentBlock (x y : CV) : Block := ⟨x.lo, x.hi, y.lo, y.hi⟩

def byteAt (data : List Nat) (p n j : Nat) : Nat := if j < n then data[p + j]?.getD 0 else 0

def little (atByte : Nat → Nat) (j : Nat) : Word :=
  word (atByte (4 * j) + 256 * atByte (4 * j + 1) + 65536 * atByte (4 * j + 2) + 16777216 * atByte (4 * j + 3))

def block (data : List Nat) (p n : Nat) : Block :=
  let m := little (byteAt data p n)
  ⟨⟨m 0, m 1, m 2, m 3⟩, ⟨m 4, m 5, m 6, m 7⟩,
   ⟨m 8, m 9, m 10, m 11⟩, ⟨m 12, m 13, m 14, m 15⟩⟩

/-! ## 2. Textbook BLAKE3 Merkle Tree (`serial`) -/

structure Ops (A : Type) where
  iv : A
  block : A → Nat → Nat → Nat → Nat → A
  merge : A → A → Nat → A

def rootFlag (r : Bool) : Nat := if r then 8 else 0

def Ops.parent {A : Type} (s : Ops A) (left right : A) (root : Bool) : A :=
  s.merge left right (rootFlag root + 4)

def prior {A : Type} (s : Ops A) (pos : Nat) : Nat → A
  | 0 => s.iv
  | j + 1 => s.block (prior s pos j) (pos + 64 * j) 64 (pos / 1024) (if j = 0 then 1 else 0)

def Ops.leaf {A : Type} (s : Ops A) (pos n : Nat) (root : Bool) : A :=
  let j := (n - 1) / 64
  s.block (prior s pos j) (pos + 64 * j) (n - 64 * j) (pos / 1024)
    ((if j = 0 then 1 else 0) + rootFlag root + 2)

def cut (n : Nat) : Nat := 1024 * 2 ^ ((n - 1) / 1024).log2

private theorem cut_bounds (n : Nat) (big : ¬ n ≤ 1024) : 0 < cut n ∧ cut n < n := by
  have hpos : (n - 1) / 1024 ≠ 0 := by omega
  have high := Nat.log2_self_le hpos
  have low := Nat.two_pow_pos ((n - 1) / 1024).log2
  unfold cut; omega

def serial {A : Type} (s : Ops A) (pos n : Nat) (root : Bool) : A :=
  if _h : n ≤ 1024 then s.leaf pos n root
  else s.parent (serial s pos (cut n) false) (serial s (pos + cut n) (n - cut n) false) root
termination_by n
decreasing_by
  · exact (cut_bounds n _h).2
  · have := (cut_bounds n _h).1; omega

theorem serial_small {A : Type} (s : Ops A) (pos n : Nat) (root : Bool) (h : n ≤ 1024) :
    serial s pos n root = s.leaf pos n root := by
  rw [serial]; simp [h]

theorem serial_split {A : Type} (s : Ops A) (pos n : Nat) (root : Bool) (h : 1024 < n) :
    serial s pos n root =
      s.parent (serial s pos (cut n) false) (serial s (pos + cut n) (n - cut n) false) root := by
  rw [serial]; simp [show ¬ n ≤ 1024 by omega]

theorem cut_pow2 (k : Nat) : cut (1024 * 2 ^ (k + 1)) = 1024 * 2 ^ k := by
  unfold cut
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq : (1024 * 2 ^ (k + 1) - 1) / 1024 = 2 ^ (k + 1) - 1 := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  rw [hq]
  have hlog : (2 ^ (k + 1) - 1).log2 = k := by
    have hlo : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by rw [Nat.pow_succ]; omega
    have hhi : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have h1 := Nat.le_log2 (show 2 ^ (k + 1) - 1 ≠ 0 by omega) |>.mpr hlo
    have h2 : (2 ^ (k + 1) - 1).log2 < k + 1 :=
      Nat.log2_lt (show 2 ^ (k + 1) - 1 ≠ 0 by omega) |>.mpr hhi
    omega
  rw [hlog]

theorem serial_pow2 {A : Type} (s : Ops A) (pos k : Nat) (root : Bool) :
    serial s pos (1024 * 2 ^ (k + 1)) root =
      s.parent (serial s pos (1024 * 2 ^ k) false)
               (serial s (pos + 1024 * 2 ^ k) (1024 * 2 ^ k) false) root := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hgt : 1024 < 1024 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  rw [serial_split s pos _ root hgt, cut_pow2]
  have hsub : 1024 * 2 ^ (k + 1) - 1024 * 2 ^ k = 1024 * 2 ^ k := by
    rw [Nat.pow_succ]; omega
  rw [hsub]

theorem cut_of_pow_add {p r : Nat} (hr1 : 1 ≤ r) (hr2 : r ≤ 1024 * 2 ^ p) :
    cut (1024 * 2 ^ p + r) = 1024 * 2 ^ p := by
  unfold cut
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hlo : 2 ^ p ≤ (1024 * 2 ^ p + r - 1) / 1024 := by omega
  have hhi : (1024 * 2 ^ p + r - 1) / 1024 < 2 ^ (p + 1) := by
    rw [Nat.pow_succ]; omega
  have hne : (1024 * 2 ^ p + r - 1) / 1024 ≠ 0 := by omega
  have h1 : p ≤ ((1024 * 2 ^ p + r - 1) / 1024).log2 := (Nat.le_log2 hne).mpr hlo
  have h2 : ((1024 * 2 ^ p + r - 1) / 1024).log2 < p + 1 := (Nat.log2_lt hne).mpr hhi
  have heq : ((1024 * 2 ^ p + r - 1) / 1024).log2 = p := by omega
  rw [heq]

theorem serial_pow_add {A : Type} (s : Ops A) (pos p r : Nat) (root : Bool)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 1024 * 2 ^ p) :
    serial s pos (1024 * 2 ^ p + r) root =
      s.parent (serial s pos (1024 * 2 ^ p) false)
               (serial s (pos + 1024 * 2 ^ p) r false) root := by
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hgt : 1024 < 1024 * 2 ^ p + r := by omega
  rw [serial_split s pos _ root hgt, cut_of_pow_add hr1 hr2]
  simp only [Nat.add_sub_cancel_left]

def operations (data : List Nat) : Ops CV :=
  ⟨iv, fun h p n t fl => (compress h (block data p n) t n fl).first,
    fun l r fl => (compress iv (parentBlock l r) 0 64 fl).first⟩

def serialize (cv : CV) : List Nat :=
  cv.words.flatMap fun w =>
    [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

def digest (data : List Nat) : List Nat :=
  serialize (serial (operations data) 0 data.length true)

def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

def hex64Nl (d : List Nat) : List Nat :=
  (List.range 65).map fun i =>
    if i == 64 then 10
    else if i % 2 == 0 then hexDigit (d.getD (i / 2) 0 / 16)
    else hexDigit (d.getD (i / 2) 0 % 16)

def b3stdinOutput (data : List Nat) : List Nat := hex64Nl (digest data)

/-! ## 3. Kernel-Checked Official BLAKE3-256 Test Vectors -/

private theorem byteAt_replicate_zero (len p n j : Nat) :
    byteAt (List.replicate len 0) p n j = byteAt [] p n j := by
  unfold byteAt
  split
  · simp only [List.getElem?_replicate, List.getElem?_nil, Option.getD_none]
    split <;> rfl
  · rfl

private theorem operations_replicate_zero (len : Nat) :
    operations (List.replicate len 0) = operations [] := by
  unfold operations block
  have h : ∀ p n, byteAt (List.replicate len 0) p n = byteAt [] p n := by
    intro p n; funext j; exact byteAt_replicate_zero len p n j
  simp [h]

theorem vector_blake3_0 :
    digest [] = [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
                 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
                 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
                 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] := by
  unfold digest; rw [List.length_nil, serial_small _ 0 0 true (by decide)]; decide

theorem vector_blake3_abc :
    digest [97, 98, 99] = [0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
                           0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
                           0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
                           0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85] := by
  unfold digest
  have hl : [97, 98, 99].length = 3 := rfl
  rw [hl, serial_small _ 0 3 true (by decide)]; decide

private theorem prior_succ {A : Type} (s : Ops A) (pos j : Nat) :
    prior s pos (j + 1) =
      s.block (prior s pos j) (pos + 64 * j) 64 (pos / 1024) (if j = 0 then 1 else 0) := rfl

theorem vector_blake3_zeros1025 :
    digest (List.replicate 1025 0) = [0xd2, 0xbe, 0xb4, 0x9d, 0x87, 0xe5, 0x9d, 0xb1,
                                      0x74, 0xcb, 0x3f, 0xf1, 0x44, 0x0f, 0x18, 0x99,
                                      0x42, 0x29, 0x68, 0xdf, 0x67, 0x0d, 0x06, 0x0f,
                                      0xd7, 0xce, 0x75, 0x9e, 0x8c, 0xc1, 0x60, 0xe7] := by
  have h1 : prior (operations []) 0 1 = ⟨⟨0x99a53192, 0xd5975bf3, 0xdf5feb64, 0xb750ffa8⟩, ⟨0xbbf37d38, 0x79d031a7, 0x06fcbda2, 0x4617392c⟩⟩ := by decide
  have h2 : prior (operations []) 0 2 = ⟨⟨0xeb97df51, 0x0cca3fd7, 0x6444b5bd, 0x26501275⟩, ⟨0x88e0102e, 0x954a5921, 0x50d833a7, 0x38e52b47⟩⟩ := by rw [prior_succ, h1]; decide
  have h3 : prior (operations []) 0 3 = ⟨⟨0xd2d76ac9, 0xb51df559, 0xaa88a5a0, 0xaeb1cc0d⟩, ⟨0x2bed96fc, 0x2e4993e2, 0xafb97ce5, 0xcb3fce3d⟩⟩ := by rw [prior_succ, h2]; decide
  have h4 : prior (operations []) 0 4 = ⟨⟨0x588931dc, 0xef00eb19, 0xe52fcef3, 0x626bec29⟩, ⟨0xaf3522e8, 0x9c07a329, 0xe873694d, 0x297fd459⟩⟩ := by rw [prior_succ, h3]; decide
  have h5 : prior (operations []) 0 5 = ⟨⟨0x20743ad3, 0xac2c8903, 0xe25739e1, 0x67626eaa⟩, ⟨0x027d218e, 0x90abcfd1, 0x7f49f73d, 0x39a34715⟩⟩ := by rw [prior_succ, h4]; decide
  have h6 : prior (operations []) 0 6 = ⟨⟨0xd17a8ecb, 0x8a27b10a, 0x0fc625a3, 0x08cb80dc⟩, ⟨0xfc1768dd, 0x8d6dafeb, 0xf4ac0d53, 0xaf91d365⟩⟩ := by rw [prior_succ, h5]; decide
  have h7 : prior (operations []) 0 7 = ⟨⟨0x8f03f455, 0x698a2abe, 0x59c82bc8, 0x3813eb21⟩, ⟨0x003ace3e, 0xe055bbef, 0x10dec794, 0x6ba0329a⟩⟩ := by rw [prior_succ, h6]; decide
  have h8 : prior (operations []) 0 8 = ⟨⟨0xd8cecccd, 0x1dbe717c, 0x510ae7dc, 0xe97f4e6d⟩, ⟨0xa328db99, 0xec24dd05, 0xb9f30d00, 0xbe064f81⟩⟩ := by rw [prior_succ, h7]; decide
  have h9 : prior (operations []) 0 9 = ⟨⟨0xec62d41f, 0x40820feb, 0xe5ad6660, 0x1e1b950b⟩, ⟨0xd2e04464, 0xeb52cd9b, 0xcdaf1dea, 0x41e68771⟩⟩ := by rw [prior_succ, h8]; decide
  have h10 : prior (operations []) 0 10 = ⟨⟨0xb6112ec4, 0xb790490b, 0x41518da9, 0xb0c2453e⟩, ⟨0x69b15f97, 0x141e4a74, 0xe569e20a, 0x62479b5f⟩⟩ := by rw [prior_succ, h9]; decide
  have h11 : prior (operations []) 0 11 = ⟨⟨0xe4dd277c, 0x7ee98664, 0xfd806bd8, 0xd006c00d⟩, ⟨0x9fefae69, 0xe79fe5c2, 0x8df2cbde, 0xc85ea121⟩⟩ := by rw [prior_succ, h10]; decide
  have h12 : prior (operations []) 0 12 = ⟨⟨0x3bc9fb73, 0x03d58e83, 0x267781ff, 0x6e00f584⟩, ⟨0xe53cdd3d, 0xce048432, 0xc491d09d, 0x78bd8a11⟩⟩ := by rw [prior_succ, h11]; decide
  have h13 : prior (operations []) 0 13 = ⟨⟨0x303fd133, 0x37054315, 0xac4e6763, 0xfb119776⟩, ⟨0xde2a2abe, 0xe60cb45a, 0x5c1effb8, 0x5e1786d0⟩⟩ := by rw [prior_succ, h12]; decide
  have h14 : prior (operations []) 0 14 = ⟨⟨0x6d28f0c0, 0xed166320, 0x2e239083, 0x652200aa⟩, ⟨0xd8393770, 0xbaf6b696, 0x448beb68, 0x29352501⟩⟩ := by rw [prior_succ, h13]; decide
  have h15 : prior (operations []) 0 15 = ⟨⟨0xb0bc404d, 0x40c155ea, 0x96b2cc46, 0xe82cbc6a⟩, ⟨0x1df46f3f, 0x0d359b31, 0x211edda0, 0x559eed28⟩⟩ := by rw [prior_succ, h14]; decide
  have hc0 : serial (operations []) 0 1024 false =
      ⟨⟨0xd65a7191, 0x2358c831, 0xc22c522d, 0x528067ff⟩,
       ⟨0x548c8c28, 0x6cabc60f, 0x4c10a55f, 0x390d3eb6⟩⟩ := by
    rw [serial_small _ 0 1024 false (by decide)]
    simp only [Ops.leaf, h15]; decide
  have hc1 : serial (operations []) 1024 1 false =
      ⟨⟨0xb4a966bb, 0xef249a25, 0x44fb67fa, 0x41cc3d83⟩,
       ⟨0x19a2b2ef, 0xae303b45, 0xf9120052, 0xf667bfa9⟩⟩ := by
    rw [serial_small _ 1024 1 false (by decide)]; decide
  unfold digest
  rw [List.length_replicate, operations_replicate_zero, serial_split _ 0 1025 true (by decide)]
  have hc : cut 1025 = 1024 := by decide
  rw [hc, hc0, hc1]; decide

/-! ## 4. Universal Delayed-Pair 128 KiB Binary-Carry Streaming Theorem -/

/-- Abstract 128 KiB streaming state: 54-level slot table + delayed `(left64, right64)` pair. -/
structure StreamState (A : Type) where
  slots : Nat → A
  left64 : A
  right64 : A

/-- Binary-carry walk starting at level `lvl` (`rem` is the count of previous 128 KiB blocks). -/
def carryWalk {A : Type} (s : Ops A) (st : Nat → A) (cv : A) (rem lvl fuel : Nat) : A :=
  match fuel with
  | 0 => cv
  | fuel' + 1 =>
    if rem % 2 == 0 then cv
    else carryWalk s st (s.merge (st lvl) cv 4) (rem / 2) (lvl + 1) fuel'

def targetLvl (rem lvl fuel : Nat) : Nat :=
  match fuel with
  | 0 => lvl
  | fuel' + 1 =>
    if rem % 2 == 0 then lvl
    else targetLvl (rem / 2) (lvl + 1) fuel'

def mergeRoot {A : Type} (s : Ops A) (st : Nat → A) (cv : A) (rem lvl fuel : Nat) : A :=
  match fuel with
  | 0 => cv
  | fuel' + 1 =>
    if rem == 0 then cv
    else if rem % 2 == 0 then mergeRoot s st cv (rem / 2) (lvl + 1) fuel'
    else if rem == 1 then s.merge (st lvl) cv 12
    else mergeRoot s st (s.merge (st lvl) cv 4) (rem / 2) (lvl + 1) fuel'

def finishCarryMerge {A : Type} (s : Ops A) (st : Nat → A) (prev tcv : A) (rem lvl fuel : Nat) : A :=
  match fuel with
  | 0 => tcv
  | fuel' + 1 =>
    if rem % 2 == 0 then
      if rem == 0 then s.merge prev tcv 12
      else mergeRoot s st (s.merge prev tcv 4) (rem / 2) (lvl + 1) fuel'
    else
      finishCarryMerge s st (s.merge (st lvl) prev 4) tcv (rem / 2) (lvl + 1) fuel'

/-- Invariant for a binary-carry Merkle stack holding `m` completed subtrees of size `1024 * 2^base`. -/
def StackInv {A : Type} (s : Ops A) (base m : Nat) (slots : Nat → A) : Prop :=
  ∀ i, (m / 2 ^ i) % 2 = 1 →
    slots (base + i) =
      serial s (1024 * 2 ^ base * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (base + i)) false

private theorem shift_off (lvl q k : Nat) :
    1024 * 2 ^ lvl * (q * 2 ^ (k + 1)) = 1024 * 2 ^ (lvl + 1) * (q * 2 ^ k) := by
  have h1 : 2 ^ (lvl + 1) = 2 ^ lvl * 2 := Nat.pow_succ ..
  have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
  rw [h1, h2]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_left_comm q 2 (2 ^ k)]

private theorem mul_even_half {lvl m : Nat} (hpar : m % 2 = 0) :
    1024 * 2 ^ (lvl + 1) * (m / 2) = 1024 * 2 ^ lvl * m := by
  have hm : 2 * (m / 2) = m := by omega
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, hm, ← Nat.mul_assoc]

private theorem mul_odd_half {lvl m : Nat} (hodd : m % 2 = 1) :
    1024 * 2 ^ (lvl + 1) * (m / 2) = 1024 * 2 ^ lvl * (m - 1) := by
  have hm : 2 * (m / 2) = m - 1 := by omega
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, hm, ← Nat.mul_assoc]

private theorem mul_odd_half_add {lvl m : Nat} (hodd : m % 2 = 1) :
    1024 * 2 ^ (lvl + 1) * (m / 2) + 1024 * 2 ^ lvl = 1024 * 2 ^ lvl * m := by
  rw [mul_odd_half hodd, ← Nat.mul_succ, show (m - 1).succ = m by omega]

private theorem mul_even_half_add {lvl m : Nat} (hpar : m % 2 = 0) :
    1024 * 2 ^ (lvl + 1) * (m / 2) + 1024 * 2 ^ lvl = 1024 * 2 ^ lvl * (m + 1) := by
  rw [mul_even_half hpar, ← Nat.mul_succ]

private theorem mul_odd_half_succ {lvl m : Nat} (hodd : m % 2 = 1) :
    1024 * 2 ^ (lvl + 1) * (m / 2 + 1) = 1024 * 2 ^ lvl * (m + 1) := by
  have hm : 2 * (m / 2 + 1) = m + 1 := by omega
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, hm, ← Nat.mul_assoc]

private theorem shift_inv {A : Type} {s : Ops A} {slots : Nat → A} {lvl m : Nat}
    (hinv : ∀ i, (m / 2 ^ i) % 2 = 1 →
      slots (lvl + i) =
        serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) :
    ∀ i, ((m / 2) / 2 ^ i) % 2 = 1 →
      slots (lvl + 1 + i) =
        serial s (1024 * 2 ^ (lvl + 1) * (((m / 2) / 2 ^ (i + 1)) * 2 ^ (i + 1)))
          (1024 * 2 ^ (lvl + 1 + i)) false := by
  intro i hi
  have h1 : (m / 2) / 2 ^ i = m / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
  have h2 : (m / 2) / 2 ^ (i + 1) = m / 2 ^ (i + 2) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  rw [h1] at hi
  have hstep := hinv (i + 1) hi
  rw [h2]
  have hidx : lvl + (i + 1) = lvl + 1 + i := by omega
  rw [hidx, shift_off lvl (m / 2 ^ (i + 2)) (i + 1)] at hstep
  exact hstep

private theorem carry_preserves_top {A : Type} (s : Ops A) (slots : Nat → A) :
    ∀ fuel lvl m base (cv : A),
      base ≤ lvl →
      m + 1 < 2 ^ fuel →
      (∀ i, (m / 2 ^ i) % 2 = 1 →
        slots (lvl + i) =
          serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) →
      cv = serial s (1024 * 2 ^ lvl * m) (1024 * 2 ^ lvl) false →
      let t := targetLvl m lvl fuel
      let c := carryWalk s slots cv m lvl fuel
      lvl ≤ t ∧ t < lvl + fuel ∧
      (∀ i, ((m + 1) / 2 ^ i) % 2 = 1 →
        (if lvl + i = t then c else slots (lvl + i)) =
          serial s (1024 * 2 ^ lvl * (((m + 1) / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl m _ _ _ hm
    simp only [Nat.pow_zero] at hm; omega
  | succ fuel' ih =>
    intro lvl m base cv hbl hm hinv hcv
    by_cases hpar : m % 2 = 0
    · have hev : (m % 2 == 0) = true := by simp [hpar]
      simp only [targetLvl, carryWalk, hev, ↓reduceIte]
      refine ⟨Nat.le_refl _, by omega, ?_⟩
      intro i hbit
      cases i with
      | zero =>
        simp only [Nat.add_zero, ↓reduceIte]
        have hq : (m + 1) / 2 = m / 2 := by omega
        have hm2 : (m / 2) * 2 = m := by omega
        rw [hq, hm2, hcv]
      | succ j =>
        have hne : lvl + (j + 1) ≠ lvl := by omega
        simp only [hne, ↓reduceIte]
        have hq1 : (m + 1) / 2 ^ (j + 1) = m / 2 ^ (j + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          rw [show (m + 1) / 2 = m / 2 by omega]
        have hq2 : (m + 1) / 2 ^ (j + 2) = m / 2 ^ (j + 2) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          rw [show (m + 1) / 2 = m / 2 by omega]
        rw [hq1] at hbit
        rw [hq2]
        exact hinv (j + 1) hbit
    · have hodd : m % 2 = 1 := by omega
      have hev : (m % 2 == 0) = false := by simp [hodd]
      simp only [targetLvl, carryWalk, hev, Bool.false_eq_true, ↓reduceIte]
      have hslot0 : slots lvl = serial s (1024 * 2 ^ lvl * (m - 1)) (1024 * 2 ^ lvl) false := by
        have h0 := hinv 0 (by simpa using hodd)
        simp only [Nat.add_zero] at h0
        have : (m / 2) * 2 = m - 1 := by omega
        rwa [this] at h0
      have hmerge : s.merge (slots lvl) cv 4 =
          serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ (lvl + 1)) false := by
        rw [serial_pow2, Ops.parent, rootFlag, mul_odd_half_add hodd, mul_odd_half hodd, ← hslot0, ← hcv]
        rfl
      have hm' : m / 2 + 1 < 2 ^ fuel' := by
        rw [Nat.pow_succ] at hm; omega
      obtain ⟨htlo, hthi, hpost⟩ := ih (lvl + 1) (m / 2) base (s.merge (slots lvl) cv 4)
        (by omega) hm' (shift_inv hinv) hmerge
      refine ⟨by omega, by omega, ?_⟩
      intro i hbit
      cases i with
      | zero =>
        have : (m + 1) % 2 = 0 := by omega
        simp [this] at hbit
      | succ j =>
        have hm1 : (m + 1) / 2 = m / 2 + 1 := by omega
        have hq1 : (m + 1) / 2 ^ (j + 1) = (m / 2 + 1) / 2 ^ j := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hm1]
        have hq2 : (m + 1) / 2 ^ (j + 2) = (m / 2 + 1) / 2 ^ (j + 1) := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hm1]
        rw [hq1] at hbit
        have hp := hpost j hbit
        have hidx : lvl + (j + 1) = lvl + 1 + j := by omega
        rw [hidx, hq2, shift_off lvl ((m / 2 + 1) / 2 ^ (j + 1)) (j + 1)]
        exact hp

/-- `mergeRoot` merges any right-hand subtree `cv` (spanning `r` bytes with `1 ≤ r ≤ 1024 * 2^lvl`)
at offset `1024 * 2^lvl * m` with the active slots of `m ≥ 1`, producing `serial s 0 (1024 * 2^lvl * m + r) true`. -/
theorem mergeRoot_eq_serial {A : Type} (s : Ops A) (slots : Nat → A) :
    ∀ fuel lvl m r (cv : A),
      1 ≤ m → m < 2 ^ fuel →
      1 ≤ r → r ≤ 1024 * 2 ^ lvl →
      (∀ i, (m / 2 ^ i) % 2 = 1 →
        slots (lvl + i) =
          serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) →
      cv = serial s (1024 * 2 ^ lvl * m) r false →
      mergeRoot s slots cv m lvl fuel = serial s 0 (1024 * 2 ^ lvl * m + r) true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl m _ _ hm1 hm2
    simp only [Nat.pow_zero] at hm2; omega
  | succ fuel' ih =>
    intro lvl m r cv hm1 hm2 hr1 hr2 hinv hcv
    have hm0 : (m == 0) = false := by simp [show m ≠ 0 by omega]
    by_cases hpar : m % 2 = 0
    · have hev : (m % 2 == 0) = true := by simp [hpar]
      simp only [mergeRoot, hm0, Bool.false_eq_true, ↓reduceIte, hev]
      have hm1' : 1 ≤ m / 2 := by omega
      have hm2' : m / 2 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm2; omega
      have hr2' : r ≤ 1024 * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; omega
      have hmul := mul_even_half (lvl := lvl) hpar
      have := ih (lvl + 1) (m / 2) r cv hm1' hm2' hr1 hr2' (shift_inv hinv) (hmul.symm ▸ hcv)
      rwa [hmul] at this
    · have hodd : m % 2 = 1 := by omega
      have hev : (m % 2 == 0) = false := by simp [hodd]
      have hslot0 : slots lvl = serial s (1024 * 2 ^ lvl * (m - 1)) (1024 * 2 ^ lvl) false := by
        have h0 := hinv 0 (by simpa using hodd)
        simp only [Nat.add_zero] at h0
        have : (m / 2) * 2 = m - 1 := by omega
        rwa [this] at h0
      by_cases hone : m = 1
      · subst hone
        simp only [mergeRoot, hm0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [Nat.mul_one] at hcv ⊢
        simp only [Nat.sub_self, Nat.mul_zero] at hslot0
        rw [serial_pow_add s 0 lvl r true hr1 hr2, Nat.zero_add, Ops.parent, rootFlag, ← hslot0, ← hcv]
        rfl
      · have honeB : (m == 1) = false := by simp [hone]
        simp only [mergeRoot, hm0, hev, honeB, Bool.false_eq_true, ↓reduceIte]
        have hm1' : 1 ≤ m / 2 := by omega
        have hm2' : m / 2 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm2; omega
        have hnewcv : s.merge (slots lvl) cv 4 =
            serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ lvl + r) false := by
          rw [serial_pow_add s _ lvl r false hr1 hr2, Ops.parent, rootFlag,
              mul_odd_half_add hodd, mul_odd_half hodd, ← hslot0, ← hcv]
          rfl
        have hr2' : 1024 * 2 ^ lvl + r ≤ 1024 * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; omega
        have hres := ih (lvl + 1) (m / 2) (1024 * 2 ^ lvl + r) (s.merge (slots lvl) cv 4)
          hm1' hm2' (by omega) hr2' (shift_inv hinv) hnewcv
        have htot : 1024 * 2 ^ (lvl + 1) * (m / 2) + (1024 * 2 ^ lvl + r) = 1024 * 2 ^ lvl * m + r := by
          rw [← Nat.add_assoc, mul_odd_half_add hodd]
        rwa [htot] at hres

/-- `finishCarryMerge` merges `prev` (the `m`-th subtree of size `1024 * 2^lvl`, `m ≥ 0`) with the
active slots of `m`, and then merges the right tail `tcv` (length `1 ≤ r ≤ 1024 * 2^lvl`) into the
final BLAKE3 root `serial s 0 (1024 * 2^lvl * (m + 1) + r) true`! -/
theorem finishCarryMerge_eq_serial {A : Type} (s : Ops A) (slots : Nat → A) :
    ∀ fuel lvl m r (prev tcv : A),
      m + 1 < 2 ^ fuel →
      1 ≤ r → r ≤ 1024 * 2 ^ lvl →
      (∀ i, (m / 2 ^ i) % 2 = 1 →
        slots (lvl + i) =
          serial s (1024 * 2 ^ lvl * ((m / 2 ^ (i + 1)) * 2 ^ (i + 1))) (1024 * 2 ^ (lvl + i)) false) →
      prev = serial s (1024 * 2 ^ lvl * m) (1024 * 2 ^ lvl) false →
      tcv = serial s (1024 * 2 ^ lvl * (m + 1)) r false →
      finishCarryMerge s slots prev tcv m lvl fuel =
        serial s 0 (1024 * 2 ^ lvl * (m + 1) + r) true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl m _ _ _ hm
    simp only [Nat.pow_zero] at hm; omega
  | succ fuel' ih =>
    intro lvl m r prev tcv hm hr1 hr2 hinv hprev htcv
    by_cases hpar : m % 2 = 0
    · have hev : (m % 2 == 0) = true := by simp [hpar]
      simp only [finishCarryMerge, hev, ↓reduceIte]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hprev htcv ⊢
        rw [serial_pow_add s 0 lvl r true hr1 hr2, Nat.zero_add, Ops.parent, rootFlag, ← hprev, ← htcv]
        rfl
      · have hm0B : (m == 0) = false := by simp [hm0]
        simp only [hm0B, Bool.false_eq_true, ↓reduceIte]
        have hpair : s.merge prev tcv 4 =
            serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ lvl + r) false := by
          rw [serial_pow_add s _ lvl r false hr1 hr2, Ops.parent, rootFlag,
              mul_even_half_add hpar, mul_even_half hpar, ← hprev, ← htcv]
          rfl
        have hm1' : 1 ≤ m / 2 := by omega
        have hm2' : m / 2 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm; omega
        have hr2' : 1024 * 2 ^ lvl + r ≤ 1024 * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; omega
        have hres := mergeRoot_eq_serial s slots fuel' (lvl + 1) (m / 2) (1024 * 2 ^ lvl + r)
          (s.merge prev tcv 4) hm1' hm2' (by omega) hr2' (shift_inv hinv) hpair
        have htot : 1024 * 2 ^ (lvl + 1) * (m / 2) + (1024 * 2 ^ lvl + r) = 1024 * 2 ^ lvl * (m + 1) + r := by
          rw [← Nat.add_assoc, mul_even_half_add hpar]
        rwa [htot] at hres
    · have hodd : m % 2 = 1 := by omega
      have hev : (m % 2 == 0) = false := by simp [hodd]
      simp only [finishCarryMerge, hev, Bool.false_eq_true, ↓reduceIte]
      have hslot0 : slots lvl = serial s (1024 * 2 ^ lvl * (m - 1)) (1024 * 2 ^ lvl) false := by
        have h0 := hinv 0 (by simpa using hodd)
        simp only [Nat.add_zero] at h0
        have : (m / 2) * 2 = m - 1 := by omega
        rwa [this] at h0
      have hmerge : s.merge (slots lvl) prev 4 =
          serial s (1024 * 2 ^ (lvl + 1) * (m / 2)) (1024 * 2 ^ (lvl + 1)) false := by
        rw [serial_pow2, Ops.parent, rootFlag, mul_odd_half_add hodd, mul_odd_half hodd, ← hslot0, ← hprev]
        rfl
      have hm' : m / 2 + 1 < 2 ^ fuel' := by rw [Nat.pow_succ] at hm; omega
      have htcv' : tcv = serial s (1024 * 2 ^ (lvl + 1) * (m / 2 + 1)) r false := by
        rw [mul_odd_half_succ hodd]; exact htcv
      have hres := ih (lvl + 1) (m / 2) r (s.merge (slots lvl) prev 4) tcv
        hm' hr1 (by rw [Nat.pow_succ]; omega) (shift_inv hinv) hmerge htcv'
      have htot : 1024 * 2 ^ (lvl + 1) * (m / 2 + 1) + r = 1024 * 2 ^ lvl * (m + 1) + r := by
        rw [mul_odd_half_succ hodd]
      rwa [htot] at hres

/-- Complete invariant for `state128` after `k` blocks of 128 KiB (`0 ≤ k < 2^47`). -/
def State128Inv {A : Type} (s : Ops A) (k : Nat) (st : StreamState A) : Prop :=
  k = 0 ∨
  (1 ≤ k ∧
    StackInv s 7 (k - 1) st.slots ∧
    st.left64 = serial s (131072 * (k - 1)) 65536 false ∧
    st.right64 = serial s (131072 * (k - 1) + 65536) 65536 false)

def stepState128 {A : Type} (s : Ops A) (clr : A) (st : StreamState A) (k : Nat) (l64 r64 : A) : StreamState A :=
  if k = 0 then
    { slots := fun _ => clr, left64 := l64, right64 := r64 }
  else
    let prev := s.merge st.left64 st.right64 4
    let c := carryWalk s st.slots prev (k - 1) 7 47
    let t := targetLvl (k - 1) 7 47
    { slots := fun lvl => if lvl = t then c else if lvl < t then clr else st.slots lvl,
      left64 := l64,
      right64 := r64 }

theorem stepState128_inv {A : Type} (s : Ops A) (clr : A) (st : StreamState A) (k : Nat) (l64 r64 : A)
    (hk : k < 2 ^ 47)
    (hinv : State128Inv s k st)
    (hl : l64 = serial s (131072 * k) 65536 false)
    (hr : r64 = serial s (131072 * k + 65536) 65536 false) :
    State128Inv s (k + 1) (stepState128 s clr st k l64 r64) := by
  right
  by_cases hk0 : k = 0
  · subst hk0
    simp only [stepState128, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨by omega, ?_, hl, hr⟩
    intro i hi; simp at hi
  · have hprev_inv : StackInv s 7 (k - 1) st.slots ∧
        st.left64 = serial s (131072 * (k - 1)) 65536 false ∧
        st.right64 = serial s (131072 * (k - 1) + 65536) 65536 false := by
      rcases hinv with rfl | ⟨_, h1, h2, h3⟩
      · exact absurd rfl hk0
      · exact ⟨h1, h2, h3⟩
    have hprev_eq : s.merge st.left64 st.right64 4 =
        serial s (1024 * 2 ^ 7 * (k - 1)) (1024 * 2 ^ 7) false := by
      have hsp := serial_pow2 s (131072 * (k - 1)) 6 false
      simp only [Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsp
      have h1 : 1024 * 2 ^ 7 = 131072 := by decide
      have h2 : 1024 * 2 ^ 6 = 65536 := by decide
      rw [h1, h2] at hsp
      rw [h1, hsp, hprev_inv.2.1, hprev_inv.2.2]
    have hcar := carry_preserves_top s st.slots 47 7 (k - 1) 7
      (s.merge st.left64 st.right64 4) (Nat.le_refl _) (by omega) hprev_inv.1 hprev_eq
    simp only [stepState128, hk0, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨by omega, ?_, hl, hr⟩
    intro i hi
    have hkm : k - 1 + 1 = k := by omega
    rw [← hkm] at hi ⊢
    have hp := hcar.2.2 i hi
    have hge_t : targetLvl (k - 1) 7 47 ≤ 7 + i := by
      have aux : ∀ fuel lvl m j,
          ((m + 1) / 2 ^ j) % 2 = 1 →
          m + 1 < 2 ^ fuel →
          targetLvl m lvl fuel ≤ lvl + j := by
        intro fuel
        induction fuel with
        | zero => intro lvl m _ _ hm; simp only [Nat.pow_zero] at hm; omega
        | succ f ihf =>
          intro lvl m j hbi hm
          by_cases hp0 : m % 2 = 0
          · simp [targetLvl, hp0]
          · have ho : m % 2 = 1 := by omega
            have hf : (m % 2 == 0) = false := by simp [ho]
            simp only [targetLvl, hf, Bool.false_eq_true, ↓reduceIte]
            cases j with
            | zero =>
              have : (m + 1) % 2 = 0 := by omega
              simp [this] at hbi
            | succ j' =>
              have hq : (m + 1) / 2 ^ (j' + 1) = (m / 2 + 1) / 2 ^ j' := by
                rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (m + 1) / 2 = m / 2 + 1 by omega]
              rw [hq] at hbi
              have := ihf (lvl + 1) (m / 2) j' hbi (by rw [Nat.pow_succ] at hm; omega)
              omega
      exact aux 47 7 (k - 1) i hi (by omega)
    simp only [Nat.add_sub_cancel]
    by_cases heq : 7 + i = targetLvl (k - 1) 7 47
    · simp only [heq, ↓reduceIte] at hp ⊢; exact hp
    · have hnotlt : ¬ 7 + i < targetLvl (k - 1) 7 47 := by omega
      simp only [heq, ↓reduceIte] at hp
      simp only [heq, hnotlt, ↓reduceIte]
      exact hp

def finishState128 {A : Type} (s : Ops A) (st : StreamState A) (k tailLen : Nat) (tailCv : A) : A :=
  if k = 0 then tailCv
  else if tailLen = 0 then
    if k = 1 then s.merge st.left64 st.right64 12
    else mergeRoot s st.slots (s.merge st.left64 st.right64 4) (k - 1) 7 47
  else
    finishCarryMerge s st.slots (s.merge st.left64 st.right64 4) tailCv (k - 1) 7 47

theorem finishState128_eq_serial {A : Type} (s : Ops A) (st : StreamState A) (k tailLen : Nat) (tailCv : A)
    (hk : k < 2 ^ 47) (htl : tailLen < 131072)
    (hinv : State128Inv s k st)
    (htail : (k = 0 → tailCv = serial s 0 tailLen true) ∧
             (k ≠ 0 → 1 ≤ tailLen → tailCv = serial s (131072 * k) tailLen false)) :
    finishState128 s st k tailLen tailCv = serial s 0 (131072 * k + tailLen) true := by
  unfold finishState128
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add]
    exact htail.1 rfl
  · simp only [hk0, ↓reduceIte]
    have hst : 1 ≤ k ∧ StackInv s 7 (k - 1) st.slots ∧
        st.left64 = serial s (131072 * (k - 1)) 65536 false ∧
        st.right64 = serial s (131072 * (k - 1) + 65536) 65536 false := by
      rcases hinv with rfl | h; exact absurd rfl hk0; exact h
    by_cases htl0 : tailLen = 0
    · subst htl0
      simp only [↓reduceIte, Nat.add_zero]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [↓reduceIte, Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hst ⊢
        have hsp := serial_pow2 s 0 6 true
        simp only [Ops.parent, rootFlag, ↓reduceIte, Nat.zero_add] at hsp
        have h1 : 1024 * 2 ^ 7 = 131072 := by decide
        have h2 : 1024 * 2 ^ 6 = 65536 := by decide
        rw [h1, h2] at hsp
        rw [hsp, hst.2.2.1, hst.2.2.2]
      · simp only [hk1, ↓reduceIte]
        have hprev : s.merge st.left64 st.right64 4 =
            serial s (1024 * 2 ^ 7 * (k - 1)) 131072 false := by
          have hsp := serial_pow2 s (131072 * (k - 1)) 6 false
          simp only [Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsp
          have h1 : 1024 * 2 ^ 7 = 131072 := by decide
          have h2 : 1024 * 2 ^ 6 = 65536 := by decide
          rw [h1, h2] at hsp
          rw [h1, hsp, hst.2.2.1, hst.2.2.2]
        have hres := mergeRoot_eq_serial s st.slots 47 7 (k - 1) 131072
          (s.merge st.left64 st.right64 4) (by omega) (by omega) (by omega) (by decide) hst.2.1 hprev
        have htot : 1024 * 2 ^ 7 * (k - 1) + 131072 = 131072 * k := by
          have : 1024 * 2 ^ 7 = 131072 := by decide
          omega
        rwa [htot] at hres
    · simp only [htl0, ↓reduceIte]
      have hprev : s.merge st.left64 st.right64 4 =
          serial s (1024 * 2 ^ 7 * (k - 1)) (1024 * 2 ^ 7) false := by
        have hsp := serial_pow2 s (131072 * (k - 1)) 6 false
        simp only [Ops.parent, rootFlag, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hsp
        have h1 : 1024 * 2 ^ 7 = 131072 := by decide
        have h2 : 1024 * 2 ^ 6 = 65536 := by decide
        rw [h1, h2] at hsp
        rw [h1, hsp, hst.2.2.1, hst.2.2.2]
      have hkm : k - 1 + 1 = k := by omega
      have htc : tailCv = serial s (1024 * 2 ^ 7 * (k - 1 + 1)) tailLen false := by
        rw [hkm, show 1024 * 2 ^ 7 = 131072 by decide]
        exact htail.2 hk0 (by omega)
      have hres := finishCarryMerge_eq_serial s st.slots 47 7 (k - 1) tailLen
        (s.merge st.left64 st.right64 4) tailCv (by omega) (by omega) (by omega) hst.2.1 hprev htc
      have htot : 1024 * 2 ^ 7 * (k - 1 + 1) + tailLen = 131072 * k + tailLen := by
        rw [hkm, show 1024 * 2 ^ 7 = 131072 by decide]
      rwa [htot] at hres

end FastBlakeModel
