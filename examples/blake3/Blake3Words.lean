import Std

/-!
# BLAKE3 on words and trees

`digest` is BLAKE3-256 of a list of bytes. The proofs about our BLAKE3 programs use it, since its words and trees are close to those of the programs. It is a
step of these proofs, and nobody has to compare it with the specification: `Specified.lean` shows that both give the same hash for every message.
-/

namespace Blake3Words

/-! ## The compression -/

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

/-! ## The chunks and the tree -/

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

end Blake3Words
