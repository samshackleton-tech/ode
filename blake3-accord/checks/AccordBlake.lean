import Std

/-! A mathematical definition of the plain BLAKE3 hash. The four rows of the state are
explicit. A round mixes the four columns, then the four diagonals.
There are no instruction, register or parallel scheduling choices here. -/
namespace AccordBlake

/-- Addition on these words wraps at 32 bits. -/
abbrev Word := Fin (2^32)

def word (n : Nat) : Word := ⟨n % 2^32, Nat.mod_lt _ (by decide)⟩

def xorW (x y : Word) : Word := ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

def rotate (x : Word) (n : Fin 33) : Word :=
  ⟨x.val / 2^n.val + x.val % 2^n.val * 2^(32-n.val), by
    have step : 2^n.val * 2^(32-n.val) = 2^32 := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (show n.val ≤ 32 by omega)]
    have a : x.val / 2^n.val < 2^(32-n.val) := Nat.div_lt_of_lt_mul (step.symm ▸ x.isLt)
    have b := Nat.mod_lt x.val (Nat.two_pow_pos n.val)
    have c : (x.val % 2^n.val + 1) * 2^(32-n.val) ≤ 2^32 :=
      Nat.le_trans (Nat.mul_le_mul_right _ b) (Nat.le_of_eq step)
    rw [Nat.add_mul, Nat.one_mul] at c
    omega⟩

structure Quad where
  x : Word
  y : Word
  z : Word
  w : Word

structure CV where
  lo : Quad
  hi : Quad

structure Block where
  a : Quad
  b : Quad
  c : Quad
  d : Quad

def iv : CV :=
  ⟨⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A⟩,
   ⟨0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩⟩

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
  ⟨a,b,c,d⟩

/-- Mix one column at a time. Keep each resulting column together. -/
def columns (s m : Block) : Block :=
  let a := Quad.mix ⟨s.a.x, s.b.x, s.c.x, s.d.x⟩ m.a.x m.a.y
  let b := Quad.mix ⟨s.a.y, s.b.y, s.c.y, s.d.y⟩ m.a.z m.a.w
  let c := Quad.mix ⟨s.a.z, s.b.z, s.c.z, s.d.z⟩ m.b.x m.b.y
  let d := Quad.mix ⟨s.a.w, s.b.w, s.c.w, s.d.w⟩ m.b.z m.b.w
  ⟨a,b,c,d⟩

/-- Each diagonal takes one word from each column. Return to row order. -/
def diagonals (s m : Block) : Block :=
  let a := Quad.mix ⟨s.a.x, s.b.y, s.c.z, s.d.w⟩ m.c.x m.c.y
  let b := Quad.mix ⟨s.b.x, s.c.y, s.d.z, s.a.w⟩ m.c.z m.c.w
  let c := Quad.mix ⟨s.c.x, s.d.y, s.a.z, s.b.w⟩ m.d.x m.d.y
  let d := Quad.mix ⟨s.d.x, s.a.y, s.b.z, s.c.w⟩ m.d.z m.d.w
  ⟨⟨a.x,b.x,c.x,d.x⟩, ⟨d.y,a.y,b.y,c.y⟩, ⟨c.z,d.z,a.z,b.z⟩, ⟨b.w,c.w,d.w,a.w⟩⟩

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

/-- The last row holds the low and high counter words, length and flags. -/
def start (h : CV) (t n flags : Nat) : Block :=
  ⟨h.lo, h.hi, iv.lo, ⟨word t, word (t / 2^32), word n, word flags⟩⟩

def compress (h : CV) (m : Block) (t n flags : Nat) : Block :=
  finish (rounds 7 (start h t n flags) m) h

def Block.first (b : Block) : CV := ⟨b.a,b.b⟩
def parentBlock (x y : CV) : Block := ⟨x.lo, x.hi, y.lo, y.hi⟩

/-- Take exactly n bytes, zero fill the block, and assemble words low byte first. -/
def byteAt (data : List Nat) (p n j : Nat) := if j < n then data[p+j]?.getD 0 else 0

def little (atByte : Nat → Nat) (j : Nat) : Word :=
  word (atByte (4*j) + 256 * atByte (4*j+1) + 65536 * atByte (4*j+2) + 16777216 * atByte (4*j+3))

def block (data : List Nat) (p n : Nat) : Block :=
  let m := little (byteAt data p n)
  ⟨⟨m 0,m 1,m 2,m 3⟩, ⟨m 4,m 5,m 6,m 7⟩,
   ⟨m 8,m 9,m 10,m 11⟩, ⟨m 12,m 13,m 14,m 15⟩⟩

end AccordBlake

/-! A chunk has at most sixteen blocks. The first gets flag 1, the last
gets 2, and the final compression of the whole message gets 8. A parent
combines its two children's eight-word results with flag 4. -/
namespace AccordTree

structure Ops (A : Type) where
  iv : A
  block : A → Nat → Nat → Nat → Nat → A  -- value, byte offset, length, counter, flags
  merge : A → A → Nat → A                  -- left, right, flags

variable {A : Type} (s : Ops A)

def rootFlag (r : Bool) : Nat := if r then 8 else 0

def Ops.parent (left right : A) (root : Bool) := s.merge left right (rootFlag root + 4)

/-- The full blocks strictly before the last block of this chunk. -/
def prior (pos : Nat) : Nat → A
  | 0 => s.iv
  | j+1 => s.block (prior pos j) (pos + 64*j) 64 (pos/1024) (if j = 0 then 1 else 0)

def Ops.leaf (pos n : Nat) (root : Bool) : A :=
  let j := (n-1)/64
  s.block (prior s pos j) (pos + 64*j) (n - 64*j) (pos/1024)
    ((if j = 0 then 1 else 0) + rootFlag root + 2)

/-- The last byte has chunk number (n-1)/1024. The left child covers
as many whole chunks as the highest set bit in this number. -/
def cut (n : Nat) := 1024 * 2 ^ ((n-1)/1024).log2

private theorem smaller (n : Nat) (big : ¬n ≤ 1024) : 0 < cut n ∧ cut n < n := by
  have high := Nat.log2_self_le (show (n-1)/1024 ≠ 0 by omega)
  have low := Nat.two_pow_pos ((n-1)/1024).log2
  unfold cut; omega

def serial (pos n : Nat) (root : Bool) : A :=
  if _small : n ≤ 1024 then s.leaf pos n root
  else s.parent (serial pos (cut n) false) (serial (pos + cut n) (n - cut n) false) root
termination_by n
decreasing_by
  · exact (smaller n _small).2
  · have := (smaller n _small).1; omega

end AccordTree

namespace AccordBlake
open AccordTree

def operations (data : List Nat) : Ops CV :=
  ⟨iv, fun h p n t fl => (compress h (block data p n) t n fl).first,
    fun l r fl => (compress iv (parentBlock l r) 0 64 fl).first⟩

def serialize (cv : CV) := cv.words.flatMap fun w =>
  [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

/-- The eight root words, serialized low byte first. -/
def digest (data : List Nat) : List Nat :=
  serialize (serial (operations data) 0 data.length true)

end AccordBlake
