/-!
# BLAKE3, and the name of a contract

A function is linked under the name `accord_` and the BLAKE3 hash of its contract's text, in base 32. So a verifier can tell
which text a name stands for. `examples/blake3/VerifierBlake3.lean` shows that this is BLAKE3 as it is specified, for a text of any length.
-/
namespace Ode.Blake3

def iv : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Which words of the message a round takes; the next round takes them in the order that this gives. -/
def order : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def mix (v : Array UInt32) (a b c d : Nat) (x y : UInt32) : Array UInt32 :=
  let a1 := v[a]! + v[b]! + x
  let d1 := rotr (v[d]! ^^^ a1) 16
  let c1 := v[c]! + d1
  let b1 := rotr (v[b]! ^^^ c1) 12
  let a2 := a1 + b1 + y
  let d2 := rotr (d1 ^^^ a2) 8
  let c2 := c1 + d2
  (((v.set! a a2).set! b (rotr (b1 ^^^ c2) 7)).set! c c2).set! d d2

def round (v m : Array UInt32) : Array UInt32 :=
  let g := fun v (i a b c d : Nat) => mix v a b c d m[2 * i]! m[2 * i + 1]!
  let v := g (g (g (g v 0 0 4 8 12) 1 1 5 9 13) 2 2 6 10 14) 3 3 7 11 15
  g (g (g (g v 4 0 5 10 15) 5 1 6 11 12) 6 2 7 8 13) 7 3 4 9 14

/-- What is hashed last: the chaining value that comes in, a block, and the numbers that go with it. -/
structure Node where
  cv : Array UInt32
  block : Array UInt32
  counter : Nat
  len : Nat
  flags : UInt32

def Node.out (n : Node) (root : Bool) : Array UInt32 :=
  let v := n.cv ++ iv.extract 0 4 ++ #[UInt32.ofNat n.counter, UInt32.ofNat (n.counter / 4294967296), UInt32.ofNat n.len, if root then n.flags ||| 8 else n.flags]
  let (v, _) := (List.range 7).foldl (fun (v, m) _ => (round v m, order.map fun i => m[i]!)) (v, n.block)
  (Array.range 8).map fun i => v[i]! ^^^ v[i + 8]!

/-- Block `k` of 64 bytes from `at` on, with zeros after the end. -/
def words (bytes : ByteArray) (start len : Nat) : Array UInt32 :=
  let byte := fun i => if i < len then UInt32.ofNat (bytes.get! (start + i)).toNat else 0
  (Array.range 16).map fun w => byte (4 * w) ||| (byte (4 * w + 1) <<< 8) ||| (byte (4 * w + 2) <<< 16) ||| (byte (4 * w + 3) <<< 24)

/-- A chunk of up to 1,024 bytes. -/
def chunk (bytes : ByteArray) (start len counter : Nat) : Node :=
  let blocks := max 1 ((len + 63) / 64)
  let node := fun cv k => { cv, block := words bytes (start + 64 * k) (min 64 (len - 64 * k)), counter, len := min 64 (len - 64 * k),
                            flags := (if k == 0 then 1 else 0) ||| (if k + 1 == blocks then 2 else 0) : Node }
  node ((List.range (blocks - 1)).foldl (fun cv k => (node cv k).out false) iv) (blocks - 1)

/-- The tree over `len` bytes: on the left the largest power of two of whole chunks that leaves something on the right. -/
def tree (bytes : ByteArray) (start len counter : Nat) : Node :=
  if small : len ≤ 1024 then chunk bytes start len counter
  else
    let left := 1024 * 2 ^ Nat.log2 ((len - 1) / 1024)
    have less : left < len := by have := Nat.log2_self_le (n := (len - 1) / 1024) (by omega); omega
    have some_ : 0 < left := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    { cv := iv, block := (tree bytes start left counter).out false ++ (tree bytes (start + left) (len - left) (counter + left / 1024)).out false, counter := 0, len := 64, flags := 4 }
termination_by len

/-- The hash as one number, its first byte the highest. -/
def hash (bytes : ByteArray) : Nat :=
  ((tree bytes 0 bytes.size 0).out true).foldl (fun (n : Nat) (w : UInt32) =>
    let w := w.toNat
    (((n * 256 + w % 256) * 256 + w / 256 % 256) * 256 + w / 65536 % 256) * 256 + w / 16777216) 0

/-- 52 letters and digits, five bits each: 256 bits and four zeros. -/
def base32 (n : Nat) : String :=
  String.ofList ((List.range 52).map fun k => "abcdefghijklmnopqrstuvwxyz234567".toList.getD (n * 16 / 32 ^ (51 - k) % 32) 'a')

/-- The only name that a contract has. -/
def contractId (text : ByteArray) : String := base32 (hash text)

/-- The name of a function that keeps the contract in this text. -/
def contractName (text : ByteArray) : String := "accord_" ++ contractId text

end Ode.Blake3
