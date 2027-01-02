import Specified
import SoundAccord1Verify

/-!
# Accord 1 BLAKE3 contracts equal the specification of BLAKE3 in Lean

`Blake3Spec.lean` beside this file is the specification of BLAKE3 (c2sp.org/BLAKE3) in Lean,
from BLAKE3-Servil. `Specified.lean` proves that `Blake3Words.compress` equals
`Blake3.BLAKE3_COMPRESS`.

This file defines the canonical Accord 1 BLAKE3 definitions (`rotr32`, `le32`, `g`, `round`,
`permute`, `compress_xof`, `compress_cv`, `chain_chunk`) and proves that:

1. Under `Accord.Has`, every one of those definitions evaluates to the exact result of
   `Blake3.BLAKE3_COMPRESS` / `Blake3.first8` from `Blake3Spec.lean`.
2. Combining those lemmas with `Accord.verify_sound` (`SoundAccord1Verify.lean`), any object
   file accepted by `accord-verify-lean` for a BLAKE3 Accord 1 contract (whether x86-64
   AVX-512/AVX2/SSE4.1 or AArch64 NEON/`FEAT_SHA3`) computes the exact specification on
   machine memory while keeping the chaining value and message bytes out of the trace.
-/

namespace AccordBlake3
open Accord Specified

/-! ## Values and list helpers -/

/-- A 32-bit word as an Accord 1 value. -/
def valU32 (x : UInt32) : Val := .int x.toNat

/-- A byte as an Accord 1 value. -/
def valU8 (x : UInt8) : Val := .int x.toNat

/-- A list of 32-bit words as an Accord 1 list value. -/
def valWords (ws : List UInt32) : Val := .list (ws.map valU32)

/-- A fixed vector of 32-bit words as an Accord 1 list value. -/
def valVec {n : Nat} (v : Vector UInt32 n) : Val := valWords v.toList

/-- A list of bytes as an Accord 1 list value. -/
def valBytes (bs : List UInt8) : Val := .list (bs.map valU8)

/-- Build a cons-list expression `[e0, e1, ...]`. -/
def exprCons : List Expr → Expr
  | [] => .nil
  | e :: es => .cons e (exprCons es)

/-- A list literal `[e0, e1, ...]`. -/
def exprList (es : List Expr) : Expr := .list (exprCons es)

/-- An array of 32-bit words in memory. -/
def memWords (mem : Nat → Ode.Byte) (at_ n : Nat) : List UInt32 :=
  (List.range n).map fun i => UInt32.ofNat (Ode.load mem (at_ + i * 4) 4)

/-- An array of bytes in memory. -/
def memBytes (mem : Nat → Ode.Byte) (at_ n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (mem (at_ + i)).val

theorem has_u32 (x : UInt32) : (Kind.unsigned 4).has (valU32 x) = true := by
  have h := x.toNat_lt
  simp only [Kind.has, valU32, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem has_u8 (x : UInt8) : (Kind.unsigned 1).has (valU8 x) = true := by
  have h := x.toNat_lt
  simp only [Kind.has, valU8, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem has_u64 (x : UInt64) : (Kind.unsigned 8).has (.int x.toNat) = true := by
  have h := x.toNat_lt
  simp only [Kind.has, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem hasAll_u32 : ∀ ws : List UInt32, (Kind.unsigned 4).hasAll (ws.map valU32) = true
  | [] => by simp [Kind.hasAll]
  | w :: ws => by simp only [List.map_cons, Kind.hasAll, has_u32 w, hasAll_u32 ws, Bool.and_self]

theorem hasAll_u8 : ∀ bs : List UInt8, (Kind.unsigned 1).hasAll (bs.map valU8) = true
  | [] => by simp [Kind.hasAll]
  | b :: bs => by simp only [List.map_cons, Kind.hasAll, has_u8 b, hasAll_u8 bs, Bool.and_self]

theorem has_vec {n : Nat} (v : Vector UInt32 n) :
    (Kind.list (some n) (.unsigned 4)).has (valVec v) = true := by
  simp only [Kind.has, valVec, valWords, List.length_map, Vector.length_toList, beq_self_eq_true,
    hasAll_u32, Bool.and_self]

theorem has_words_fixed {n : Nat} {ws : List UInt32} (h : ws.length = n) :
    (Kind.list (some n) (.unsigned 4)).has (valWords ws) = true := by
  simp only [Kind.has, valWords, List.length_map, h, beq_self_eq_true, hasAll_u32, Bool.and_self]

theorem has_bytes_fixed {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    (Kind.list (some n) (.unsigned 1)).has (valBytes bs) = true := by
  simp only [Kind.has, valBytes, List.length_map, h, beq_self_eq_true, hasAll_u8, Bool.and_self]

theorem has_bytes_dyn (bs : List UInt8) :
    (Kind.list none (.unsigned 1)).has (valBytes bs) = true := by
  simp only [Kind.has, valBytes, hasAll_u8]

theorem elem_words {ws : List UInt32} {i : Nat} (hi : i < ws.length) :
    element (ws.map valU32) (.int i) = some (valU32 ws[i]) := by
  simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]

theorem elem_vec {n : Nat} (v : Vector UInt32 n) (i : Fin n) :
    element (v.toList.map valU32) (.int i.val) = some (valU32 v[i]) := by
  have hi : i.val < v.toList.length := by simp
  rw [elem_words hi]
  simp

theorem elem_bytes {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    element (bs.map valU8) (.int i) = some (valU8 bs[i]) := by
  simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]

theorem fmod_nat (a b : Nat) : (a : Int).fmod (b : Int) = ((a % b : Nat) : Int) := by
  cases a <;> cases b <;> simp [Int.fmod]

theorem fdiv_nat (a b : Nat) : (a : Int).fdiv (b : Int) = ((a / b : Nat) : Int) := by
  cases a <;> cases b <;> simp [Int.fdiv]

theorem has_u32_add_mod {defs E} {ea eb : Expr} {x y : UInt32}
    (ha : Has defs E ea (valU32 x)) (hb : Has defs E eb (valU32 y)) :
    Has defs E (.op .mod (.op .add ea eb) (.op .pow (.num 2) (.num 32))) (valU32 (x + y)) := by
  have hsum := ha.op hb (by rfl : Op.add.apply (valU32 x) (valU32 y) = some (.int ((x.toNat : Int) + y.toNat)))
  have hpow : Has defs E (.op .pow (.num 2) (.num 32)) (.int ((2 : Int) ^ 32)) :=
    (Has.num 2).op (Has.num 32) (by decide)
  refine hsum.op hpow ?_
  simp only [Op.apply, valU32]
  rw [ite_eq_left (by decide : (0 : Int) < (2 : Int) ^ 32)]
  congr 2
  rw [UInt32.toNat_add]
  change (((x.toNat + y.toNat : Nat) : Int).fmod ((2 ^ 32 : Nat) : Int)) = (((x.toNat + y.toNat) % 2 ^ 32 : Nat) : Int)
  exact fmod_nat _ _

theorem has_u32_add3_mod {defs E} {ea eb ec : Expr} {x y z : UInt32}
    (ha : Has defs E ea (valU32 x)) (hb : Has defs E eb (valU32 y)) (hc : Has defs E ec (valU32 z)) :
    Has defs E (.op .mod (.op .add (.op .add ea eb) ec) (.op .pow (.num 2) (.num 32))) (valU32 (x + y + z)) := by
  have h1 := ha.op hb (by rfl : Op.add.apply (valU32 x) (valU32 y) = some (.int ((x.toNat : Int) + y.toNat)))
  have h2 := h1.op hc (by rfl : Op.add.apply (.int ((x.toNat : Int) + y.toNat)) (valU32 z) = some (.int ((x.toNat : Int) + y.toNat + z.toNat)))
  have hpow : Has defs E (.op .pow (.num 2) (.num 32)) (.int ((2 : Int) ^ 32)) :=
    (Has.num 2).op (Has.num 32) (by decide)
  refine h2.op hpow ?_
  simp only [Op.apply, valU32]
  rw [ite_eq_left (by decide : (0 : Int) < (2 : Int) ^ 32)]
  congr 2
  rw [UInt32.toNat_add, UInt32.toNat_add]
  change (((x.toNat + y.toNat + z.toNat : Nat) : Int).fmod ((2 ^ 32 : Nat) : Int)) =
    ((((x.toNat + y.toNat) % 2 ^ 32 + z.toNat) % 2 ^ 32 : Nat) : Int)
  rw [fmod_nat]
  congr 1
  omega

theorem has_u32_xor {defs E} {ea eb : Expr} {x y : UInt32}
    (ha : Has defs E ea (valU32 x)) (hb : Has defs E eb (valU32 y)) :
    Has defs E (.op .xor ea eb) (valU32 (x ^^^ y)) := by
  refine ha.op hb ?_
  simp only [Op.apply, valU32, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast, UInt32.toNat_xor]

theorem has_u64_low {defs E} {ea : Expr} {t : UInt64} (ha : Has defs E ea (.int t.toNat)) :
    Has defs E (.op .mod ea (.op .pow (.num 2) (.num 32))) (valU32 (Blake3.low t)) := by
  have hpow : Has defs E (.op .pow (.num 2) (.num 32)) (.int ((2 : Int) ^ 32)) :=
    (Has.num 2).op (Has.num 32) (by decide)
  refine ha.op hpow ?_
  simp only [Op.apply, valU32, Blake3.low]
  rw [ite_eq_left (by decide : (0 : Int) < (2 : Int) ^ 32)]
  congr 2
  change ((t.toNat : Int).fmod ((2 ^ 32 : Nat) : Int)) = ((t.toUInt32.toNat : Nat) : Int)
  rw [fmod_nat, UInt64.toNat_toUInt32]

theorem has_u64_high {defs E} {ea : Expr} {t : UInt64} (ha : Has defs E ea (.int t.toNat)) :
    Has defs E (.op .div ea (.op .pow (.num 2) (.num 32))) (valU32 (Blake3.high t)) := by
  have hpow : Has defs E (.op .pow (.num 2) (.num 32)) (.int ((2 : Int) ^ 32)) :=
    (Has.num 2).op (Has.num 32) (by decide)
  refine ha.op hpow ?_
  simp only [Op.apply, valU32, Blake3.high]
  rw [ite_eq_left (by decide : (0 : Int) < (2 : Int) ^ 32)]
  congr 2
  have ht := t.toNat_lt
  change ((t.toNat : Int).fdiv ((2 ^ 32 : Nat) : Int)) = (((t >>> 32).toUInt32.toNat : Nat) : Int)
  rw [fdiv_nat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

/-! ## Canonical Accord 1 BLAKE3 definitions -/

def rotr32Def : Definition where
  params := [.unsigned 4, .int]
  body := .op .add
    (.op .mod (.op .mul (.param 0) (.op .pow (.num 2) (.op .sub (.num 32) (.param 1)))) (.op .pow (.num 2) (.num 32)))
    (.op .div (.param 0) (.op .pow (.num 2) (.param 1)))
  requires := [.op .lt (.num 0) (.param 1), .op .lt (.param 1) (.num 32)]

def le32Def : Definition where
  params := [.list (some 64) (.unsigned 1), .int]
  body := .op .add
    (.op .add
      (.op .add
        (.index (.param 0) (.op .mul (.num 4) (.param 1)))
        (.op .mul (.num 256) (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 1)))))
      (.op .mul (.num 65536) (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 2)))))
    (.op .mul (.num 16777216) (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 3))))
  requires := [.op .le (.num 0) (.param 1), .op .lt (.param 1) (.num 16)]

def gDef (kRotr : Nat) : Definition where
  params := [.list (some 4) (.unsigned 4), .unsigned 4, .unsigned 4]
  body := exprList [.here 1, .here 0, .here 3, .here 2]
  names := [
    /- 0: b2 -/ .use kRotr (exprCons [.op .xor (.here 7) (.here 3), .num 7]),
    /- 1: a2 -/ .op .mod (.op .add (.op .add (.here 5) (.here 7)) (.param 2)) (.op .pow (.num 2) (.num 32)),
    /- 2: d2 -/ .use kRotr (exprCons [.op .xor (.here 6) (.here 1), .num 8]),
    /- 3: c2 -/ .op .mod (.op .add (.here 4) (.here 2)) (.op .pow (.num 2) (.num 32)),
    /- 4: c1 -/ .op .mod (.op .add (.index (.param 0) (.num 2)) (.here 6)) (.op .pow (.num 2) (.num 32)),
    /- 5: a1 -/ .op .mod (.op .add (.op .add (.index (.param 0) (.num 0)) (.index (.param 0) (.num 1))) (.param 1)) (.op .pow (.num 2) (.num 32)),
    /- 6: d1 -/ .use kRotr (exprCons [.op .xor (.index (.param 0) (.num 3)) (.here 5), .num 16]),
    /- 7: b1 -/ .use kRotr (exprCons [.op .xor (.index (.param 0) (.num 1)) (.here 4), .num 12])
  ]

def roundDef (kG : Nat) : Definition where
  params := [.list (some 16) (.unsigned 4), .list (some 16) (.unsigned 4)]
  body := exprList [
    .index (.here 2) (.num 0), .index (.here 3) (.num 0), .index (.here 5) (.num 0), .index (.here 7) (.num 0),
    .index (.here 7) (.num 1), .index (.here 2) (.num 1), .index (.here 3) (.num 1), .index (.here 5) (.num 1),
    .index (.here 5) (.num 2), .index (.here 7) (.num 2), .index (.here 2) (.num 2), .index (.here 3) (.num 2),
    .index (.here 3) (.num 3), .index (.here 5) (.num 3), .index (.here 7) (.num 3), .index (.here 2) (.num 3)
  ]
  names := [
    /- 0: v1 -/ .use kG (exprCons [exprList [.index (.param 0) (.num 1), .index (.param 0) (.num 5), .index (.param 0) (.num 9), .index (.param 0) (.num 13)], .index (.param 1) (.num 2), .index (.param 1) (.num 3)]),
    /- 1: v0 -/ .use kG (exprCons [exprList [.index (.param 0) (.num 0), .index (.param 0) (.num 4), .index (.param 0) (.num 8), .index (.param 0) (.num 12)], .index (.param 1) (.num 0), .index (.param 1) (.num 1)]),
    /- 2: v4 -/ .use kG (exprCons [exprList [.index (.here 1) (.num 0), .index (.here 0) (.num 1), .index (.here 4) (.num 2), .index (.here 6) (.num 3)], .index (.param 1) (.num 8), .index (.param 1) (.num 9)]),
    /- 3: v5 -/ .use kG (exprCons [exprList [.index (.here 0) (.num 0), .index (.here 4) (.num 1), .index (.here 6) (.num 2), .index (.here 1) (.num 3)], .index (.param 1) (.num 10), .index (.param 1) (.num 11)]),
    /- 4: v2 -/ .use kG (exprCons [exprList [.index (.param 0) (.num 2), .index (.param 0) (.num 6), .index (.param 0) (.num 10), .index (.param 0) (.num 14)], .index (.param 1) (.num 4), .index (.param 1) (.num 5)]),
    /- 5: v6 -/ .use kG (exprCons [exprList [.index (.here 4) (.num 0), .index (.here 6) (.num 1), .index (.here 1) (.num 2), .index (.here 0) (.num 3)], .index (.param 1) (.num 12), .index (.param 1) (.num 13)]),
    /- 6: v3 -/ .use kG (exprCons [exprList [.index (.param 0) (.num 3), .index (.param 0) (.num 7), .index (.param 0) (.num 11), .index (.param 0) (.num 15)], .index (.param 1) (.num 6), .index (.param 1) (.num 7)]),
    /- 7: v7 -/ .use kG (exprCons [exprList [.index (.here 6) (.num 0), .index (.here 1) (.num 1), .index (.here 0) (.num 2), .index (.here 4) (.num 3)], .index (.param 1) (.num 14), .index (.param 1) (.num 15)])
  ]

def permuteDef : Definition where
  params := [.list (some 16) (.unsigned 4)]
  body := exprList [
    .index (.param 0) (.num 2), .index (.param 0) (.num 6), .index (.param 0) (.num 3), .index (.param 0) (.num 10),
    .index (.param 0) (.num 7), .index (.param 0) (.num 0), .index (.param 0) (.num 4), .index (.param 0) (.num 13),
    .index (.param 0) (.num 1), .index (.param 0) (.num 11), .index (.param 0) (.num 12), .index (.param 0) (.num 5),
    .index (.param 0) (.num 9), .index (.param 0) (.num 14), .index (.param 0) (.num 15), .index (.param 0) (.num 8)
  ]

/-- Shared 15 `where` bindings of `compress_xof` and `compress_cv`. -/
def compressNames (kLe32 kRound kPerm : Nat) : List Expr := [
  /- 0: m1  -/ .use kPerm (exprCons [.here 5]),
  /- 1: r5  -/ .use kRound (exprCons [.here 2, .here 3]),
  /- 2: r4  -/ .use kRound (exprCons [.here 14, .here 4]),
  /- 3: m4  -/ .use kPerm (exprCons [.here 4]),
  /- 4: m3  -/ .use kPerm (exprCons [.here 12]),
  /- 5: m0  -/ exprList ((List.range 16).map fun i => .use kLe32 (exprCons [.param 1, .num i])),
  /- 6: s0  -/ exprList [
    .index (.param 0) (.num 0), .index (.param 0) (.num 1), .index (.param 0) (.num 2), .index (.param 0) (.num 3),
    .index (.param 0) (.num 4), .index (.param 0) (.num 5), .index (.param 0) (.num 6), .index (.param 0) (.num 7),
    .num 1779033703, .num 3144134277, .num 1013904242, .num 2773480762,
    .op .mod (.param 3) (.op .pow (.num 2) (.num 32)),
    .op .div (.param 3) (.op .pow (.num 2) (.num 32)),
    .param 2, .param 4
  ],
  /- 7: m5  -/ .use kPerm (exprCons [.here 3]),
  /- 8: r2  -/ .use kRound (exprCons [.here 10, .here 0]),
  /- 9: m6  -/ .use kPerm (exprCons [.here 7]),
  /- 10: r1 -/ .use kRound (exprCons [.here 6, .here 5]),
  /- 11: r7 -/ .use kRound (exprCons [.here 13, .here 9]),
  /- 12: m2 -/ .use kPerm (exprCons [.here 0]),
  /- 13: r6 -/ .use kRound (exprCons [.here 1, .here 7]),
  /- 14: r3 -/ .use kRound (exprCons [.here 8, .here 12])
]

def compressXofDef (kLe32 kRound kPerm : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 1, .unsigned 8, .unsigned 1]
  body := exprList [
    .op .xor (.index (.here 11) (.num 0)) (.index (.here 11) (.num 8)),
    .op .xor (.index (.here 11) (.num 1)) (.index (.here 11) (.num 9)),
    .op .xor (.index (.here 11) (.num 2)) (.index (.here 11) (.num 10)),
    .op .xor (.index (.here 11) (.num 3)) (.index (.here 11) (.num 11)),
    .op .xor (.index (.here 11) (.num 4)) (.index (.here 11) (.num 12)),
    .op .xor (.index (.here 11) (.num 5)) (.index (.here 11) (.num 13)),
    .op .xor (.index (.here 11) (.num 6)) (.index (.here 11) (.num 14)),
    .op .xor (.index (.here 11) (.num 7)) (.index (.here 11) (.num 15)),
    .op .xor (.index (.here 11) (.num 8)) (.index (.param 0) (.num 0)),
    .op .xor (.index (.here 11) (.num 9)) (.index (.param 0) (.num 1)),
    .op .xor (.index (.here 11) (.num 10)) (.index (.param 0) (.num 2)),
    .op .xor (.index (.here 11) (.num 11)) (.index (.param 0) (.num 3)),
    .op .xor (.index (.here 11) (.num 12)) (.index (.param 0) (.num 4)),
    .op .xor (.index (.here 11) (.num 13)) (.index (.param 0) (.num 5)),
    .op .xor (.index (.here 11) (.num 14)) (.index (.param 0) (.num 6)),
    .op .xor (.index (.here 11) (.num 15)) (.index (.param 0) (.num 7))
  ]
  names := compressNames kLe32 kRound kPerm

def compressCvDef (kLe32 kRound kPerm : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 1, .unsigned 8, .unsigned 1]
  body := exprList [
    .op .xor (.index (.here 11) (.num 0)) (.index (.here 11) (.num 8)),
    .op .xor (.index (.here 11) (.num 1)) (.index (.here 11) (.num 9)),
    .op .xor (.index (.here 11) (.num 2)) (.index (.here 11) (.num 10)),
    .op .xor (.index (.here 11) (.num 3)) (.index (.here 11) (.num 11)),
    .op .xor (.index (.here 11) (.num 4)) (.index (.here 11) (.num 12)),
    .op .xor (.index (.here 11) (.num 5)) (.index (.here 11) (.num 13)),
    .op .xor (.index (.here 11) (.num 6)) (.index (.here 11) (.num 14)),
    .op .xor (.index (.here 11) (.num 7)) (.index (.here 11) (.num 15))
  ]
  names := compressNames kLe32 kRound kPerm

def chainChunkDef (kCv kSelf : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .unsigned 8, .unsigned 1, .unsigned 1]
  body := .ite (.op .eq (.param 2) (.num 0)) (.param 0)
    (.use kCv (exprCons [
      .use kSelf (exprCons [.param 0, .param 1, .op .sub (.param 2) (.num 1), .param 3, .param 4, .param 5]),
      .index (.param 1) (.op .range (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.op .mul (.num 64) (.param 2))),
      .num 64,
      .param 3,
      .ite (.op .eq (.param 2) (.num 1)) (.param 4) (.param 5)
    ]))
  requires := [.op .le (.op .mul (.num 64) (.param 2)) (.len (.param 1)), .op .le (.num 0) (.param 2)]

/-! ## Equivalence proofs against `Blake3Spec.lean` -/

theorem rotr32_has {defs : List Definition} {kRotr : Nat} (hd : defs[kRotr]? = some rotr32Def)
    {E : Env} {ex en : Expr} {x : UInt32} {n : Nat} (h0 : 0 < n) (h32 : n < 32)
    (hx : Has defs E ex (valU32 x)) (hn : Has defs E en (.int n)) :
    Has defs E (.use kRotr (exprCons [ex, en])) (valU32 (Blake3.rotr x n)) := by
  refine Has.use hd (Has.cons hx (Has.cons hn Has.nil)) rfl ?_ ?_ ?_
  · intro p hp
    simp only [rotr32Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact has_u32 x
    · simp [Kind.has]
  · intro r hr
    simp only [rotr32Def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (Has.num 0).op (Has.param rfl) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
    · exact (Has.param rfl).op (Has.num 32) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
  · show Has defs { params := [valU32 x, .int n], names := [] } rotr32Def.body (valU32 (Blake3.rotr x n))
    unfold rotr32Def
    have hsub : Has defs { params := [valU32 x, .int n], names := [] } (.op .sub (.num 32) (.param 1)) (.int (32 - n : Nat)) :=
      (Has.num 32).op (Has.param rfl) (by simp only [Op.apply]; congr 2; omega)
    have hp1 : Has defs { params := [valU32 x, .int n], names := [] }
        (.op .pow (.num 2) (.op .sub (.num 32) (.param 1))) (.int ((2 ^ (32 - n) : Nat) : Int)) :=
      (Has.num 2).op hsub (by simp only [Op.apply, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]; norm_cast)
    have hmul : Has defs { params := [valU32 x, .int n], names := [] }
        (.op .mul (.param 0) (.op .pow (.num 2) (.op .sub (.num 32) (.param 1)))) (.int ((x.toNat * 2 ^ (32 - n) : Nat) : Int)) :=
      (Has.param rfl).op hp1 (by simp only [Op.apply, valU32]; norm_cast)
    have hp32 : Has defs { params := [valU32 x, .int n], names := [] }
        (.op .pow (.num 2) (.num 32)) (.int ((2 ^ 32 : Nat) : Int)) :=
      (Has.num 2).op (Has.num 32) (by decide)
    have hmod : Has defs { params := [valU32 x, .int n], names := [] }
        (.op .mod (.op .mul (.param 0) (.op .pow (.num 2) (.op .sub (.num 32) (.param 1)))) (.op .pow (.num 2) (.num 32)))
        (.int ((x.toNat * 2 ^ (32 - n) % 2 ^ 32 : Nat) : Int)) := by
      refine hmul.op hp32 ?_
      simp only [Op.apply]
      rw [ite_eq_left (by decide : (0 : Int) < (2 ^ 32 : Nat)), fmod_nat]
    have hp2 : Has defs { params := [valU32 x, .int n], names := [] }
        (.op .pow (.num 2) (.param 1)) (.int ((2 ^ n : Nat) : Int)) :=
      (Has.num 2).op (Has.param rfl) (by simp only [Op.apply, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]; norm_cast)
    have hdiv : Has defs { params := [valU32 x, .int n], names := [] }
        (.op .div (.param 0) (.op .pow (.num 2) (.param 1))) (.int ((x.toNat / 2 ^ n : Nat) : Int)) := by
      refine (Has.param rfl).op hp2 ?_
      simp only [Op.apply, valU32]
      have hpos : (0 : Int) < ((2 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos n)
      rw [ite_eq_left hpos, fdiv_nat]
    refine hmod.op hdiv ?_
    simp only [Op.apply, valU32]
    congr 2
    have hrot := congrArg Fin.val (Specified.W_rotr x ⟨n, by omega⟩ h0 h32)
    have hp : (2 : Nat) ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add]; congr 1; omega
    have hmulmod : x.toNat * 2 ^ (32 - n) % 2 ^ 32 = x.toNat % 2 ^ n * 2 ^ (32 - n) := by
      rw [hp, Nat.mul_mod_mul_right]
    change (((x.toNat * 2 ^ (32 - n) % 2 ^ 32 + x.toNat / 2 ^ n : Nat) : Int)) = ((Blake3.rotr x n).toNat : Int)
    congr 1
    rw [hmulmod]
    simpa [Specified.W, Blake3Words.rotate, Nat.add_comm] using hrot.symm

theorem le32_has {defs : List Definition} {kLe32 : Nat} (hd : defs[kLe32]? = some le32Def)
    {E : Env} {eb ei : Expr} {bs : List UInt8} (hlen : bs.length = 64) (i : Fin 16)
    (hb : Has defs E eb (valBytes bs)) (hi : Has defs E ei (.int i.val)) :
    Has defs E (.use kLe32 (exprCons [eb, ei])) (valU32 (Blake3.wordsLE ⟨bs.toArray⟩ 0 16)[i]) := by
  have hi16 := i.isLt
  refine Has.use hd (Has.cons hb (Has.cons hi Has.nil)) rfl ?_ ?_ ?_
  · intro p hp
    simp only [le32Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact has_bytes_fixed hlen
    · simp [Kind.has]
  · intro r hr
    simp only [le32Def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (Has.num 0).op (Has.param rfl) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
    · exact (Has.param rfl).op (Has.num 16) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
  · let E0 : Env := { params := [valBytes bs, .int i.val], names := [] }
    have h4i : Has defs E0 (.op .mul (.num 4) (.param 1)) (.int (4 * i.val : Nat)) :=
      (Has.num 4).op (Has.param rfl) (by simp only [Op.apply]; norm_cast)
    have hb0 : Has defs E0 (.index (.param 0) (.op .mul (.num 4) (.param 1))) (valU8 (bs[4 * i.val]'(by omega))) :=
      (Has.param rfl).index h4i (elem_bytes (by omega))
    have h4i1 : Has defs E0 (.op .add (.op .mul (.num 4) (.param 1)) (.num 1)) (.int (4 * i.val + 1 : Nat)) :=
      h4i.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
    have h4i2 : Has defs E0 (.op .add (.op .mul (.num 4) (.param 1)) (.num 2)) (.int (4 * i.val + 2 : Nat)) :=
      h4i.op (Has.num 2) (by simp only [Op.apply]; norm_cast)
    have h4i3 : Has defs E0 (.op .add (.op .mul (.num 4) (.param 1)) (.num 3)) (.int (4 * i.val + 3 : Nat)) :=
      h4i.op (Has.num 3) (by simp only [Op.apply]; norm_cast)
    have hb1 : Has defs E0 (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 1))) (valU8 (bs[4 * i.val + 1]'(by omega))) :=
      (Has.param rfl).index h4i1 (elem_bytes (by omega))
    have hb2 : Has defs E0 (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 2))) (valU8 (bs[4 * i.val + 2]'(by omega))) :=
      (Has.param rfl).index h4i2 (elem_bytes (by omega))
    have hb3 : Has defs E0 (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 3))) (valU8 (bs[4 * i.val + 3]'(by omega))) :=
      (Has.param rfl).index h4i3 (elem_bytes (by omega))
    have hm1 : Has defs E0 (.op .mul (.num 256) (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 1))))
        (.int ((256 * (bs[4 * i.val + 1]'(by omega)).toNat : Nat) : Int)) :=
      (Has.num 256).op hb1 (by simp only [Op.apply, valU8]; norm_cast)
    have hm2 : Has defs E0 (.op .mul (.num 65536) (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 2))))
        (.int ((65536 * (bs[4 * i.val + 2]'(by omega)).toNat : Nat) : Int)) :=
      (Has.num 65536).op hb2 (by simp only [Op.apply, valU8]; norm_cast)
    have hm3 : Has defs E0 (.op .mul (.num 16777216) (.index (.param 0) (.op .add (.op .mul (.num 4) (.param 1)) (.num 3))))
        (.int ((16777216 * (bs[4 * i.val + 3]'(by omega)).toNat : Nat) : Int)) :=
      (Has.num 16777216).op hb3 (by simp only [Op.apply, valU8]; norm_cast)
    have hs1 := hb0.op hm1 (by rfl : Op.add.apply (valU8 _) _ = some (.int (((bs[4 * i.val]'(by omega)).toNat + 256 * (bs[4 * i.val + 1]'(by omega)).toNat : Nat) : Int)))
    have hs2 := hs1.op hm2 (by rfl : Op.add.apply _ _ = some (.int (((bs[4 * i.val]'(by omega)).toNat + 256 * (bs[4 * i.val + 1]'(by omega)).toNat + 65536 * (bs[4 * i.val + 2]'(by omega)).toNat : Nat) : Int)))
    refine hs2.op hm3 ?_
    simp only [Op.apply, valU32]
    congr 2
    have hword : ((Blake3.wordsLE ⟨bs.toArray⟩ 0 16)[i]).toNat =
        (bs[4 * i.val]'(by omega)).toNat + 256 * (bs[4 * i.val + 1]'(by omega)).toNat +
        65536 * (bs[4 * i.val + 2]'(by omega)).toNat + 16777216 * (bs[4 * i.val + 3]'(by omega)).toNat := by
      have hget : ∀ k (hk : k < bs.length), ((⟨bs.toArray⟩ : ByteArray).get! k) = bs[k] := by
        intro k hk
        simp only [ByteArray.get!, getElem!_def, List.getElem?_toArray, List.getElem?_eq_getElem hk]
      have hwl : (Blake3.wordsLE ⟨bs.toArray⟩ 0 16)[i] =
          ((⟨bs.toArray⟩ : ByteArray).get! (4 * i.val)).toUInt32 <<< (0 : UInt32) |||
          ((⟨bs.toArray⟩ : ByteArray).get! (4 * i.val + 1)).toUInt32 <<< (8 : UInt32) |||
          ((⟨bs.toArray⟩ : ByteArray).get! (4 * i.val + 2)).toUInt32 <<< (16 : UInt32) |||
          ((⟨bs.toArray⟩ : ByteArray).get! (4 * i.val + 3)).toUInt32 <<< (24 : UInt32) := by
        simp [Blake3.wordsLE]
      rw [hwl, hget (4 * i.val) (by omega), hget (4 * i.val + 1) (by omega),
        hget (4 * i.val + 2) (by omega), hget (4 * i.val + 3) (by omega)]
      have b0 := (bs[4 * i.val]'(by omega)).toNat_lt
      have b1 := (bs[4 * i.val + 1]'(by omega)).toNat_lt
      have b2 := (bs[4 * i.val + 2]'(by omega)).toNat_lt
      have b3 := (bs[4 * i.val + 3]'(by omega)).toNat_lt
      simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
      generalize (bs[4 * i.val]'(by omega)).toNat = c0 at b0 ⊢
      generalize (bs[4 * i.val + 1]'(by omega)).toNat = c1 at b1 ⊢
      generalize (bs[4 * i.val + 2]'(by omega)).toNat = c2 at b2 ⊢
      generalize (bs[4 * i.val + 3]'(by omega)).toNat = c3 at b3 ⊢
      have p8 : (2 : Nat) ^ 8 = 256 := by decide
      have p16 : (2 : Nat) ^ 16 = 65536 := by decide
      have p24 : (2 : Nat) ^ 24 = 16777216 := by decide
      have p32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      have s0 : (0 : UInt32).toNat % 32 = 0 := by decide
      have s8 : (8 : UInt32).toNat % 32 = 8 := by decide
      have s16 : (16 : UInt32).toNat % 32 = 16 := by decide
      have s24 : (24 : UInt32).toNat % 32 = 24 := by decide
      rw [s0, s8, s16, s24]
      have m0 : c0 * 2 ^ 0 % 2 ^ 32 = c0 := by rw [Nat.pow_zero, Nat.mul_one, p32]; omega
      have m1 : c1 * 2 ^ 8 % 2 ^ 32 = 2 ^ 8 * c1 := by rw [Nat.mul_comm c1, p8, p32]; omega
      have m2 : c2 * 2 ^ 16 % 2 ^ 32 = 2 ^ 16 * c2 := by rw [Nat.mul_comm c2, p16, p32]; omega
      have m3 : c3 * 2 ^ 24 % 2 ^ 32 = 2 ^ 24 * c3 := by rw [Nat.mul_comm c3, p24, p32]; omega
      rw [m0, m1, m2, m3]
      have o1 : c0 ||| 2 ^ 8 * c1 = 2 ^ 8 * c1 + c0 := by
        rw [Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt (show c0 < 2 ^ 8 by omega) c1).symm
      rw [o1]
      have o2 : (2 ^ 8 * c1 + c0) ||| 2 ^ 16 * c2 = 2 ^ 16 * c2 + (2 ^ 8 * c1 + c0) := by
        rw [Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt (show 2 ^ 8 * c1 + c0 < 2 ^ 16 by rw [p8, p16]; omega) c2).symm
      rw [o2]
      have o3 : (2 ^ 16 * c2 + (2 ^ 8 * c1 + c0)) ||| 2 ^ 24 * c3 = 2 ^ 24 * c3 + (2 ^ 16 * c2 + (2 ^ 8 * c1 + c0)) := by
        rw [Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt (show 2 ^ 16 * c2 + (2 ^ 8 * c1 + c0) < 2 ^ 24 by rw [p8, p16, p24]; omega) c3).symm
      rw [o3, p8, p16, p24]
      omega
    rw [hword]
    simp only [Int.natCast_add, Int.natCast_mul]

/-- One quarter-round on four `UInt32` words. -/
def gWords (a b c d mx my : UInt32) : List UInt32 :=
  let a1 := a + b + mx
  let d1 := Blake3.rotr (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := Blake3.rotr (b ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := Blake3.rotr (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := Blake3.rotr (b1 ^^^ c2) 7
  [a2, b2, c2, d2]

theorem g_has {defs : List Definition} {kRotr kG : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hG : defs[kG]? = some (gDef kRotr))
    {E : Env} {es ex ey : Expr} {a b c d mx my : UInt32}
    (hs : Has defs E es (valWords [a, b, c, d])) (hx : Has defs E ex (valU32 mx)) (hy : Has defs E ey (valU32 my)) :
    Has defs E (.use kG (exprCons [es, ex, ey])) (valWords (gWords a b c d mx my)) := by
  refine Has.use hG (Has.cons hs (Has.cons hx (Has.cons hy Has.nil))) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [gDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_words_fixed rfl
    · exact has_u32 mx
    · exact has_u32 my
  · let E0 : Env := { params := [valWords [a, b, c, d], valU32 mx, valU32 my], names := (gDef kRotr).names }
    have hp0 : Has defs E0 (.index (.param 0) (.num 0)) (valU32 a) := (Has.param rfl).index (Has.num 0) rfl
    have hp1 : Has defs E0 (.index (.param 0) (.num 1)) (valU32 b) := (Has.param rfl).index (Has.num 1) rfl
    have hp2 : Has defs E0 (.index (.param 0) (.num 2)) (valU32 c) := (Has.param rfl).index (Has.num 2) rfl
    have hp3 : Has defs E0 (.index (.param 0) (.num 3)) (valU32 d) := (Has.param rfl).index (Has.num 3) rfl
    have ha1 : Has defs E0 (.here 5) (valU32 (a + b + mx)) :=
      Has.here rfl (has_u32_add3_mod hp0 hp1 (Has.param rfl))
    have hd1 : Has defs E0 (.here 6) (valU32 (Blake3.rotr (d ^^^ (a + b + mx)) 16)) :=
      Has.here rfl (rotr32_has hRotr (by decide) (by decide) (has_u32_xor hp3 ha1) (Has.num 16))
    have hc1 : Has defs E0 (.here 4) (valU32 (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) :=
      Has.here rfl (has_u32_add_mod hp2 hd1)
    have hb1 : Has defs E0 (.here 7) (valU32 (Blake3.rotr (b ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) 12)) :=
      Has.here rfl (rotr32_has hRotr (by decide) (by decide) (has_u32_xor hp1 hc1) (Has.num 12))
    have ha2 : Has defs E0 (.here 1) (valU32 (a + b + mx + Blake3.rotr (b ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) 12 + my)) :=
      Has.here rfl (has_u32_add3_mod ha1 hb1 (Has.param rfl))
    have hd2 : Has defs E0 (.here 2) (valU32 (Blake3.rotr (Blake3.rotr (d ^^^ (a + b + mx)) 16 ^^^ (a + b + mx + Blake3.rotr (b ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) 12 + my)) 8)) :=
      Has.here rfl (rotr32_has hRotr (by decide) (by decide) (has_u32_xor hd1 ha2) (Has.num 8))
    have hc2 : Has defs E0 (.here 3) (valU32 (c + Blake3.rotr (d ^^^ (a + b + mx)) 16 + Blake3.rotr (Blake3.rotr (d ^^^ (a + b + mx)) 16 ^^^ (a + b + mx + Blake3.rotr (b ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) 12 + my)) 8)) :=
      Has.here rfl (has_u32_add_mod hc1 hd2)
    have hb2 : Has defs E0 (.here 0) (valU32 (Blake3.rotr (Blake3.rotr (b ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) 12 ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16 + Blake3.rotr (Blake3.rotr (d ^^^ (a + b + mx)) 16 ^^^ (a + b + mx + Blake3.rotr (b ^^^ (c + Blake3.rotr (d ^^^ (a + b + mx)) 16)) 12 + my)) 8)) 7)) :=
      Has.here rfl (rotr32_has hRotr (by decide) (by decide) (has_u32_xor hb1 hc2) (Has.num 7))
    exact Has.list (Has.cons ha2 (Has.cons hb2 (Has.cons hc2 (Has.cons hd2 Has.nil))))

theorem gWords_of_quad (x y : Vector UInt32 16) (a b c d : Fin 16) (mx my : UInt32)
    (hq : Specified.quad y a b c d = (Specified.quad x a b c d).mix (Specified.W mx) (Specified.W my)) :
    gWords x[a] x[b] x[c] x[d] mx my = [y[a], y[b], y[c], y[d]] := by
  have hW : ∀ p q : UInt32, Specified.W p = Specified.W q → p = q := fun p q h =>
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (congrArg Fin.val h))
  have r16 : ∀ z, Specified.W (Blake3.rotr z 16) = Blake3Words.rotate (Specified.W z) 16 := fun z => Specified.W_rotr z 16 (by decide) (by decide)
  have r12 : ∀ z, Specified.W (Blake3.rotr z 12) = Blake3Words.rotate (Specified.W z) 12 := fun z => Specified.W_rotr z 12 (by decide) (by decide)
  have r8 : ∀ z, Specified.W (Blake3.rotr z 8) = Blake3Words.rotate (Specified.W z) 8 := fun z => Specified.W_rotr z 8 (by decide) (by decide)
  have r7 : ∀ z, Specified.W (Blake3.rotr z 7) = Blake3Words.rotate (Specified.W z) 7 := fun z => Specified.W_rotr z 7 (by decide) (by decide)
  let a1 := x[a] + x[b] + mx
  let d1 := Blake3.rotr (x[d] ^^^ a1) 16
  let c1 := x[c] + d1
  let b1 := Blake3.rotr (x[b] ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := Blake3.rotr (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := Blake3.rotr (b1 ^^^ c2) 7
  have hx : Specified.quad y a b c d = ⟨Specified.W a2, Specified.W b2, Specified.W c2, Specified.W d2⟩ := by
    rw [hq]; unfold Specified.quad Blake3Words.Quad.mix
    simp only [a1, d1, c1, b1, a2, d2, c2, b2, Specified.W_add, Specified.W_xor, r16, r12, r8, r7]
  unfold Specified.quad at hx
  injection hx with h0 h1 h2 h3
  have e0 := hW _ _ h0; have e1 := hW _ _ h1; have e2 := hW _ _ h2; have e3 := hW _ _ h3
  change [a2, b2, c2, d2] = [y[a], y[b], y[c], y[d]]
  rw [e0, e1, e2, e3]

/-- First half (column quarter-rounds) of `roundDef`. -/
theorem round_cols {defs : List Definition} {kRotr kG : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hG : defs[kG]? = some (gDef kRotr))
    (s m : Vector UInt32 16) :
    let E0 : Env := { params := [valVec s, valVec m], names := (roundDef kG).names }
    let u := Blake3.G (Blake3.G (Blake3.G (Blake3.G s 0 4 8 12 m[0] m[1]) 1 5 9 13 m[2] m[3]) 2 6 10 14 m[4] m[5]) 3 7 11 15 m[6] m[7]
    Has defs E0 (.here 1) (valWords [u[(0 : Fin 16)], u[(4 : Fin 16)], u[(8 : Fin 16)], u[(12 : Fin 16)]]) ∧
    Has defs E0 (.here 0) (valWords [u[(1 : Fin 16)], u[(5 : Fin 16)], u[(9 : Fin 16)], u[(13 : Fin 16)]]) ∧
    Has defs E0 (.here 4) (valWords [u[(2 : Fin 16)], u[(6 : Fin 16)], u[(10 : Fin 16)], u[(14 : Fin 16)]]) ∧
    Has defs E0 (.here 6) (valWords [u[(3 : Fin 16)], u[(7 : Fin 16)], u[(11 : Fin 16)], u[(15 : Fin 16)]]) := by
  intro E0
  obtain ⟨u, hu⟩ : ∃ u, u = Blake3.G (Blake3.G (Blake3.G (Blake3.G s 0 4 8 12 m[0] m[1]) 1 5 9 13 m[2] m[3]) 2 6 10 14 m[4] m[5]) 3 7 11 15 m[6] m[7] := ⟨_, rfl⟩
  rw [← hu]
  have sAt (i : Fin 16) : Has defs E0 (.index (.param 0) (.num i.val)) (valU32 s[i]) :=
    (Has.param rfl).index (Has.num i.val) (elem_vec s i)
  have mAt (i : Fin 16) : Has defs E0 (.index (.param 1) (.num i.val)) (valU32 m[i]) :=
    (Has.param rfl).index (Has.num i.val) (elem_vec m i)
  have hcol := Specified.four s m[0] m[1] m[2] m[3] m[4] m[5] m[6] m[7]
    (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val + 4, by omega⟩)
    (fun i => ⟨i.val + 8, by omega⟩) (fun i => ⟨i.val + 12, by omega⟩) (by decide) (by decide)
  dsimp only at hcol
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := g_has hRotr hG (Has.list (Has.cons (sAt 0) (Has.cons (sAt 4) (Has.cons (sAt 8) (Has.cons (sAt 12) Has.nil))))) (mAt 0) (mAt 1)
    rw [gWords_of_quad s u 0 4 8 12 m[(0 : Fin 16)] m[(1 : Fin 16)] (by rw [hu]; exact hcol.1)] at h
    exact Has.here rfl h
  · have h := g_has hRotr hG (Has.list (Has.cons (sAt 1) (Has.cons (sAt 5) (Has.cons (sAt 9) (Has.cons (sAt 13) Has.nil))))) (mAt 2) (mAt 3)
    rw [gWords_of_quad s u 1 5 9 13 m[(2 : Fin 16)] m[(3 : Fin 16)] (by rw [hu]; exact hcol.2.1)] at h
    exact Has.here rfl h
  · have h := g_has hRotr hG (Has.list (Has.cons (sAt 2) (Has.cons (sAt 6) (Has.cons (sAt 10) (Has.cons (sAt 14) Has.nil))))) (mAt 4) (mAt 5)
    rw [gWords_of_quad s u 2 6 10 14 m[(4 : Fin 16)] m[(5 : Fin 16)] (by rw [hu]; exact hcol.2.2.1)] at h
    exact Has.here rfl h
  · have h := g_has hRotr hG (Has.list (Has.cons (sAt 3) (Has.cons (sAt 7) (Has.cons (sAt 11) (Has.cons (sAt 15) Has.nil))))) (mAt 6) (mAt 7)
    rw [gWords_of_quad s u 3 7 11 15 m[(6 : Fin 16)] m[(7 : Fin 16)] (by rw [hu]; exact hcol.2.2.2)] at h
    exact Has.here rfl h

theorem round_has {defs : List Definition} {kRotr kG kRound : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hG : defs[kG]? = some (gDef kRotr))
    (hRound : defs[kRound]? = some (roundDef kG))
    {E : Env} {es em : Expr} (s m : Vector UInt32 16)
    (hs : Has defs E es (valVec s)) (hm : Has defs E em (valVec m)) :
    Has defs E (.use kRound (exprCons [es, em])) (valVec (Specified.turn s m)) := by
  refine Has.use hRound (Has.cons hs (Has.cons hm Has.nil)) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [roundDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact has_vec _
  · obtain ⟨E0, hE0⟩ : ∃ E0 : Env, E0 = { params := [valVec s, valVec m], names := (roundDef kG).names } := ⟨_, rfl⟩
    have hE0v : { E0 with vars := [] } = E0 := by rw [hE0]
    have mAt (i : Fin 16) : Has defs E0 (.index (.param 1) (.num i.val)) (valU32 m[i]) :=
      (Has.param (by rw [hE0]; rfl)).index (Has.num i.val) (elem_vec m i)
    have mkHere (idx : Nat) (e : Expr) (v : Val) (hn : (roundDef kG).names[idx]? = some e) (he : Has defs E0 e v) :
        Has defs E0 (.here idx) v := Has.here (by rw [hE0]; exact hn) (by rw [hE0v]; exact he)
    obtain ⟨u, hu⟩ : ∃ u, u = Blake3.G (Blake3.G (Blake3.G (Blake3.G s 0 4 8 12 m[0] m[1]) 1 5 9 13 m[2] m[3]) 2 6 10 14 m[4] m[5]) 3 7 11 15 m[6] m[7] := ⟨_, rfl⟩
    obtain ⟨hv0, hv1, hv2, hv3⟩ := round_cols hRotr hG s m
    rw [← hE0, ← hu] at hv0 hv1 hv2 hv3
    obtain ⟨w, hw⟩ : ∃ w, w = Specified.turn s m := ⟨_, rfl⟩
    have htw : w = Blake3.G (Blake3.G (Blake3.G (Blake3.G u 0 5 10 15 m[8] m[9]) 1 6 11 12 m[10] m[11]) 2 7 8 13 m[12] m[13]) 3 4 9 14 m[14] m[15] := by
      rw [hw, hu]; rfl
    have hdia := Specified.four u m[8] m[9] m[10] m[11] m[12] m[13] m[14] m[15]
      (fun i => ⟨i.val, by omega⟩) (fun i => ⟨(i.val + 1) % 4 + 4, by omega⟩)
      (fun i => ⟨(i.val + 2) % 4 + 8, by omega⟩) (fun i => ⟨(i.val + 3) % 4 + 12, by omega⟩) (by decide) (by decide)
    dsimp only at hdia
    have hd0 : Specified.quad w 0 5 10 15 = (Specified.quad u 0 5 10 15).mix (Specified.W m[8]) (Specified.W m[9]) := by rw [htw]; exact hdia.1
    have hd1 : Specified.quad w 1 6 11 12 = (Specified.quad u 1 6 11 12).mix (Specified.W m[10]) (Specified.W m[11]) := by rw [htw]; exact hdia.2.1
    have hd2 : Specified.quad w 2 7 8 13 = (Specified.quad u 2 7 8 13).mix (Specified.W m[12]) (Specified.W m[13]) := by rw [htw]; exact hdia.2.2.1
    have hd3 : Specified.quad w 3 4 9 14 = (Specified.quad u 3 4 9 14).mix (Specified.W m[14]) (Specified.W m[15]) := by rw [htw]; exact hdia.2.2.2
    clear hdia htw hu
    have i0 {e} {a b c d : UInt32} (h : Has defs E0 e (valWords [a, b, c, d])) : Has defs E0 (.index e (.num 0)) (valU32 a) := h.index (Has.num 0) rfl
    have i1 {e} {a b c d : UInt32} (h : Has defs E0 e (valWords [a, b, c, d])) : Has defs E0 (.index e (.num 1)) (valU32 b) := h.index (Has.num 1) rfl
    have i2 {e} {a b c d : UInt32} (h : Has defs E0 e (valWords [a, b, c, d])) : Has defs E0 (.index e (.num 2)) (valU32 c) := h.index (Has.num 2) rfl
    have i3 {e} {a b c d : UInt32} (h : Has defs E0 e (valWords [a, b, c, d])) : Has defs E0 (.index e (.num 3)) (valU32 d) := h.index (Has.num 3) rfl
    have hv4 : Has defs E0 (.here 2) (valWords [w[(0 : Fin 16)], w[(5 : Fin 16)], w[(10 : Fin 16)], w[(15 : Fin 16)]]) := by
      have h := g_has hRotr hG (Has.list (Has.cons (i0 hv0) (Has.cons (i1 hv1) (Has.cons (i2 hv2) (Has.cons (i3 hv3) Has.nil))))) (mAt 8) (mAt 9)
      rw [gWords_of_quad u w 0 5 10 15 m[(8 : Fin 16)] m[(9 : Fin 16)] hd0] at h; exact mkHere 2 _ _ rfl h
    have hv5 : Has defs E0 (.here 3) (valWords [w[(1 : Fin 16)], w[(6 : Fin 16)], w[(11 : Fin 16)], w[(12 : Fin 16)]]) := by
      have h := g_has hRotr hG (Has.list (Has.cons (i0 hv1) (Has.cons (i1 hv2) (Has.cons (i2 hv3) (Has.cons (i3 hv0) Has.nil))))) (mAt 10) (mAt 11)
      rw [gWords_of_quad u w 1 6 11 12 m[(10 : Fin 16)] m[(11 : Fin 16)] hd1] at h; exact mkHere 3 _ _ rfl h
    have hv6 : Has defs E0 (.here 5) (valWords [w[(2 : Fin 16)], w[(7 : Fin 16)], w[(8 : Fin 16)], w[(13 : Fin 16)]]) := by
      have h := g_has hRotr hG (Has.list (Has.cons (i0 hv2) (Has.cons (i1 hv3) (Has.cons (i2 hv0) (Has.cons (i3 hv1) Has.nil))))) (mAt 12) (mAt 13)
      rw [gWords_of_quad u w 2 7 8 13 m[(12 : Fin 16)] m[(13 : Fin 16)] hd2] at h; exact mkHere 5 _ _ rfl h
    have hv7 : Has defs E0 (.here 7) (valWords [w[(3 : Fin 16)], w[(4 : Fin 16)], w[(9 : Fin 16)], w[(14 : Fin 16)]]) := by
      have h := g_has hRotr hG (Has.list (Has.cons (i0 hv3) (Has.cons (i1 hv0) (Has.cons (i2 hv1) (Has.cons (i3 hv2) Has.nil))))) (mAt 14) (mAt 15)
      rw [gWords_of_quad u w 3 4 9 14 m[(14 : Fin 16)] m[(15 : Fin 16)] hd3] at h; exact mkHere 7 _ _ rfl h
    have hlist : w.toList = [w[(0 : Fin 16)], w[(1 : Fin 16)], w[(2 : Fin 16)], w[(3 : Fin 16)],
        w[(4 : Fin 16)], w[(5 : Fin 16)], w[(6 : Fin 16)], w[(7 : Fin 16)],
        w[(8 : Fin 16)], w[(9 : Fin 16)], w[(10 : Fin 16)], w[(11 : Fin 16)],
        w[(12 : Fin 16)], w[(13 : Fin 16)], w[(14 : Fin 16)], w[(15 : Fin 16)]] := by
      obtain ⟨⟨l⟩, hl⟩ := w
      match l, hl with
      | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15], _ => rfl
    rw [← hw, ← hE0]
    show Has defs E0 (roundDef kG).body (valVec w)
    unfold valVec valWords; rw [hlist]
    exact Has.list (
      Has.cons (i0 hv4) (Has.cons (i0 hv5) (Has.cons (i0 hv6) (Has.cons (i0 hv7)
      (Has.cons (i1 hv7) (Has.cons (i1 hv4) (Has.cons (i1 hv5) (Has.cons (i1 hv6)
      (Has.cons (i2 hv6) (Has.cons (i2 hv7) (Has.cons (i2 hv4) (Has.cons (i2 hv5)
      (Has.cons (i3 hv5) (Has.cons (i3 hv6) (Has.cons (i3 hv7) (Has.cons (i3 hv4) Has.nil))))))))))))))))

theorem permute_has {defs : List Definition} {kPerm : Nat} (hd : defs[kPerm]? = some permuteDef)
    {E : Env} {em : Expr} (m : Vector UInt32 16) (hm : Has defs E em (valVec m)) :
    Has defs E (.use kPerm (exprCons [em])) (valVec (Blake3.PERMUTE m)) := by
  refine Has.use hd (Has.cons hm Has.nil) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [permuteDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; exact has_vec m
  · let E0 : Env := { params := [valVec m], names := [] }
    have mAt (i : Fin 16) : Has defs E0 (.index (.param 0) (.num i.val)) (valU32 m[i]) :=
      (Has.param rfl).index (Has.num i.val) (elem_vec m i)
    have hlist : (Blake3.PERMUTE m).toList =
        [m[(2 : Fin 16)], m[(6 : Fin 16)], m[(3 : Fin 16)], m[(10 : Fin 16)],
         m[(7 : Fin 16)], m[(0 : Fin 16)], m[(4 : Fin 16)], m[(13 : Fin 16)],
         m[(1 : Fin 16)], m[(11 : Fin 16)], m[(12 : Fin 16)], m[(5 : Fin 16)],
         m[(9 : Fin 16)], m[(14 : Fin 16)], m[(15 : Fin 16)], m[(8 : Fin 16)]] := by
      unfold Blake3.PERMUTE Blake3.PERMUTATION
      simp [Vector.toList_ofFn, List.ofFn_succ, Fin.getElem_fin]
    unfold valVec valWords; rw [hlist]
    exact Has.list (
      Has.cons (mAt 2) (Has.cons (mAt 6) (Has.cons (mAt 3) (Has.cons (mAt 10)
      (Has.cons (mAt 7) (Has.cons (mAt 0) (Has.cons (mAt 4) (Has.cons (mAt 13)
      (Has.cons (mAt 1) (Has.cons (mAt 11) (Has.cons (mAt 12) (Has.cons (mAt 5)
      (Has.cons (mAt 9) (Has.cons (mAt 14) (Has.cons (mAt 15) (Has.cons (mAt 8) Has.nil))))))))))))))))

/-- The seven rounds in `compressNames` evaluate `here 11` to `Specified.turns 7 (Specified.begin_ h t len flags) m`. -/
theorem seven_rounds_has {defs : List Definition} {kRotr kLe32 kG kRound kPerm : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef)
    (h : Vector UInt32 8) {bs : List UInt8} (hlen : bs.length = 64) (len : UInt8) (t : UInt64) (flags : UInt8) :
    let E0 : Env := { params := [valVec h, valBytes bs, valU8 len, .int t.toNat, valU8 flags], names := compressNames kLe32 kRound kPerm }
    let m0 := Blake3.wordsLE ⟨bs.toArray⟩ 0 16
    Has defs E0 (.here 11) (valVec (Specified.turns 7 (Specified.begin_ h t len.toUInt32 flags.toUInt32) m0)) := by
  intro E0 m0
  have m0i (i : Fin 16) : Has defs E0 (.use kLe32 (exprCons [.param 1, .num i.val])) (valU32 m0[i]) :=
    le32_has hLe32 hlen i (Has.param rfl) (Has.num i.val)
  have hm0List : m0.toList = [m0[0], m0[1], m0[2], m0[3], m0[4], m0[5], m0[6], m0[7],
      m0[8], m0[9], m0[10], m0[11], m0[12], m0[13], m0[14], m0[15]] := by
    obtain ⟨⟨l⟩, hl⟩ := m0
    match l, hl with | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
  have hm0 : Has defs E0 (.here 5) (valVec m0) := by
    refine Has.here rfl ?_
    unfold valVec valWords; rw [hm0List]
    exact Has.list (
      Has.cons (m0i 0) (Has.cons (m0i 1) (Has.cons (m0i 2) (Has.cons (m0i 3)
      (Has.cons (m0i 4) (Has.cons (m0i 5) (Has.cons (m0i 6) (Has.cons (m0i 7)
      (Has.cons (m0i 8) (Has.cons (m0i 9) (Has.cons (m0i 10) (Has.cons (m0i 11)
      (Has.cons (m0i 12) (Has.cons (m0i 13) (Has.cons (m0i 14) (Has.cons (m0i 15) Has.nil))))))))))))))))
  have hAt (i : Fin 8) : Has defs E0 (.index (.param 0) (.num i.val)) (valU32 h[i]) :=
    (Has.param rfl).index (Has.num i.val) (elem_vec h i)
  have hlenU : Has defs E0 (.param 2) (valU32 len.toUInt32) := by
    have : valU8 len = valU32 len.toUInt32 := by simp [valU8, valU32]
    rw [← this]; exact Has.param rfl
  have hflgU : Has defs E0 (.param 4) (valU32 flags.toUInt32) := by
    have : valU8 flags = valU32 flags.toUInt32 := by simp [valU8, valU32]
    rw [← this]; exact Has.param rfl
  have hs0 : Has defs E0 (.here 6) (valVec (Specified.begin_ h t len.toUInt32 flags.toUInt32)) := by
    refine Has.here rfl ?_
    exact Has.list (
      Has.cons (hAt 0) (Has.cons (hAt 1) (Has.cons (hAt 2) (Has.cons (hAt 3)
      (Has.cons (hAt 4) (Has.cons (hAt 5) (Has.cons (hAt 6) (Has.cons (hAt 7)
      (Has.cons (Has.num 1779033703) (Has.cons (Has.num 3144134277) (Has.cons (Has.num 1013904242) (Has.cons (Has.num 2773480762)
      (Has.cons (has_u64_low (Has.param rfl)) (Has.cons (has_u64_high (Has.param rfl))
      (Has.cons hlenU (Has.cons hflgU Has.nil))))))))))))))))
  let s0 := Specified.begin_ h t len.toUInt32 flags.toUInt32
  let r1 := Specified.turn s0 m0; let m1 := Blake3.PERMUTE m0
  let r2 := Specified.turn r1 m1; let m2 := Blake3.PERMUTE m1
  let r3 := Specified.turn r2 m2; let m3 := Blake3.PERMUTE m2
  let r4 := Specified.turn r3 m3; let m4 := Blake3.PERMUTE m3
  let r5 := Specified.turn r4 m4; let m5 := Blake3.PERMUTE m4
  let r6 := Specified.turn r5 m5; let m6 := Blake3.PERMUTE m5
  have hr1 : Has defs E0 (.here 10) (valVec r1) := Has.here rfl (round_has hRotr hG hRound s0 m0 hs0 hm0)
  have hm1 : Has defs E0 (.here 0) (valVec m1) := Has.here rfl (permute_has hPerm m0 hm0)
  have hr2 : Has defs E0 (.here 8) (valVec r2) := Has.here rfl (round_has hRotr hG hRound r1 m1 hr1 hm1)
  have hm2 : Has defs E0 (.here 12) (valVec m2) := Has.here rfl (permute_has hPerm m1 hm1)
  have hr3 : Has defs E0 (.here 14) (valVec r3) := Has.here rfl (round_has hRotr hG hRound r2 m2 hr2 hm2)
  have hm3 : Has defs E0 (.here 4) (valVec m3) := Has.here rfl (permute_has hPerm m2 hm2)
  have hr4 : Has defs E0 (.here 2) (valVec r4) := Has.here rfl (round_has hRotr hG hRound r3 m3 hr3 hm3)
  have hm4 : Has defs E0 (.here 3) (valVec m4) := Has.here rfl (permute_has hPerm m3 hm3)
  have hr5 : Has defs E0 (.here 1) (valVec r5) := Has.here rfl (round_has hRotr hG hRound r4 m4 hr4 hm4)
  have hm5 : Has defs E0 (.here 7) (valVec m5) := Has.here rfl (permute_has hPerm m4 hm4)
  have hr6 : Has defs E0 (.here 13) (valVec r6) := Has.here rfl (round_has hRotr hG hRound r5 m5 hr5 hm5)
  have hm6 : Has defs E0 (.here 9) (valVec m6) := Has.here rfl (permute_has hPerm m5 hm5)
  exact Has.here rfl (round_has hRotr hG hRound r6 m6 hr6 hm6)

/-- **Full 16-word XOF compression** in Accord 1 equals `Blake3.BLAKE3_COMPRESS` from `Blake3Spec.lean`. -/
theorem compress_xof_has {defs : List Definition} {kRotr kLe32 kG kRound kPerm kXof : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hXof : defs[kXof]? = some (compressXofDef kLe32 kRound kPerm))
    {E : Env} {ecv eb elen ectr eflg : Expr}
    (h : Vector UInt32 8) {bs : List UInt8} (hlen : bs.length = 64) (len : UInt8) (t : UInt64) (flags : UInt8)
    (hcv : Has defs E ecv (valVec h)) (hb : Has defs E eb (valBytes bs))
    (hl : Has defs E elen (valU8 len)) (ht : Has defs E ectr (.int t.toNat)) (hf : Has defs E eflg (valU8 flags)) :
    Has defs E (.use kXof (exprCons [ecv, eb, elen, ectr, eflg]))
      (valVec (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE ⟨bs.toArray⟩ 0 16) t len.toUInt32 flags.toUInt32)) := by
  refine Has.use hXof (Has.cons hcv (Has.cons hb (Has.cons hl (Has.cons ht (Has.cons hf Has.nil))))) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [compressXofDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec h
    · exact has_bytes_fixed hlen
    · exact has_u8 len
    · exact has_u64 t
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec h, valBytes bs, valU8 len, .int t.toNat, valU8 flags], names := compressNames kLe32 kRound kPerm }
    have hr7 := seven_rounds_has hRotr hLe32 hG hRound hPerm h hlen len t flags
    let r7 := Specified.turns 7 (Specified.begin_ h t len.toUInt32 flags.toUInt32) (Blake3.wordsLE ⟨bs.toArray⟩ 0 16)
    have rAt (i : Fin 16) : Has defs E0 (.index (.here 11) (.num i.val)) (valU32 r7[i]) :=
      hr7.index (Has.num i.val) (elem_vec r7 i)
    have hAt (i : Fin 8) : Has defs E0 (.index (.param 0) (.num i.val)) (valU32 h[i]) :=
      (Has.param rfl).index (Has.num i.val) (elem_vec h i)
    rw [Specified.compress_is]
    exact Has.list (
      Has.cons (has_u32_xor (rAt 0) (rAt 8)) (Has.cons (has_u32_xor (rAt 1) (rAt 9))
      (Has.cons (has_u32_xor (rAt 2) (rAt 10)) (Has.cons (has_u32_xor (rAt 3) (rAt 11))
      (Has.cons (has_u32_xor (rAt 4) (rAt 12)) (Has.cons (has_u32_xor (rAt 5) (rAt 13))
      (Has.cons (has_u32_xor (rAt 6) (rAt 14)) (Has.cons (has_u32_xor (rAt 7) (rAt 15))
      (Has.cons (has_u32_xor (rAt 8) (hAt 0)) (Has.cons (has_u32_xor (rAt 9) (hAt 1))
      (Has.cons (has_u32_xor (rAt 10) (hAt 2)) (Has.cons (has_u32_xor (rAt 11) (hAt 3))
      (Has.cons (has_u32_xor (rAt 12) (hAt 4)) (Has.cons (has_u32_xor (rAt 13) (hAt 5))
      (Has.cons (has_u32_xor (rAt 14) (hAt 6)) (Has.cons (has_u32_xor (rAt 15) (hAt 7)) Has.nil))))))))))))))))

theorem first8_end (r7 : Vector UInt32 16) (h : Vector UInt32 8) :
    (Blake3.first8 (Specified.end_ r7 h)).toList =
      [r7[0] ^^^ r7[8], r7[1] ^^^ r7[9], r7[2] ^^^ r7[10], r7[3] ^^^ r7[11],
       r7[4] ^^^ r7[12], r7[5] ^^^ r7[13], r7[6] ^^^ r7[14], r7[7] ^^^ r7[15]] := by
  unfold Blake3.first8 Specified.end_ Blake3.lo
  simp [Vector.toList_ofFn, List.ofFn_succ]

/-- **8-word chaining-value compression** in Accord 1 equals `Blake3.first8 (Blake3.BLAKE3_COMPRESS ...)` from `Blake3Spec.lean`. -/
theorem compress_cv_has {defs : List Definition} {kRotr kLe32 kG kRound kPerm kCv : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    {E : Env} {ecv eb elen ectr eflg : Expr}
    (h : Vector UInt32 8) {bs : List UInt8} (hlen : bs.length = 64) (len : UInt8) (t : UInt64) (flags : UInt8)
    (hcv : Has defs E ecv (valVec h)) (hb : Has defs E eb (valBytes bs))
    (hl : Has defs E elen (valU8 len)) (ht : Has defs E ectr (.int t.toNat)) (hf : Has defs E eflg (valU8 flags)) :
    Has defs E (.use kCv (exprCons [ecv, eb, elen, ectr, eflg]))
      (valVec (Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE ⟨bs.toArray⟩ 0 16) t len.toUInt32 flags.toUInt32))) := by
  refine Has.use hCv (Has.cons hcv (Has.cons hb (Has.cons hl (Has.cons ht (Has.cons hf Has.nil))))) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [compressCvDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec h
    · exact has_bytes_fixed hlen
    · exact has_u8 len
    · exact has_u64 t
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec h, valBytes bs, valU8 len, .int t.toNat, valU8 flags], names := compressNames kLe32 kRound kPerm }
    have hr7 := seven_rounds_has hRotr hLe32 hG hRound hPerm h hlen len t flags
    let r7 := Specified.turns 7 (Specified.begin_ h t len.toUInt32 flags.toUInt32) (Blake3.wordsLE ⟨bs.toArray⟩ 0 16)
    have rAt (i : Fin 16) : Has defs E0 (.index (.here 11) (.num i.val)) (valU32 r7[i]) :=
      hr7.index (Has.num i.val) (elem_vec r7 i)
    rw [Specified.compress_is]
    unfold valVec valWords; rw [first8_end r7 h]
    exact Has.list (
      Has.cons (has_u32_xor (rAt 0) (rAt 8)) (Has.cons (has_u32_xor (rAt 1) (rAt 9))
      (Has.cons (has_u32_xor (rAt 2) (rAt 10)) (Has.cons (has_u32_xor (rAt 3) (rAt 11))
      (Has.cons (has_u32_xor (rAt 4) (rAt 12)) (Has.cons (has_u32_xor (rAt 5) (rAt 13))
      (Has.cons (has_u32_xor (rAt 6) (rAt 14)) (Has.cons (has_u32_xor (rAt 7) (rAt 15)) Has.nil))))))))

/-- Any definition at index `kCv` that evaluates `compress_cv` identically to
    `Blake3.first8 (Blake3.BLAKE3_COMPRESS ...)` (both the inlined `compressCvDef` and
    the `compress_words`-wrapping `compressCvWrapDef` satisfy this). -/
def CompressCvOk (defs : List Definition) (kCv : Nat) : Prop :=
  ∀ {E : Env} (h : Vector UInt32 8) {bs : List UInt8} (_ : bs.length = 64)
    (len : UInt8) (t : UInt64) (flags : UInt8) {ecv eb elen ectr eflg : Expr},
    Has defs E ecv (valVec h) → Has defs E eb (valBytes bs) →
    Has defs E elen (valU8 len) → Has defs E ectr (.int t.toNat) →
    Has defs E eflg (valU8 flags) →
    Has defs E (.use kCv (exprCons [ecv, eb, elen, ectr, eflg]))
      (valVec (Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE ⟨bs.toArray⟩ 0 16) t len.toUInt32 flags.toUInt32)))

theorem compress_cv_ok {defs : List Definition} {kRotr kLe32 kG kRound kPerm kCv : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm)) :
    CompressCvOk defs kCv := by
  intro E h bs hlen len t flags ecv eb elen ectr eflg hcv hb hl ht hf
  exact compress_cv_has hRotr hLe32 hG hRound hPerm hCv h hlen len t flags hcv hb hl ht hf

/-- Mathematical specification of chaining `k` consecutive 64-byte blocks via `Blake3.BLAKE3_COMPRESS`. -/
def chainSpec (h : Vector UInt32 8) (src : List UInt8) : Nat → UInt64 → UInt8 → UInt8 → Vector UInt32 8
  | 0, _, _, _ => h
  | k + 1, t, fFirst, fMid =>
    let prev := chainSpec h src k t fFirst fMid
    let blk := (src.drop (64 * k)).take 64
    let flg := if k = 0 then fFirst else fMid
    Blake3.first8 (Blake3.BLAKE3_COMPRESS prev (Blake3.wordsLE ⟨blk.toArray⟩ 0 16) t 64 flg.toUInt32)

theorem slice_bytes {bs : List UInt8} {lo hi : Nat} (hle : lo ≤ hi) (hhi : hi ≤ bs.length) :
    element (bs.map valU8) (.list ((List.range (hi - lo)).map fun (j : Nat) => .int ((lo : Int) + j))) =
      some (valBytes ((bs.drop lo).take (hi - lo))) := by
  have aux : ∀ (m : Nat) (base : Nat), base + m ≤ bs.length →
      ((List.range m).map fun (j : Nat) => Val.int ((base : Int) + j)).mapM
        (fun v => match v with | Val.int i => if 0 ≤ i then (bs.map valU8)[i.toNat]? else none | _ => none) =
      some (((bs.drop base).take m).map valU8) := by
    intro m
    induction m with
    | zero => intro base _; simp
    | succ m ih =>
      intro base hb
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.mapM_cons]
      have h0 : base < bs.length := by omega
      have hhead : (if (0 : Int) ≤ (base : Int) + (0 : Nat) then (bs.map valU8)[((base : Int) + (0 : Nat)).toNat]? else none) =
          some (valU8 bs[base]) := by
        simp [List.getElem?_eq_getElem h0]
      have hshift : (List.range m).map ((fun (j : Nat) => Val.int ((base : Int) + j)) ∘ Nat.succ) =
          (List.range m).map (fun (j : Nat) => Val.int (((base + 1 : Nat) : Int) + j)) := by
        apply List.map_congr_left; intro j _; simp only [Function.comp_def]; congr 1; omega
      change (Option.bind (if (0 : Int) ≤ (base : Int) + (0 : Nat) then (bs.map valU8)[((base : Int) + (0 : Nat)).toNat]? else none)
        fun x => Option.bind (List.mapM _ _) fun xs => some (x :: xs)) = _
      rw [hhead, Option.bind_some, hshift, ih (base + 1) (by omega), Option.bind_some]
      have hdrop : (bs.drop base).take (m + 1) = bs[base] :: (bs.drop (base + 1)).take m := by
        rw [List.drop_eq_getElem_cons h0, List.take_succ_cons]
      rw [hdrop]; rfl
  simp only [element, valBytes]
  have haux := aux (hi - lo) lo (by omega)
  exact congrArg (Option.map Val.list) haux

/-- **Recursive `chain_chunk`** in Accord 1 equals `chainSpec` (folding `Blake3.first8 (Blake3.BLAKE3_COMPRESS ...)`). -/
theorem chain_chunk_has {defs : List Definition} {kRotr kLe32 kG kRound kPerm kCv kChain : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hChain : defs[kChain]? = some (chainChunkDef kCv kChain))
    (h : Vector UInt32 8) (src : List UInt8) (t : UInt64) (fFirst fMid : UInt8) :
    ∀ (k : Nat), 64 * k ≤ src.length →
    ∀ {E : Env} {ecv esrc ek ectr ef0 ef1 : Expr},
    Has defs E ecv (valVec h) → Has defs E esrc (valBytes src) →
    Has defs E ek (.int k) → Has defs E ectr (.int t.toNat) →
    Has defs E ef0 (valU8 fFirst) → Has defs E ef1 (valU8 fMid) →
    Has defs E (.use kChain (exprCons [ecv, esrc, ek, ectr, ef0, ef1]))
      (valVec (chainSpec h src k t fFirst fMid)) := by
  intro k
  induction k with
  | zero =>
    intro hlen E ecv esrc ek ectr ef0 ef1 hcv hsrc hk ht hf0 hf1
    refine Has.use hChain (Has.cons hcv (Has.cons hsrc (Has.cons hk (Has.cons ht (Has.cons hf0 (Has.cons hf1 Has.nil)))))) rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainChunkDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec h
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · exact has_u64 t
      · exact has_u8 fFirst
      · exact has_u8 fMid
    · intro r hr
      let E0 : Env := { params := [valVec h, valBytes src, .int 0, .int t.toNat, valU8 fFirst, valU8 fMid], names := [] }
      simp only [chainChunkDef, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hmul : Has defs E0 (.op .mul (.num 64) (.param 2)) (.int 0) :=
          (Has.num 64).op (Has.param (E := E0) (k := 2) rfl) rfl
        have hln : Has defs E0 (.len (.param 1)) (.int src.length) := by
          have h1 : Has defs E0 (.param 1) (valBytes src) := Has.param rfl
          simpa [valBytes] using h1.len
        exact hmul.op hln (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
      · exact (Has.num 0).op (Has.param (E := E0) (k := 2) rfl) (by decide)
    · let E0 : Env := { params := [valVec h, valBytes src, .int 0, .int t.toNat, valU8 fFirst, valU8 fMid], names := [] }
      have hc : Has defs E0 (.op .eq (.param 2) (.num 0)) (.bool true) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 0) (by decide)
      exact Has.ite hc (Has.param (E := E0) (k := 0) rfl)
  | succ k ih =>
    intro hlen E ecv esrc ek ectr ef0 ef1 hcv hsrc hk ht hf0 hf1
    refine Has.use hChain (Has.cons hcv (Has.cons hsrc (Has.cons hk (Has.cons ht (Has.cons hf0 (Has.cons hf1 Has.nil)))))) rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainChunkDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec h
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · exact has_u64 t
      · exact has_u8 fFirst
      · exact has_u8 fMid
    · intro r hr
      let E0 : Env := { params := [valVec h, valBytes src, .int (k + 1 : Nat), .int t.toNat, valU8 fFirst, valU8 fMid], names := [] }
      simp only [chainChunkDef, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hmul : Has defs E0 (.op .mul (.num 64) (.param 2)) (.int ((64 * (k + 1) : Nat) : Int)) :=
          (Has.num 64).op (Has.param (E := E0) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
        have hln : Has defs E0 (.len (.param 1)) (.int src.length) := by
          have h1 : Has defs E0 (.param 1) (valBytes src) := Has.param rfl
          simpa [valBytes] using h1.len
        exact hmul.op hln (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
      · exact (Has.num 0).op (Has.param (E := E0) (k := 2) rfl) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
    · let E0 : Env := { params := [valVec h, valBytes src, .int (k + 1 : Nat), .int t.toNat, valU8 fFirst, valU8 fMid], names := [] }
      have hc : Has defs E0 (.op .eq (.param 2) (.num 0)) (.bool false) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 0) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hc ?_
      have hk1 : Has defs E0 (.op .sub (.param 2) (.num 1)) (.int k) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
      have hprev := ih (by omega) (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl) hk1
        (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
      have hlo : Has defs E0 (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.int (64 * k : Nat)) :=
        (Has.num 64).op hk1 (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs E0 (.op .mul (.num 64) (.param 2)) (.int (64 * (k + 1) : Nat)) :=
        (Has.num 64).op (Has.param rfl) (by simp only [Op.apply]; norm_cast)
      have hrng : Has defs E0 (.op .range (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.op .mul (.num 64) (.param 2)))
          (.list ((List.range (64 * (k + 1) - 64 * k)).map fun (j : Nat) => .int (((64 * k : Nat) : Int) + j))) := by
        refine hlo.op hhi ?_
        simp only [Op.apply]
        congr 2
        have : ((64 * (k + 1) : Nat) : Int) - ((64 * k : Nat) : Int) = ((64 * (k + 1) - 64 * k : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      have hsl : Has defs E0 (.index (.param 1) (.op .range (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.op .mul (.num 64) (.param 2))))
          (valBytes ((src.drop (64 * k)).take 64)) := by
        have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) (by omega))
        simpa [show 64 * (k + 1) - 64 * k = 64 by omega] using h
      have hblkLen : ((src.drop (64 * k)).take 64).length = 64 := by
        rw [List.length_take, List.length_drop]; omega
      have hflg : Has defs E0 (.ite (.op .eq (.param 2) (.num 1)) (.param 4) (.param 5))
          (valU8 (if k = 0 then fFirst else fMid)) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hc1 : Has defs E0 (.op .eq (.param 2) (.num 1)) (.bool true) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1) (by decide)
          simpa using Has.ite hc1 (Has.param (E := E0) (k := 4) rfl)
        · have hc1 : Has defs E0 (.op .eq (.param 2) (.num 1)) (.bool false) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          simpa [hk0] using Has.ite hc1 (Has.param (E := E0) (k := 5) rfl)
      have h64 : Has defs E0 (.num 64) (valU8 (64 : UInt8)) := Has.num 64
      exact compress_cv_has hRotr hLe32 hG hRound hPerm hCv
        (chainSpec h src k t fFirst fMid) hblkLen 64 t (if k = 0 then fFirst else fMid)
        hprev hsl h64 (Has.param rfl) hflg

/-! ## End-to-end machine-code soundness theorems -/

/-- Canonical contract of `compress_in_place` (parameterized only by processor features `needs`). -/
def compressInPlaceProc (needs : List String) (kCv : Nat) : Procedure where
  takes := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 1, .unsigned 8, .unsigned 1]
  mayChange := [0]
  mayReveal := some [.param 2, .param 3, .param 4]
  needs := needs
  ensures := [.op .eq (.param 0) (.use kCv (exprCons [.old 0, .param 1, .param 2, .param 3, .param 4]))]

/-- Canonical contract of `compress_xof` (parameterized only by processor features `needs`). -/
def compressXofProc (needs : List String) (kXof : Nat) : Procedure where
  takes := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 1, .unsigned 8, .unsigned 1, .list (some 16) (.unsigned 4)]
  mayChange := [5]
  mayReveal := some [.param 2, .param 3, .param 4]
  needs := needs
  ensures := [.op .eq (.param 5) (.use kXof (exprCons [.param 0, .param 1, .param 2, .param 3, .param 4]))]

/-- Canonical stack-budget expression as produced by `Accord.readBundle` (`0` or `0 + n`). -/
def stackExpr (n : Nat) : Expr := if n == 0 then .num 0 else .op .add (.num 0) (.num n)

/-- Canonical contract of `compress_blocks` (chaining `len(src) / 64` consecutive 64-byte blocks). -/
def compressBlocksProc (stack : Nat) (needs : List String) (kChain : Nat) : Procedure where
  takes := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .unsigned 8, .unsigned 1, .unsigned 1]
  requires := [.op .eq (.op .mod (.len (.param 1)) (.num 64)) (.num 0)]
  mayChange := [0]
  mayReveal := some [.len (.param 1), .param 2, .param 3, .param 4]
  stack := stackExpr stack
  needs := needs
  ensures := [.op .eq (.param 0) (.use kChain (exprCons [.old 0, .param 1, .op .div (.len (.param 1)) (.num 64), .param 2, .param 3, .param 4]))]

theorem valWords_inj : ∀ {l1 l2 : List UInt32}, l1.map valU32 = l2.map valU32 → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    injection h.1 with hi
    have hx : x = y := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Int.ofNat.inj hi))
    rw [hx, valWords_inj h.2]

theorem load_lt_pow (mem : Nat → Ode.Byte) : ∀ (n at_ : Nat), Ode.load mem at_ n < 256 ^ n
  | 0, _ => by simp [Ode.load]
  | n + 1, at_ => by
    simp only [Ode.load]
    have h1 := (mem at_).isLt
    have h2 := load_lt_pow mem n (at_ + 1)
    rw [Nat.pow_succ']
    omega

theorem inMemory_u32 (mem : Nat → Ode.Byte) (at_ n : Nat) :
    (Kind.unsigned 4).inMemory mem at_ n = valWords (memWords mem at_ n) := by
  simp only [Kind.inMemory, Kind.bytes, valWords, memWords, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_def, valU32]
  congr 1
  have hlt : Ode.load mem (at_ + i * 4) 4 < 2 ^ 32 := by
    have := load_lt_pow mem 4 (at_ + i * 4); omega
  simp [Nat.mod_eq_of_lt hlt]

theorem inMemory_u8 (mem : Nat → Ode.Byte) (at_ n : Nat) :
    (Kind.unsigned 1).inMemory mem at_ n = valBytes (memBytes mem at_ n) := by
  simp only [Kind.inMemory, Kind.bytes, valBytes, memBytes, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_def, valU8, Nat.mul_one]
  congr 1
  have hload : Ode.load mem (at_ + i) 1 = (mem (at_ + i)).val := by
    simp [Ode.load]
  rw [hload]
  simp

/-- **Machine-code soundness for `compress_in_place`**:
    any object file accepted by `Accord.verify` for a `compress_in_place` contract
    (with any processor features, x86-64 or AArch64) updates the 8 words at `cv` in memory
    to `Blake3.first8 (Blake3.BLAKE3_COMPRESS ...)` from `Blake3Spec.lean`, leaves all
    other memory as it was, and keeps `cv` and `block` out of the processor trace. -/
theorem compress_in_place_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String} {kRotr kLe32 kG kRound kPerm kCv : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = compressInPlaceProc needs kCv)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let cvIn : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[0]!)) 8).toArray, by simp [memWords]⟩
              let blk := memBytes s.mem (s.reg (r[1]!)) 64
              let blen := UInt8.ofNat (s.reg (r[2]!))
              let ctr := UInt64.ofNat (s.reg (r[3]!))
              let flg := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[0]!)) 8 =
                (Blake3.first8 (Blake3.BLAKE3_COMPRESS cvIn (Blake3.wordsLE ⟨blk.toArray⟩ 0 16) ctr blen.toUInt32 flg.toUInt32)).toList) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem : (.op .eq (.param 0) (.use kCv (exprCons [.old 0, .param 1, .param 2, .param 3, .param 4]))) ∈ (compressInPlaceProc needs kCv).ensures :=
    List.mem_cons_self
  have htrue := heall _ hmem
  have hblkSame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memBytes s'.mem (s.reg ((argRegs armB)[1]!)) 64 = memBytes s.mem (s.reg ((argRegs armB)[1]!)) 64 := by
    intro armB harmB
    have hcalledB : (compressInPlaceProc needs kCv).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    simp only [memBytes]
    apply List.map_congr_left
    intro i hi
    have hi64 : i < 64 := List.mem_range.mp hi
    have hnotW : ¬ (compressInPlaceProc needs kCv).mayWrite armB n s (s.reg ((argRegs armB)[1]!) + i) := by
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 64) (.unsigned 1) (s.reg ((argRegs armB)[1]!)) 64 rfl (by
          cases armB <;> simp [Procedure.array, compressInPlaceProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi
        · omega
        · simp only [inStack] at hstk; omega
        · simp only [inStack] at hstk; omega
      · simp only [compressInPlaceProc, List.mem_singleton] at hk
        subst hk
        have h1 : (compressInPlaceProc needs kCv).holds armB s 1 (s.reg ((argRegs armB)[1]!) + i) :=
          ⟨s.reg ((argRegs armB)[1]!), 64, by cases armB <;> simp [Procedure.array, compressInPlaceProc, places, argRegs, span, Kind.bytes],
            by omega, by omega⟩
        have hap := hcalledB.apart 0 (by simp [compressInPlaceProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, compressInPlaceProc] at hap
    have hmemEq := hret.2.2.2.2 (s.reg ((argRegs armB)[1]!) + i) (harmB ▸ hnotW)
    rw [hmemEq]
  have hstep : ∀ (r0 r1 r2 r3 r4 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 →
      Ea = { params := [(Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8,
                        (Kind.unsigned 1).inMemory s'.mem (s.reg r1) 64,
                        Val.int (s.reg r2 % 256 : Nat),
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        Val.int (s.reg r4 % 256 : Nat)],
             old := [(Kind.unsigned 4).inMemory s.mem (s.reg r0) 8,
                     (Kind.unsigned 1).inMemory s.mem (s.reg r1) 64,
                     Val.int (s.reg r2 % 256 : Nat),
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     Val.int (s.reg r4 % 256 : Nat)] } →
      memWords s'.mem (s.reg r0) 8 =
        (Blake3.first8 (Blake3.BLAKE3_COMPRESS
          ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
          (Blake3.wordsLE ⟨(memBytes s.mem (s.reg r1) 64).toArray⟩ 0 16)
          (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r2)).toUInt32 (UInt8.ofNat (s.reg r4)).toUInt32)).toList := by
    intro r0 r1 r2 r3 r4 armB harmB hr0 hr1 hr2 hr3 hr4 hEa
    have hblkS : memBytes s'.mem (s.reg r1) 64 = memBytes s.mem (s.reg r1) 64 := by
      rw [← hr1]; exact hblkSame armB harmB
    let cvVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
    have hcvIn : (Kind.unsigned 4).inMemory s.mem (s.reg r0) 8 = valVec cvVec := by
      rw [inMemory_u32]; rfl
    have hcvOut : (Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8 = valWords (memWords s'.mem (s.reg r0) 8) :=
      inMemory_u32 s'.mem (s.reg r0) 8
    have hblkEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r1) 64 = valBytes (memBytes s.mem (s.reg r1) 64) := by
      rw [inMemory_u8, hblkS]
    have hblenEq : Val.int (s.reg r2 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r2)) := by simp [valU8]
    have hctrEq : Val.int (s.reg r3 % 18446744073709551616 : Nat) = Val.int (UInt64.ofNat (s.reg r3)).toNat := by simp
    have hflgEq : Val.int (s.reg r4 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r4)) := by simp [valU8]
    have hspec := compress_cv_has (bs := memBytes s.mem (s.reg r1) 64) hRotr hLe32 hG hRound hPerm hCv
      cvVec (by simp [memBytes]) (UInt8.ofNat (s.reg r2)) (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r4))
      (Has.old (E := Ea) (k := 0) (by rw [hEa]; simp only [List.getElem?_cons_zero, hcvIn]))
      (Has.param (E := Ea) (k := 1) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hblkEq]))
      (Has.param (E := Ea) (k := 2) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hblenEq]))
      (Has.param (E := Ea) (k := 3) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hctrEq]))
      (Has.param (E := Ea) (k := 4) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hflgEq]))
    have hres := (Has.param (E := Ea) (k := 0) (v := valWords (memWords s'.mem (s.reg r0) 8))
      (by rw [hEa]; simp only [List.getElem?_cons_zero, hcvOut])).op (o := .eq) hspec rfl
    have heqBool := Has.unique htrue hres
    injection heqBool with hdec
    have hvalEq : valWords (memWords s'.mem (s.reg r0) 8) =
        valVec (Blake3.first8 (Blake3.BLAKE3_COMPRESS cvVec
          (Blake3.wordsLE ⟨(memBytes s.mem (s.reg r1) 64).toArray⟩ 0 16)
          (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r2)).toUInt32 (UInt8.ofNat (s.reg r4)).toUInt32)) :=
      of_decide_eq_true hdec.symm
    unfold valVec valWords at hvalEq
    injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, compressInPlaceProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 8 false harmB rfl rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, compressInPlaceProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 31 true harmB rfl rfl rfl rfl rfl hafter.symm

/-- **Machine-code soundness for `compress_xof`**:
    any object file accepted by `Accord.verify` for a `compress_xof` contract
    (x86-64 or AArch64) writes the 16 words of `Blake3.BLAKE3_COMPRESS` from
    `Blake3Spec.lean` to `dst` in memory and keeps `cv` and `block` out of the trace. -/
theorem compress_xof_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String} {kRotr kLe32 kG kRound kPerm kXof : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = compressXofProc needs kXof)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hXof : a.definitions[kXof]? = some (compressXofDef kLe32 kRound kPerm)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let cvIn : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[0]!)) 8).toArray, by simp [memWords]⟩
              let blk := memBytes s.mem (s.reg (r[1]!)) 64
              let blen := UInt8.ofNat (s.reg (r[2]!))
              let ctr := UInt64.ofNat (s.reg (r[3]!))
              let flg := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 16 =
                (Blake3.BLAKE3_COMPRESS cvIn (Blake3.wordsLE ⟨blk.toArray⟩ 0 16) ctr blen.toUInt32 flg.toUInt32).toList) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem : (.op .eq (.param 5) (.use kXof (exprCons [.param 0, .param 1, .param 2, .param 3, .param 4]))) ∈ (compressXofProc needs kXof).ensures :=
    List.mem_cons_self
  have htrue := heall _ hmem
  have hnotCh : ∀ (armB : Bool) (idx : Nat) (sz : Nat) (el : Kind),
      (table.rows.any fun r => r.name == "svc0") = armB → idx ≠ 5 →
      (compressXofProc needs kXof).takes[idx]? = some (.list (some sz) el) →
      (compressXofProc needs kXof).array armB s idx = some (s.reg ((argRegs armB)[idx]!), sz * el.bytes) →
      ∀ addr, s.reg ((argRegs armB)[idx]!) ≤ addr → addr < s.reg ((argRegs armB)[idx]!) + sz * el.bytes →
      s'.mem addr = s.mem addr := by
    intro armB idx sz el harmB hne htk harr addr hlo hhi
    have hcalledB : (compressXofProc needs kXof).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hnotW : ¬ (compressXofProc needs kXof).mayWrite armB n s addr := by
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have ha := hcalledB.arrays idx (some sz) el (s.reg ((argRegs armB)[idx]!)) (sz * el.bytes) htk harr
        rcases ha.2.2.2 with h0 | h1 | h2
        · omega
        · simp only [inStack] at hstk; omega
        · simp only [inStack] at hstk; omega
      · simp only [compressXofProc, List.mem_singleton] at hk; subst hk
        have h1 : (compressXofProc needs kXof).holds armB s idx addr := ⟨_, _, harr, hlo, hhi⟩
        have hap := hcalledB.apart 5 (by simp [compressXofProc]) idx hne addr hhold h1
        simp [Procedure.mayShare, compressXofProc] at hap
    exact hret.2.2.2.2 addr (harmB ▸ hnotW)
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      Ea = { params := [(Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8,
                        (Kind.unsigned 1).inMemory s'.mem (s.reg r1) 64,
                        Val.int (s.reg r2 % 256 : Nat),
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        Val.int (s.reg r4 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r5) 16],
             old := [(Kind.unsigned 4).inMemory s.mem (s.reg r0) 8,
                     (Kind.unsigned 1).inMemory s.mem (s.reg r1) 64,
                     Val.int (s.reg r2 % 256 : Nat),
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     Val.int (s.reg r4 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r5) 16] } →
      memWords s'.mem (s.reg r5) 16 =
        (Blake3.BLAKE3_COMPRESS
          ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
          (Blake3.wordsLE ⟨(memBytes s.mem (s.reg r1) 64).toArray⟩ 0 16)
          (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r2)).toUInt32 (UInt8.ofNat (s.reg r4)).toUInt32).toList := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hEa
    have hcvSame : ∀ addr, s.reg r0 ≤ addr → addr < s.reg r0 + 32 → s'.mem addr = s.mem addr := fun addr hlo hhi =>
      hnotCh armB 0 8 (.unsigned 4) harmB (by decide) rfl
        (by cases armB <;> simp [Procedure.array, compressXofProc, places, argRegs, span, Kind.bytes])
        addr (by rw [hr0]; exact hlo) (by rw [hr0]; simpa [Kind.bytes] using hhi)
    have hloadSame : ∀ (base : Nat) (k : Nat), (∀ addr, base ≤ addr → addr < base + k → s'.mem addr = s.mem addr) →
        Ode.load s'.mem base k = Ode.load s.mem base k := by
      intro base k; induction k generalizing base with
      | zero => intro _; rfl
      | succ k ih =>
        intro hm; simp only [Ode.load]
        rw [hm base (Nat.le_refl _) (by omega), ih (base + 1) (fun a h1 h2 => hm a (by omega) (by omega))]
    have hcvS : memWords s'.mem (s.reg r0) 8 = memWords s.mem (s.reg r0) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 := List.mem_range.mp hi
      rw [hloadSame (s.reg r0 + i * 4) 4 (fun a h1 h2 => hcvSame a (by omega) (by omega))]
    have hblkS : memBytes s'.mem (s.reg r1) 64 = memBytes s.mem (s.reg r1) 64 := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      have hi64 := List.mem_range.mp hi
      rw [hnotCh armB 1 64 (.unsigned 1) harmB (by decide) rfl
        (by cases armB <;> simp [Procedure.array, compressXofProc, places, argRegs, span, Kind.bytes])
        (s.reg r1 + i) (by rw [hr1]; omega) (by rw [hr1]; simp [Kind.bytes]; omega)]
    let cvVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
    have hcvIn : (Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8 = valVec cvVec := by
      rw [inMemory_u32, hcvS]; rfl
    have hdstOut : (Kind.unsigned 4).inMemory s'.mem (s.reg r5) 16 = valWords (memWords s'.mem (s.reg r5) 16) :=
      inMemory_u32 s'.mem (s.reg r5) 16
    have hblkEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r1) 64 = valBytes (memBytes s.mem (s.reg r1) 64) := by
      rw [inMemory_u8, hblkS]
    have hblenEq : Val.int (s.reg r2 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r2)) := by simp [valU8]
    have hctrEq : Val.int (s.reg r3 % 18446744073709551616 : Nat) = Val.int (UInt64.ofNat (s.reg r3)).toNat := by simp
    have hflgEq : Val.int (s.reg r4 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r4)) := by simp [valU8]
    have hspec := compress_xof_has (bs := memBytes s.mem (s.reg r1) 64) hRotr hLe32 hG hRound hPerm hXof
      cvVec (by simp [memBytes]) (UInt8.ofNat (s.reg r2)) (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r4))
      (Has.param (E := Ea) (k := 0) (by rw [hEa]; simp only [List.getElem?_cons_zero, hcvIn]))
      (Has.param (E := Ea) (k := 1) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hblkEq]))
      (Has.param (E := Ea) (k := 2) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hblenEq]))
      (Has.param (E := Ea) (k := 3) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hctrEq]))
      (Has.param (E := Ea) (k := 4) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hflgEq]))
    have hres := (Has.param (E := Ea) (k := 5) (v := valWords (memWords s'.mem (s.reg r5) 16))
      (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstOut])).op (o := .eq) hspec rfl
    have heqBool := Has.unique htrue hres
    injection heqBool with hdec
    have hvalEq : valWords (memWords s'.mem (s.reg r5) 16) =
        valVec (Blake3.BLAKE3_COMPRESS cvVec
          (Blake3.wordsLE ⟨(memBytes s.mem (s.reg r1) 64).toArray⟩ 0 16)
          (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r2)).toUInt32 (UInt8.ofNat (s.reg r4)).toUInt32) :=
      of_decide_eq_true hdec.symm
    unfold valVec valWords at hvalEq
    injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, compressXofProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, compressXofProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl hafter.symm

/-- **Machine-code soundness for `compress_blocks`**:
    any object file accepted by `Accord.verify` for a `compress_blocks` contract
    (x86-64 or AArch64) chains `len(src) / 64` consecutive 64-byte blocks of `src`
    into `cv` using `Blake3.first8 (Blake3.BLAKE3_COMPRESS ...)` from `Blake3Spec.lean`. -/
theorem compress_blocks_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {stack : Nat} {needs : List String} {kRotr kLe32 kG kRound kPerm kCv kChain : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = compressBlocksProc stack needs kChain)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hChain : a.definitions[kChain]? = some (chainChunkDef kCv kChain)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let cvIn : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[0]!)) 8).toArray, by simp [memWords]⟩
              let src := memBytes s.mem (s.reg (r[1]!)) (s.reg (r[2]!))
              let ctr := UInt64.ofNat (s.reg (r[3]!))
              let f0 := UInt8.ofNat (s.reg (r[4]!))
              let f1 := UInt8.ofNat (s.reg (r[5]!))
              memWords s'.mem (s.reg (r[0]!)) 8 =
                (chainSpec cvIn src (s.reg (r[2]!) / 64) ctr f0 f1).toList) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem : (.op .eq (.param 0) (.use kChain (exprCons [.old 0, .param 1, .op .div (.len (.param 1)) (.num 64), .param 2, .param 3, .param 4]))) ∈ (compressBlocksProc stack needs kChain).ensures :=
    List.mem_cons_self
  have htrue := heall _ hmem
  have hsrcSame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memBytes s'.mem (s.reg ((argRegs armB)[1]!)) (s.reg ((argRegs armB)[2]!)) =
      memBytes s.mem (s.reg ((argRegs armB)[1]!)) (s.reg ((argRegs armB)[2]!)) := by
    intro armB harmB
    have hcalledB : (compressBlocksProc stack needs kChain).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    simp only [memBytes]
    apply List.map_congr_left
    intro i hi
    have hiLen : i < s.reg ((argRegs armB)[2]!) := List.mem_range.mp hi
    have hnotW : ¬ (compressBlocksProc stack needs kChain).mayWrite armB n s (s.reg ((argRegs armB)[1]!) + i) := by
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 none (.unsigned 1) (s.reg ((argRegs armB)[1]!)) (s.reg ((argRegs armB)[2]!)) rfl (by
          cases armB <;> simp [Procedure.array, compressBlocksProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi
        · omega
        · simp only [inStack] at hstk; omega
        · simp only [inStack] at hstk; omega
      · simp only [compressBlocksProc, List.mem_singleton] at hk; subst hk
        have h1 : (compressBlocksProc stack needs kChain).holds armB s 1 (s.reg ((argRegs armB)[1]!) + i) :=
          ⟨s.reg ((argRegs armB)[1]!), s.reg ((argRegs armB)[2]!), by
            cases armB <;> simp [Procedure.array, compressBlocksProc, places, argRegs, span, Kind.bytes],
            by omega, by omega⟩
        have hap := hcalledB.apart 0 (by simp [compressBlocksProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, compressBlocksProc] at hap
    rw [hret.2.2.2.2 (s.reg ((argRegs armB)[1]!) + i) (harmB ▸ hnotW)]
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      Ea = { params := [(Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8,
                        (Kind.unsigned 1).inMemory s'.mem (s.reg r1) (s.reg r2),
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        Val.int (s.reg r4 % 256 : Nat),
                        Val.int (s.reg r5 % 256 : Nat)],
             old := [(Kind.unsigned 4).inMemory s.mem (s.reg r0) 8,
                     (Kind.unsigned 1).inMemory s.mem (s.reg r1) (s.reg r2),
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     Val.int (s.reg r4 % 256 : Nat),
                     Val.int (s.reg r5 % 256 : Nat)] } →
      memWords s'.mem (s.reg r0) 8 =
        (chainSpec ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
          (memBytes s.mem (s.reg r1) (s.reg r2)) (s.reg r2 / 64)
          (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r4)) (UInt8.ofNat (s.reg r5))).toList := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hEa
    have hsrcS : memBytes s'.mem (s.reg r1) (s.reg r2) = memBytes s.mem (s.reg r1) (s.reg r2) := by
      rw [← hr1, ← hr2]; exact hsrcSame armB harmB
    let cvVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
    let srcL : List UInt8 := memBytes s.mem (s.reg r1) (s.reg r2)
    have hcvIn : (Kind.unsigned 4).inMemory s.mem (s.reg r0) 8 = valVec cvVec := by
      rw [inMemory_u32]; rfl
    have hcvOut : (Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8 = valWords (memWords s'.mem (s.reg r0) 8) :=
      inMemory_u32 s'.mem (s.reg r0) 8
    have hsrcEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r1) (s.reg r2) = valBytes srcL := by
      rw [inMemory_u8, hsrcS]
    have hctrEq : Val.int (s.reg r3 % 18446744073709551616 : Nat) = Val.int (UInt64.ofNat (s.reg r3)).toNat := by simp
    have hf0Eq : Val.int (s.reg r4 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r4)) := by simp [valU8]
    have hf1Eq : Val.int (s.reg r5 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r5)) := by simp [valU8]
    have hsrcP : Has a.definitions Ea (.param 1) (valBytes srcL) :=
      Has.param (E := Ea) (k := 1) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hsrcEq])
    have hlenP : Has a.definitions Ea (.len (.param 1)) (.int (s.reg r2)) := by
      simpa [valBytes, srcL, memBytes] using hsrcP.len
    have hdivP : Has a.definitions Ea (.op .div (.len (.param 1)) (.num 64)) (.int (s.reg r2 / 64 : Nat)) := by
      refine hlenP.op (Has.num 64) ?_
      simp only [Op.apply]
      rw [ite_eq_left (by decide : (0 : Int) < (64 : Nat)), fdiv_nat]
    have hfit : 64 * (s.reg r2 / 64) ≤ srcL.length := by
      simp only [srcL, memBytes, List.length_map, List.length_range]; omega
    have hspec := chain_chunk_has hRotr hLe32 hG hRound hPerm hCv hChain
      cvVec srcL (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r4)) (UInt8.ofNat (s.reg r5))
      (s.reg r2 / 64) hfit
      (Has.old (E := Ea) (k := 0) (by rw [hEa]; simp only [List.getElem?_cons_zero, hcvIn]))
      hsrcP hdivP
      (Has.param (E := Ea) (k := 2) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hctrEq]))
      (Has.param (E := Ea) (k := 3) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hf0Eq]))
      (Has.param (E := Ea) (k := 4) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hf1Eq]))
    have hres := (Has.param (E := Ea) (k := 0) (v := valWords (memWords s'.mem (s.reg r0) 8))
      (by rw [hEa]; simp only [List.getElem?_cons_zero, hcvOut])).op (o := .eq) hspec rfl
    have heqBool := Has.unique htrue hres
    injection heqBool with hdec
    have hvalEq : valWords (memWords s'.mem (s.reg r0) 8) =
        valVec (chainSpec cvVec srcL (s.reg r2 / 64) (UInt64.ofNat (s.reg r3)) (UInt8.ofNat (s.reg r4)) (UInt8.ofNat (s.reg r5))) :=
      of_decide_eq_true hdec.symm
    unfold valVec valWords at hvalEq
    injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, compressBlocksProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, compressBlocksProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl hafter.symm

/-! ## Multi-lane SIMD and XOF-many specifications & soundness theorems

Proves that `xof_many` (dynamic-output XOF), `hash_parents` (4-way NEON and 16-way AVX-512),
and `hash_chunks` (4-way NEON and 16-way AVX-512 transposed loop `chunks4_out` / `chunks16_out`)
all evaluate to exact `Blake3.BLAKE3_COMPRESS` / `Blake3.first8` from `Blake3Spec.lean`. -/

private theorem mapM_id_some {α : Type} : ∀ (xs : List α), (xs.map (some ·)).mapM id = some xs
  | [] => rfl
  | x :: xs => by simp [mapM_id_some xs]

private theorem has_through_list_aux {defs : List Definition} {E : Env} {body : Expr} {f : Val → Val} :
    ∀ (xs : List Val), (∀ x ∈ xs, Has defs { E with vars := E.vars ++ [x] } body (f x)) →
      ∃ F, ∀ x ∈ xs, eval defs F { E with vars := E.vars ++ [x] } body = some (f x)
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | x :: xs, hall => by
    obtain ⟨fx, hfx⟩ := hall x List.mem_cons_self
    obtain ⟨Fxs, hFxs⟩ := has_through_list_aux xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    refine ⟨max fx Fxs, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact eval_mono (Nat.le_max_left _ _) hfx
    · exact eval_mono (Nat.le_max_right _ _) (hFxs y hy')

theorem Has.through_list {defs : List Definition} {E : Env} {l body : Expr} {xs : List Val} {f : Val → Val}
    (hl : Has defs E l (.list xs))
    (hbody : ∀ x ∈ xs, Has defs { E with vars := E.vars ++ [x] } body (f x)) :
    Has defs E (.through .list l body) (.list (xs.map f)) := by
  obtain ⟨fl, hfl⟩ := hl
  obtain ⟨fb, hfb⟩ := has_through_list_aux xs hbody
  refine ⟨max fl fb + 1, ?_⟩
  simp only [eval, eval_mono (Nat.le_max_left _ _) hfl, Through.apply]
  have hmap : xs.map (fun v => eval defs (max fl fb) { E with vars := E.vars ++ [v] } body) =
      (xs.map f).map some := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    exact eval_mono (Nat.le_max_right _ _) (hfb x hx)
  rw [hmap, mapM_id_some]
  rfl

theorem Has.var {defs : List Definition} {E : Env} {k : Nat} {v : Val}
    (h : E.vars[k]? = some v) : Has defs E (.var k) v :=
  ⟨1, by simp [eval, h]⟩

theorem Has.range_zero {defs : List Definition} {E : Env} {n : Nat} {en : Expr}
    (hn : Has defs E en (.int n)) :
    Has defs E (.op .range (.num 0) en) (.list ((List.range n).map fun (k : Nat) => .int k)) := by
  refine (Has.num 0).op hn ?_
  simp [Op.apply]

/-- Full 16-block (1024-byte) BLAKE3 chunk chaining in `Blake3Spec.lean`:
    block 0 adds `CHUNK_START` (`flags ||| 1`), blocks 1..14 use `flags`,
    block 15 adds `CHUNK_END` (`flags ||| 2`). -/
def chunkSpec (key : Vector UInt32 8) (chunk : List UInt8) (ctr : UInt64) (flags : UInt8) : Vector UInt32 8 :=
  let c0 := Blake3.first8 (Blake3.BLAKE3_COMPRESS key
    (Blake3.wordsLE ⟨(chunk.take 64).toArray⟩ 0 16) ctr 64 (flags ||| 1).toUInt32)
  let c15 := chainSpec c0 (chunk.drop 64) 14 ctr flags flags
  Blake3.first8 (Blake3.BLAKE3_COMPRESS c15
    (Blake3.wordsLE ⟨((chunk.drop 960).take 64).toArray⟩ 0 16) ctr 64 (flags ||| 2).toUInt32)

/-- Broadcast `key : [8]u32` across `w` transposed lanes (`8 * w` words: `[key[0], ..., key[0], key[1], ...]`). -/
def bcastDef (w : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4)]
  body := .list (exprCons ((List.range 8).flatMap fun i => List.replicate w (.index (.param 0) (.num i))))

/-- One transposed SIMD step across `w` lanes (`w = 4` NEON or `w = 16` AVX-512). -/
def stepTDef (w : Nat) (kCv : Nat) : Definition where
  params := [.list (some (8 * w)) (.unsigned 4), .list (some (1024 * (w - 1) + 64)) (.unsigned 1), .unsigned 8, .unsigned 1]
  body := .through .list (.op .range (.num 0) (.num (8 * w)))
    (.index (.use kCv (exprCons [
      .list (exprCons [
        .index (.param 0) (.op .mod (.var 0) (.num w)),
        .index (.param 0) (.op .add (.num w) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (2 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (3 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (4 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (5 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (6 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (7 * w)) (.op .mod (.var 0) (.num w)))
      ]),
      .index (.param 1) (.op .range
        (.op .mul (.num 1024) (.op .mod (.var 0) (.num w)))
        (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64))),
      .num 64,
      .op .mod (.op .add (.param 2) (.op .mod (.var 0) (.num w))) (.op .pow (.num 2) (.num 64)),
      .param 3
    ])) (.op .div (.var 0) (.num w)))

/-- Recursive middle-blocks chaining (`b = 0..14`) in transposed `w`-lane layout. -/
def chainMidDef (w : Nat) (kStep kChain : Nat) (withReq : Bool := true) : Definition where
  params := [.list (some (8 * w)) (.unsigned 4), .list (some (1024 * w)) (.unsigned 1), .int, .unsigned 8, .unsigned 1]
  requires := if withReq then [.op .le (.op .mul (.num 64) (.param 2)) (.num 896), .op .le (.num 0) (.param 2)] else []
  body := .ite (.op .eq (.param 2) (.num 0)) (.param 0)
    (.use kStep (exprCons [
      .use kChain (exprCons [.param 0, .param 1, .op .sub (.param 2) (.num 1), .param 3, .param 4]),
      .index (.param 1) (.op .range
        (.op .mul (.num 64) (.param 2))
        (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64)))),
      .param 3,
      .param 4
    ]))

/-- Final lane-order output of `w` full 1 KiB chunks (`chunks4_out` / `chunks8_out` / `chunks16_out` / `chunks32_out`).
    When `rev := false`: `swap := false` puts `[t0, t, t1]`; `swap := true` puts `[t0, t1, t]`.
    When `rev := true`: puts `[t1, t, t0]`. -/
def chunksOutDef (w : Nat) (swap : Bool) (kBcast kStep kChain : Nat) (rev : Bool := false) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some (1024 * w)) (.unsigned 1), .unsigned 8, .unsigned 1]
  names :=
    let e0 := .use kStep (exprCons [
      .use kBcast (exprCons [.param 0]),
      .index (.param 1) (.op .range (.num 0) (.num (1024 * (w - 1) + 64))),
      .param 2,
      .op .bitor (.param 3) (.num 1)
    ])
    let eChain := .use kChain (exprCons [.here (if rev then 2 else 0), .param 1, .num 14, .param 2, .param 3])
    let eLast := .use kStep (exprCons [
      .here (if rev then 1 else if swap then 2 else 1),
      .index (.param 1) (.op .range (.num 960) (.num (1024 * w))),
      .param 2,
      .op .bitor (.param 3) (.num 2)
    ])
    if rev then [eLast, eChain, e0] else if swap then [e0, eLast, eChain] else [e0, eChain, eLast]
  body := .through .list (.op .range (.num 0) (.num (8 * w)))
    (.index (.here (if rev then 0 else if swap then 1 else 2))
      (.op .add (.op .mul (.num w) (.op .mod (.var 0) (.num 8))) (.op .div (.var 0) (.num 8))))

/-- Canonical contract of `hash_W_parents` (`w = 4` NEON or `w = 16` AVX-512). -/
def hashParentsProc (w stack : Nat) (needs : List String) (kCv : Nat) : Procedure where
  takes := [.list (some (64 * w)) (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 1, .list (some (8 * w)) (.unsigned 4)]
  mayChange := [3]
  mayReveal := some [.param 2]
  stack := stackExpr stack
  needs := needs
  ensures := [.op .eq (.param 3) (.through .list (.op .range (.num 0) (.num (8 * w)))
    (.index (.use kCv (exprCons [
      .param 1,
      .index (.param 0) (.op .range
        (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
        (.op .mul (.num 64) (.op .add (.op .div (.var 0) (.num 8)) (.num 1)))),
      .num 64, .num 0, .param 2
    ])) (.op .mod (.var 0) (.num 8))))]

/-- Canonical contract of `hash_W_chunks` (`w = 4` NEON or `w = 16` AVX-512).
    `reqDirect := false` writes `start_ctr + (8 * w) div 8 < 2**64`; `reqDirect := true` writes `start_ctr + w < 2**64`. -/
def hashChunksProc (w stack : Nat) (needs : List String) (kOut : Nat) (reqDirect : Bool := false) : Procedure where
  takes := [.list (some (1024 * w)) (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 8, .unsigned 1, .list (some (8 * w)) (.unsigned 4)]
  requires := [.op .lt (.op .add (.param 2) (if reqDirect then .num w else .op .div (.num (8 * w)) (.num 8))) (.op .pow (.num 2) (.num 64))]
  mayChange := [4]
  mayReveal := some [.param 2, .param 3]
  stack := stackExpr stack
  needs := needs
  ensures := [.op .eq (.param 4) (.use kOut (exprCons [.param 1, .param 0, .param 2, .param 3]))]

/-- Canonical contract of `xof_many_avx512` (packed `len_flags` SysV 6-register ABI). -/
def xofManyAvx512Proc (stack : Nat) (needs : List String) (kXof : Nat) : Procedure where
  takes := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 8, .unsigned 8, .list none (.unsigned 4)]
  requires := [
    .op .eq (.op .mod (.len (.param 4)) (.num 16)) (.num 0),
    .op .lt (.op .add (.param 3) (.op .div (.len (.param 4)) (.num 16))) (.op .pow (.num 2) (.num 64))
  ]
  mayChange := [4]
  mayReveal := some [.len (.param 4), .param 2, .param 3]
  stack := stackExpr stack
  needs := needs
  ensures := [.op .eq (.param 4) (.through .list (.op .range (.num 0) (.len (.param 4)))
    (.index (.use kXof (exprCons [
      .param 0, .param 1,
      .op .mod (.param 2) (.num 256),
      .op .add (.param 3) (.op .div (.var 0) (.num 16)),
      .op .mod (.op .div (.param 2) (.num 256)) (.num 256)
    ])) (.op .mod (.var 0) (.num 16))))]

/-- Canonical contract of `xof_many_neon` (AArch64 7-register ABI). -/
def xofManyNeonProc (stack : Nat) (needs : List String) (kXof : Nat) : Procedure where
  takes := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 1, .unsigned 8, .unsigned 1, .list none (.unsigned 4)]
  requires := [
    .op .eq (.op .mod (.len (.param 5)) (.num 16)) (.num 0),
    .op .lt (.op .add (.param 3) (.op .div (.len (.param 5)) (.num 16))) (.op .pow (.num 2) (.num 64))
  ]
  mayChange := [5]
  mayReveal := some [.len (.param 5), .param 2, .param 3, .param 4]
  stack := stackExpr stack
  needs := needs
  ensures := [.op .eq (.param 5) (.through .list (.op .range (.num 0) (.len (.param 5)))
    (.index (.use kXof (exprCons [
      .param 0, .param 1, .param 2,
      .op .add (.param 3) (.op .div (.var 0) (.num 16)),
      .param 4
    ])) (.op .mod (.var 0) (.num 16))))]

/-- Transpose `w` lane CVs `(j : Nat) → Vector UInt32 8` into a flat `8 * w` word list `t[w * i + j] = (lanes j)[i]`. -/
def transposedLanes (w : Nat) (lanes : Nat → Vector UInt32 8) : List UInt32 :=
  (List.range (8 * w)).map fun k => (lanes (k % w))[k / w]!

private theorem transposedLanes_len (w : Nat) (lanes : Nat → Vector UInt32 8) :
    (transposedLanes w lanes).length = 8 * w := by
  simp [transposedLanes]

theorem valWords_getElem? (ws : List UInt32) (i : Nat) (hi : i < ws.length) :
    (ws.map valU32)[i]? = some (valU32 ws[i]) := by
  simp [List.getElem?_map, List.getElem?_eq_getElem hi]

private theorem sum_map_const (n c : Nat) : (List.map (fun _ => c) (List.range n)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.add_mul]

private theorem bcast_items_has {defs : List Definition} {E : Env} (w : Nat) (key : Vector UInt32 8)
    (hkey : Has defs E (.param 0) (valVec key)) :
    Has defs E (exprCons ((List.range 8).flatMap fun i => List.replicate w (.index (.param 0) (.num i))))
      (valWords (transposedLanes w (fun _ => key))) := by
  have hgo : ∀ (n : Nat) (l : List (Nat × Nat)),
      (∀ p ∈ l, p.1 < 8) →
      Has defs E (exprCons (l.map fun p => .index (.param 0) (.num p.1)))
        (.list (l.map fun p => valU32 key[p.1]!)) := by
    intro _ l
    induction l with
    | nil => intro _; exact Has.nil
    | cons p ps ih =>
      intro hlt
      have hp : p.1 < 8 := hlt p List.mem_cons_self
      have h1 : Has defs E (.index (.param 0) (.num p.1)) (valU32 key[p.1]!) := by
        refine hkey.index (Has.num p.1) ?_
        have hElem := elem_vec key ⟨p.1, hp⟩
        simpa [getElem!_pos key p.1 hp] using hElem
      exact h1.cons (ih fun q hq => hlt q (List.mem_cons_of_mem p hq))
  let pairs : List (Nat × Nat) := (List.range 8).flatMap fun i => (List.range w).map fun j => (i, j)
  have hmap1 : pairs.map (fun p => Expr.index (.param 0) (.num p.1)) =
      (List.range 8).flatMap fun i => List.replicate w (.index (.param 0) (.num i)) := by
    simp only [pairs, List.map_flatMap, List.map_map, Function.comp_def, List.map_const', List.length_range]
  have hmap2 : pairs.map (fun p => valU32 key[p.1]!) =
      (transposedLanes w (fun _ => key)).map valU32 := by
    cases w with
    | zero => simp [pairs, transposedLanes]
    | succ w' =>
      have hwpos : 0 < w' + 1 := Nat.succ_pos w'
      have hlenP : ∀ m, ((List.range m).flatMap fun i => (List.range (w' + 1)).map fun j => (i, j)).length = m * (w' + 1) := by
        intro m; simp [List.length_flatMap, sum_map_const]
      apply List.ext_getElem
      · simp [pairs, transposedLanes, hlenP 8]
      · intro idx h1 h2
        simp only [transposedLanes, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range]
        have hlen : idx < 8 * (w' + 1) := by simpa [transposedLanes] using h2
        have hpair : pairs[idx]'(by simpa using h1) = (idx / (w' + 1), idx % (w' + 1)) := by
          have : ∀ (m : Nat) (k : Nat) (hk : k < m * (w' + 1)),
              ((List.range m).flatMap fun i => (List.range (w' + 1)).map fun j => (i, j))[k]'(by
                rw [hlenP m]; exact hk) = (k / (w' + 1), k % (w' + 1)) := by
            intro m
            induction m with
            | zero => intro k hk; omega
            | succ m ih =>
              intro k hk
              have hr : List.flatMap (fun i => List.map (fun j => (i, j)) (List.range (w' + 1))) (List.range (m + 1)) =
                  List.flatMap (fun i => List.map (fun j => (i, j)) (List.range (w' + 1))) (List.range m) ++
                  List.map (fun j => (m, j)) (List.range (w' + 1)) := by
                rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton]
              simp only [hr]
              by_cases hlt : k < m * (w' + 1)
              · rw [List.getElem_append_left (by rw [hlenP m]; exact hlt)]
                exact ih k hlt
              · rw [List.getElem_append_right (by rw [hlenP m]; omega)]
                simp only [List.getElem_map, List.getElem_range]
                have h1' : m * (w' + 1) ≤ k := Nat.le_of_not_lt hlt
                have hq : k / (w' + 1) = m := Nat.div_eq_of_lt_le h1' hk
                have hrem : k % (w' + 1) = k - m * (w' + 1) := by
                  have hdm := Nat.div_add_mod k (w' + 1)
                  rw [hq, Nat.mul_comm] at hdm; omega
                rw [hlenP m, hq, hrem]
          exact this 8 idx hlen
        simp only [hpair]
  have hres := hgo 8 pairs (by
    intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨i, hi, j, _, rfl⟩
    exact hi)
  rw [hmap1, hmap2] at hres
  exact hres

/-- Any definition at `kBcast` that broadcasts an 8-word key into transposed `w`-lane layout
    (both the explicit list literal `bcastDef` and comprehension `bcastListDef`). -/
def BcastOk (defs : List Definition) (w kBcast : Nat) : Prop :=
  ∀ {E : Env} (key : Vector UInt32 8) {eKey : Expr},
    Has defs E eKey (valVec key) →
    Has defs E (.use kBcast (exprCons [eKey])) (valWords (transposedLanes w (fun _ => key)))

theorem bcast_has {defs : List Definition} {E : Env} {kBcast w : Nat}
    (hBcast : defs[kBcast]? = some (bcastDef w))
    (key : Vector UInt32 8) {eKey : Expr} (hKey : Has defs E eKey (valVec key)) :
    Has defs E (.use kBcast (exprCons [eKey])) (valWords (transposedLanes w (fun _ => key))) := by
  have hargs : Has defs E (exprCons [eKey]) (.list [valVec key]) := hKey.cons Has.nil
  refine Has.use hBcast hargs rfl ?_ (by intro r hr; simp [bcastDef] at hr) ?_
  · intro p hp
    simp only [bcastDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact has_vec key
  · exact Has.list (bcast_items_has w key (Has.param (by simp)))

theorem bcast_ok {defs : List Definition} {kBcast w : Nat}
    (hBcast : defs[kBcast]? = some (bcastDef w)) : BcastOk defs w kBcast := by
  intro E key eKey hKey; exact bcast_has hBcast key hKey

theorem stepT_has_ok {defs : List Definition} {E : Env} {w kCv kStep : Nat}
    (hw : 0 < w) (hCv : CompressCvOk defs kCv)
    (hStep : defs[kStep]? = some (stepTDef w kCv))
    (lanes : Nat → Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * (w - 1) + 64)
    (ctr : UInt64) (flg : UInt8)
    {eCv eSrc eCtr eFlg : Expr}
    (hCvIn : Has defs E eCv (valWords (transposedLanes w lanes)))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kStep (exprCons [eCv, eSrc, eCtr, eFlg]))
      (valWords (transposedLanes w fun j =>
        Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
          (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
          (ctr + UInt64.ofNat j) 64 flg.toUInt32))) := by
  have hargs : Has defs E (exprCons [eCv, eSrc, eCtr, eFlg])
      (.list [valWords (transposedLanes w lanes), valBytes src, .int ctr.toNat, valU8 flg]) :=
    hCvIn.cons (hSrcIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil)))
  refine Has.use hStep hargs rfl ?_ (by intro r hr; simp [stepTDef] at hr) ?_
  · intro p hp
    simp only [stepTDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_words_fixed (transposedLanes_len w lanes)
    · exact has_bytes_fixed hsrcLen
    · exact has_u64 ctr
    · exact has_u8 flg
  · let E' : Env := { params := [valWords (transposedLanes w lanes), valBytes src, .int ctr.toNat, valU8 flg], names := [] }
    have hrange := Has.range_zero (defs := defs) (E := E') (Has.num (8 * w))
    have hthrough : Has defs E' (stepTDef w kCv).body
        (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k =>
            let j := k.toNat % w
            let i := k.toNat / w
            valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
              (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
              (ctr + UInt64.ofNat j) 64 flg.toUInt32))[i]!
          | _ => .int 0)) := by
      refine Has.through_list hrange ?_
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩
      let Ek : Env := { E' with vars := E'.vars ++ [.int k] }
      have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E'])
      have hmod : Has defs Ek (.op .mod (.var 0) (.num w)) (.int (k % w : Nat)) := by
        refine hvar.op (Has.num w) ?_; simp only [Op.apply, show (0 : Int) < (w : Nat) by omega, ite_true, fmod_nat]
      have hdiv : Has defs Ek (.op .div (.var 0) (.num w)) (.int (k / w : Nat)) := by
        refine hvar.op (Has.num w) ?_; simp only [Op.apply, show (0 : Int) < (w : Nat) by omega, ite_true, fdiv_nat]
      let j := k % w
      have hj : j < w := Nat.mod_lt k hw
      have hi : k / w < 8 := Nat.div_lt_of_lt_mul (by omega)
      have hcvP : Has defs Ek (.param 0) (valWords (transposedLanes w lanes)) := Has.param (by simp [Ek, E'])
      have hlaneIdx : ∀ (row : Nat) (hrow : row < 8),
          Has defs Ek (.index (.param 0) (if row = 0 then .op .mod (.var 0) (.num w) else .op .add (.num (row * w)) (.op .mod (.var 0) (.num w))))
            (valU32 (lanes j)[row]!) := by
        intro row hrow
        have hidxExpr : Has defs Ek (if row = 0 then .op .mod (.var 0) (.num w) else .op .add (.num (row * w)) (.op .mod (.var 0) (.num w)))
            (.int (row * w + j : Nat)) := by
          by_cases h0 : row = 0
          · subst h0; simp only [ite_true, Nat.zero_mul, Nat.zero_add]; exact hmod
          · simp only [h0, ite_false]
            exact (Has.num (row * w)).op hmod (by simp only [Op.apply]; norm_cast)
        refine hcvP.index hidxExpr ?_
        simp only [element, show (0 : Int) ≤ (row * w + j : Nat) by omega, ite_true, Int.toNat_natCast]
        have hlt : row * w + j < (transposedLanes w lanes).length := by
          rw [transposedLanes_len]
          have h1 : row * w + j < (row + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (row + 1) * w ≤ 8 * w := Nat.mul_le_mul_right w (by omega)
          omega
        rw [valWords_getElem? _ _ hlt]
        simp only [transposedLanes, List.getElem_map, List.getElem_range]
        have hrm : (row * w + j) % w = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hrd : (row * w + j) / w = row := by
          rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
        rw [hrm, hrd]
      have hcvList : Has defs Ek (.list (exprCons [
          .index (.param 0) (.op .mod (.var 0) (.num w)),
          .index (.param 0) (.op .add (.num w) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (2 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (3 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (4 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (5 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (6 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (7 * w)) (.op .mod (.var 0) (.num w)))
        ])) (valVec (lanes j)) := by
        have h0 := hlaneIdx 0 (by omega)
        have h1 := hlaneIdx 1 (by omega)
        have h2 := hlaneIdx 2 (by omega)
        have h3 := hlaneIdx 3 (by omega)
        have h4 := hlaneIdx 4 (by omega)
        have h5 := hlaneIdx 5 (by omega)
        have h6 := hlaneIdx 6 (by omega)
        have h7 := hlaneIdx 7 (by omega)
        simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
          show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide,
          show (6 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 0 by decide, ite_false, Nat.one_mul] at h0 h1 h2 h3 h4 h5 h6 h7
        have hall := Has.list (h0.cons (h1.cons (h2.cons (h3.cons (h4.cons (h5.cons (h6.cons (h7.cons Has.nil))))))))
        have hvec8 : (lanes j).toList = [(lanes j)[0]!, (lanes j)[1]!, (lanes j)[2]!, (lanes j)[3]!,
            (lanes j)[4]!, (lanes j)[5]!, (lanes j)[6]!, (lanes j)[7]!] := by
          apply List.ext_getElem
          · simp
          · intro t ht _
            have ht8 : t < 8 := by simpa using ht
            match t, ht8 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
        have hveq : valVec (lanes j) = Val.list [valU32 (lanes j)[0]!, valU32 (lanes j)[1]!, valU32 (lanes j)[2]!, valU32 (lanes j)[3]!,
            valU32 (lanes j)[4]!, valU32 (lanes j)[5]!, valU32 (lanes j)[6]!, valU32 (lanes j)[7]!] := by
          simp [valVec, valWords, hvec8]
        rw [hveq]; exact hall
      have hsrcP : Has defs Ek (.param 1) (valBytes src) := Has.param (by simp [Ek, E'])
      have hlo : Has defs Ek (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.int (1024 * j : Nat)) :=
        (Has.num 1024).op hmod (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs Ek (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64))
          (.int (1024 * j + 64 : Nat)) :=
        hlo.op (Has.num 64) (by simp only [Op.apply]; norm_cast)
      have hblkFit : 1024 * j + 64 ≤ src.length := by
        rw [hsrcLen]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 1024 (by omega)) 64
      have hblk : Has defs Ek (.index (.param 1) (.op .range
          (.op .mul (.num 1024) (.op .mod (.var 0) (.num w)))
          (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64))))
          (valBytes ((src.drop (1024 * j)).take 64)) := by
        have hrng : Has defs Ek (.op .range (.op .mul (.num 1024) (.op .mod (.var 0) (.num w)))
            (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64)))
            (.list ((List.range ((1024 * j + 64) - 1024 * j)).map fun (t : Nat) => .int ((1024 * j : Nat) + t))) := by
          refine hlo.op hhi ?_
          simp only [Op.apply]
          have : ((1024 * j + 64 : Nat) : Int) - ((1024 * j : Nat) : Int) = ((1024 * j + 64 - 1024 * j : Nat) : Int) := by omega
          rw [this, Int.toNat_natCast]
        have hsub : (1024 * j + 64) - 1024 * j = 64 := by omega
        have hres := hsrcP.index hrng (slice_bytes (by omega) hblkFit)
        rwa [hsub] at hres
      have hctrP : Has defs Ek (.param 2) (.int ctr.toNat) := Has.param (by simp [Ek, E'])
      have hflgP : Has defs Ek (.param 3) (valU8 flg) := Has.param (by simp [Ek, E'])
      have hctrMod : Has defs Ek (.op .mod (.op .add (.param 2) (.op .mod (.var 0) (.num w))) (.op .pow (.num 2) (.num 64)))
          (.int (ctr + UInt64.ofNat j).toNat) := by
        have hadd : Has defs Ek (.op .add (.param 2) (.op .mod (.var 0) (.num w))) (.int (ctr.toNat + j : Nat)) :=
          hctrP.op hmod (by simp only [Op.apply]; norm_cast)
        have hpow : Has defs Ek (.op .pow (.num 2) (.num 64)) (.int (2 ^ 64 : Nat)) :=
          (Has.num 2).op (Has.num 64) (by simp [Op.apply])
        refine hadd.op hpow ?_
        simp only [Op.apply, show (0 : Int) < (2 ^ 64 : Nat) by decide, ite_true, fmod_nat]
        congr 1
        have hadd64 : (ctr + UInt64.ofNat j).toNat = (ctr.toNat + j) % 2 ^ 64 := by
          simp [UInt64.toNat_add]
        rw [hadd64]
      have hblkLen : ((src.drop (1024 * j)).take 64).length = 64 := by simp; omega
      have hcvRes := hCv (lanes j) hblkLen 64 (ctr + UInt64.ofNat j) flg
        hcvList hblk (Has.num 64) hctrMod hflgP
      let resV := Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
          (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
          (ctr + UInt64.ofNat j) 64 flg.toUInt32)
      have hEl : element (resV.toList.map valU32) (.int (k / w : Nat)) = some (valU32 resV[k / w]!) := by
        have hp : resV[k / w]! = resV[k / w] := getElem!_pos resV (k / w) hi
        rw [hp]; exact elem_vec resV ⟨k / w, hi⟩
      refine hcvRes.index hdiv ?_
      simpa [resV, j] using hEl
    have hValEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k =>
          let j := k.toNat % w
          let i := k.toNat / w
          valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
            (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
            (ctr + UInt64.ofNat j) 64 flg.toUInt32))[i]!
        | _ => .int 0) =
        valWords (transposedLanes w fun j =>
          Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
            (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
            (ctr + UInt64.ofNat j) 64 flg.toUInt32)) := by
      simp only [valWords, transposedLanes, List.map_map, Function.comp_def, Int.toNat_natCast]
    rw [← hValEq]; exact hthrough

theorem stepT_has {defs : List Definition} {E : Env} {w kRotr kLe32 kG kRound kPerm kCv kStep : Nat}
    (hw : 0 < w)
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hStep : defs[kStep]? = some (stepTDef w kCv))
    (lanes : Nat → Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * (w - 1) + 64)
    (ctr : UInt64) (flg : UInt8)
    {eCv eSrc eCtr eFlg : Expr}
    (hCvIn : Has defs E eCv (valWords (transposedLanes w lanes)))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kStep (exprCons [eCv, eSrc, eCtr, eFlg]))
      (valWords (transposedLanes w fun j =>
        Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
          (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
          (ctr + UInt64.ofNat j) 64 flg.toUInt32))) :=
  stepT_has_ok hw (compress_cv_ok hRotr hLe32 hG hRound hPerm hCv) hStep lanes src hsrcLen ctr flg hCvIn hSrcIn hCtrIn hFlgIn

/-- Helper: `xof_many` and `hash_parents` verified theorems follow the exact same pattern. -/

theorem chainMid_has_ok {defs : List Definition} {w kCv kStep kChain : Nat} {withReq : Bool}
    (hw : 0 < w) (hCv : CompressCvOk defs kCv)
    (hStep : defs[kStep]? = some (stepTDef w kCv))
    (hChain : defs[kChain]? = some (chainMidDef w kStep kChain withReq))
    (init : Nat → Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * w)
    (ctr : UInt64) (flg : UInt8) :
    ∀ (b : Nat), b ≤ 14 → ∀ {E : Env} {eCv eSrc eb eCtr eFlg : Expr},
      Has defs E eCv (valWords (transposedLanes w init)) →
      Has defs E eSrc (valBytes src) →
      Has defs E eb (.int b) →
      Has defs E eCtr (.int ctr.toNat) →
      Has defs E eFlg (valU8 flg) →
      Has defs E (.use kChain (exprCons [eCv, eSrc, eb, eCtr, eFlg]))
        (valWords (transposedLanes w fun j =>
          chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)) := by
  intro b
  induction b with
  | zero =>
    intro _ E eCv eSrc eb eCtr eFlg hCvIn hSrcIn hbIn hCtrIn hFlgIn
    have hargs : Has defs E (exprCons [eCv, eSrc, eb, eCtr, eFlg])
        (.list [valWords (transposedLanes w init), valBytes src, .int 0, .int ctr.toNat, valU8 flg]) :=
      hCvIn.cons (hSrcIn.cons (hbIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil))))
    refine Has.use hChain hargs rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainMidDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact has_words_fixed (transposedLanes_len w init)
      · exact has_bytes_fixed hsrcLen
      · simp [Kind.has]
      · exact has_u64 ctr
      · exact has_u8 flg
    · intro r hr
      let E0 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int 0, .int ctr.toNat, valU8 flg], names := [] }
      cases withReq
      · simp [chainMidDef] at hr
      · simp only [chainMidDef, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have hmul : Has defs E0 (.op .mul (.num 64) (.param 2)) (.int 0) :=
            (Has.num 64).op (Has.param (E := E0) (k := 2) rfl) rfl
          exact hmul.op (Has.num 896) (by decide)
        · exact (Has.num 0).op (Has.param (E := E0) (k := 2) rfl) (by decide)
    · let E0 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int 0, .int ctr.toNat, valU8 flg], names := [] }
      have hc : Has defs E0 (.op .eq (.param 2) (.num 0)) (.bool true) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 0) (by decide)
      exact Has.ite hc (Has.param (E := E0) (k := 0) rfl)
  | succ b ih =>
    intro _hb E eCv eSrc eb eCtr eFlg hCvIn hSrcIn hbIn hCtrIn hFlgIn
    have hargs : Has defs E (exprCons [eCv, eSrc, eb, eCtr, eFlg])
        (.list [valWords (transposedLanes w init), valBytes src, .int (b + 1 : Nat), .int ctr.toNat, valU8 flg]) :=
      hCvIn.cons (hSrcIn.cons (hbIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil))))
    refine Has.use hChain hargs rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainMidDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact has_words_fixed (transposedLanes_len w init)
      · exact has_bytes_fixed hsrcLen
      · simp [Kind.has]
      · exact has_u64 ctr
      · exact has_u8 flg
    · intro r hr
      let E1 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int (b + 1 : Nat), .int ctr.toNat, valU8 flg], names := [] }
      cases withReq
      · simp [chainMidDef] at hr
      · simp only [chainMidDef, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have hmul : Has defs E1 (.op .mul (.num 64) (.param 2)) (.int ((64 * (b + 1) : Nat) : Int)) :=
            (Has.num 64).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
          exact hmul.op (Has.num 896) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
        · exact (Has.num 0).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
    · let E1 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int (b + 1 : Nat), .int ctr.toNat, valU8 flg], names := [] }
      have hne : Has defs E1 (.op .eq (.param 2) (.num 0)) (.bool false) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 0) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hne ?_
      have hsub : Has defs E1 (.op .sub (.param 2) (.num 1)) (.int b) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
      have hrec := ih (by omega) (Has.param (E := E1) (k := 0) rfl) (Has.param (E := E1) (k := 1) rfl)
        hsub (Has.param (E := E1) (k := 3) rfl) (Has.param (E := E1) (k := 4) rfl)
      have hlo : Has defs E1 (.op .mul (.num 64) (.param 2)) (.int (64 * (b + 1) : Nat)) :=
        (Has.num 64).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs E1 (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64)))
          (.int (64 * (b + 1) + (1024 * (w - 1) + 64) : Nat)) :=
        hlo.op (Has.num (1024 * (w - 1) + 64)) (by simp only [Op.apply]; norm_cast)
      have hfit : 64 * (b + 1) + (1024 * (w - 1) + 64) ≤ src.length := by rw [hsrcLen]; omega
      have hslice : Has defs E1 (.index (.param 1) (.op .range
          (.op .mul (.num 64) (.param 2))
          (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64)))))
          (valBytes ((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64))) := by
        have hrng : Has defs E1 (.op .range (.op .mul (.num 64) (.param 2))
            (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64))))
            (.list ((List.range ((64 * (b + 1) + (1024 * (w - 1) + 64)) - 64 * (b + 1))).map
              fun (t : Nat) => .int ((64 * (b + 1) : Nat) + t))) := by
          refine hlo.op hhi ?_
          simp only [Op.apply]
          have : ((64 * (b + 1) + (1024 * (w - 1) + 64) : Nat) : Int) - ((64 * (b + 1) : Nat) : Int) =
              ((64 * (b + 1) + (1024 * (w - 1) + 64) - 64 * (b + 1) : Nat) : Int) := by omega
          rw [this, Int.toNat_natCast]
        have hd : (64 * (b + 1) + (1024 * (w - 1) + 64)) - 64 * (b + 1) = 1024 * (w - 1) + 64 := by omega
        have hr := (Has.param (E := E1) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
        rwa [hd] at hr
      have hslLen : ((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)).length = 1024 * (w - 1) + 64 := by
        simp; omega
      have hst := stepT_has_ok hw hCv hStep
        (fun j => chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)
        ((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)) hslLen ctr flg
        hrec hslice (Has.param (E := E1) (k := 3) rfl) (Has.param (E := E1) (k := 4) rfl)
      have hLaneEq : transposedLanes w (fun j =>
            Blake3.first8 (Blake3.BLAKE3_COMPRESS
              (chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)
              (Blake3.wordsLE ⟨((((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)).drop (1024 * j)).take 64).toArray⟩ 0 16)
              (ctr + UInt64.ofNat j) 64 flg.toUInt32)) =
          transposedLanes w (fun j =>
            chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) (b + 1) (ctr + UInt64.ofNat j) flg flg) := by
        simp only [transposedLanes]
        apply List.map_congr_left
        intro k hk
        have hj_lt : k % w < w := Nat.mod_lt k hw
        have hblkEq : (((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)).drop (1024 * (k % w))).take 64 =
            (((src.drop (1024 * (k % w) + 64)).take 960).drop (64 * b)).take 64 := by
          rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
          have h1 : 64 * (b + 1) + 1024 * (k % w) = 1024 * (k % w) + 64 + 64 * b := by omega
          have h2 : min 64 (1024 * (w - 1) + 64 - 1024 * (k % w)) = 64 := by
            have : k % w ≤ w - 1 := by omega
            omega
          have h3 : min 64 (960 - 64 * b) = 64 := by omega
          rw [h1, h2, h3]
        simp only [chainSpec, ite_self, hblkEq]
      rw [← hLaneEq]; exact hst

theorem chainMid_has {defs : List Definition} {w kRotr kLe32 kG kRound kPerm kCv kStep kChain : Nat}
    (hw : 0 < w)
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hStep : defs[kStep]? = some (stepTDef w kCv))
    (hChain : defs[kChain]? = some (chainMidDef w kStep kChain))
    (init : Nat → Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * w)
    (ctr : UInt64) (flg : UInt8) :
    ∀ (b : Nat), b ≤ 14 → ∀ {E : Env} {eCv eSrc eb eCtr eFlg : Expr},
      Has defs E eCv (valWords (transposedLanes w init)) →
      Has defs E eSrc (valBytes src) →
      Has defs E eb (.int b) →
      Has defs E eCtr (.int ctr.toNat) →
      Has defs E eFlg (valU8 flg) →
      Has defs E (.use kChain (exprCons [eCv, eSrc, eb, eCtr, eFlg]))
        (valWords (transposedLanes w fun j =>
          chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)) :=
  chainMid_has_ok hw (compress_cv_ok hRotr hLe32 hG hRound hPerm hCv) hStep hChain init src hsrcLen ctr flg

/-- **Transposed multi-lane chunk specification equals `w` independent full 16-block `chunkSpec` calls**
    (generalized over `CompressCvOk`, `withReq`, and `rev`). -/
theorem chunksOut_has_ok {defs : List Definition} {E : Env} {w : Nat} {swap rev withReq : Bool}
    {kCv kBcast kStep kChain kOut : Nat}
    (hw : 0 < w) (hCv : CompressCvOk defs kCv)
    (hBcast : BcastOk defs w kBcast)
    (hStep : defs[kStep]? = some (stepTDef w kCv))
    (hChain : defs[kChain]? = some (chainMidDef w kStep kChain withReq))
    (hOut : defs[kOut]? = some (chunksOutDef w swap kBcast kStep kChain rev))
    (key : Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * w)
    (ctr : UInt64) (flg : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKeyIn : Has defs E eKey (valVec key))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kOut (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords ((List.range (8 * w)).map fun k =>
        (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!)) := by
  have hargs : Has defs E (exprCons [eKey, eSrc, eCtr, eFlg])
      (.list [valVec key, valBytes src, .int ctr.toNat, valU8 flg]) :=
    hKeyIn.cons (hSrcIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil)))
  refine Has.use hOut hargs rfl ?_ (by intro r hr; simp [chunksOutDef] at hr) ?_
  · intro p hp
    simp only [chunksOutDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed hsrcLen
    · exact has_u64 ctr
    · exact has_u8 flg
  let E0 : Env := { params := [valVec key, valBytes src, .int ctr.toNat, valU8 flg], names := (chunksOutDef w swap kBcast kStep kChain rev).names }
  -- Step 0: t0 = stepW_t(bcastW(key), src[0..1024*(w-1)+64], ctr, flg | 1)
  have hS0 : Has defs E0 (.index (.param 1) (.op .range (.num 0) (.num (1024 * (w - 1) + 64))))
      (valBytes (src.take (1024 * (w - 1) + 64))) := by
    have hfit : 1024 * (w - 1) + 64 ≤ src.length := by rw [hsrcLen]; omega
    have hrng : Has defs E0 (.op .range (.num 0) (.num (1024 * (w - 1) + 64)))
        (.list ((List.range ((1024 * (w - 1) + 64) - 0)).map fun (t : Nat) => .int ((0 : Nat) + t))) := by
      refine (Has.num 0).op (Has.num (1024 * (w - 1) + 64)) ?_
      simp only [Op.apply, Nat.sub_zero]
      have hsub0 : ((1024 * (w - 1) + 64 : Nat) : Int) - ((0 : Nat) : Int) = ((1024 * (w - 1) + 64 : Nat) : Int) := by omega
      rw [hsub0, Int.toNat_natCast]
    have hP1 : Has defs E0 (.param 1) (valBytes src) := Has.param (E := E0) (k := 1) rfl
    have h := hP1.index hrng (slice_bytes (by omega) hfit)
    simpa using h
  have hf1 : Has defs E0 (.op .bitor (.param 3) (.num 1)) (valU8 (flg ||| 1)) := by
    have hP3 : Has defs E0 (.param 3) (valU8 flg) := Has.param (E := E0) (k := 3) rfl
    refine hP3.op (Has.num 1) ?_
    simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, Int.toNat_natCast]
    rfl
  let lanes0 : Nat → Vector UInt32 8 := fun j =>
    Blake3.first8 (Blake3.BLAKE3_COMPRESS key
      (Blake3.wordsLE ⟨(((src.take (1024 * (w - 1) + 64)).drop (1024 * j)).take 64).toArray⟩ 0 16)
      (ctr + UInt64.ofNat j) 64 (flg ||| 1).toUInt32)
  have ht0 : Has defs E0 (.here (if rev then 2 else 0)) (valWords (transposedLanes w lanes0)) := by
    refine Has.here (E := E0) (k := if rev then 2 else 0) (by cases rev <;> cases swap <;> rfl) ?_
    exact stepT_has_ok hw hCv hStep (fun _ => key)
      (src.take (1024 * (w - 1) + 64)) (by simp; omega) ctr (flg ||| 1)
      (hBcast key (Has.param (E := E0) (k := 0) rfl)) hS0 (Has.param (E := E0) (k := 2) rfl) hf1
  -- Step 1: t = chainW_mid(t0, src, 14, ctr, flg)
  let lanes1 : Nat → Vector UInt32 8 := fun j =>
    chainSpec (lanes0 j) ((src.drop (1024 * j + 64)).take 960) 14 (ctr + UInt64.ofNat j) flg flg
  have ht1 : Has defs E0 (.here (if rev then 1 else if swap then 2 else 1)) (valWords (transposedLanes w lanes1)) := by
    have he1 : E0.names[if rev then 1 else if swap then 2 else 1]? = some (.use kChain (exprCons [
        .here (if rev then 2 else 0), .param 1, .num 14, .param 2, .param 3])) := by
      cases rev <;> cases swap <;> rfl
    refine Has.here (E := E0) (k := if rev then 1 else if swap then 2 else 1) he1 ?_
    exact chainMid_has_ok hw hCv hStep hChain lanes0 src hsrcLen ctr flg
      14 (by omega) ht0 (Has.param (E := E0) (k := 1) rfl) (Has.num 14) (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
  -- Step 2: t1 = stepW_t(t, src[960..1024*w], ctr, flg | 2)
  have hS2 : Has defs E0 (.index (.param 1) (.op .range (.num 960) (.num (1024 * w))))
      (valBytes ((src.drop 960).take (1024 * (w - 1) + 64))) := by
    have hfit : 1024 * w ≤ src.length := by rw [hsrcLen]; omega
    have hle : 960 ≤ 1024 * w := by omega
    have hsub : 1024 * w - 960 = 1024 * (w - 1) + 64 := by omega
    have hrng : Has defs E0 (.op .range (.num 960) (.num (1024 * w)))
        (.list ((List.range (1024 * w - 960)).map fun (t : Nat) => .int ((960 : Nat) + t))) := by
      refine (Has.num 960).op (Has.num (1024 * w)) ?_
      simp only [Op.apply]
      have : ((1024 * w : Nat) : Int) - ((960 : Nat) : Int) = ((1024 * w - 960 : Nat) : Int) := by omega
      rw [this, Int.toNat_natCast]
    have hP1 : Has defs E0 (.param 1) (valBytes src) := Has.param (E := E0) (k := 1) rfl
    have h := hP1.index hrng (slice_bytes hle hfit)
    rwa [hsub] at h
  have hf2 : Has defs E0 (.op .bitor (.param 3) (.num 2)) (valU8 (flg ||| 2)) := by
    have hP3 : Has defs E0 (.param 3) (valU8 flg) := Has.param (E := E0) (k := 3) rfl
    refine hP3.op (Has.num 2) ?_
    simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, Int.toNat_natCast]
    rfl
  let lanes2 : Nat → Vector UInt32 8 := fun j =>
    Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes1 j)
      (Blake3.wordsLE ⟨((((src.drop 960).take (1024 * (w - 1) + 64)).drop (1024 * j)).take 64).toArray⟩ 0 16)
      (ctr + UInt64.ofNat j) 64 (flg ||| 2).toUInt32)
  have ht2 : Has defs E0 (.here (if rev then 0 else if swap then 1 else 2)) (valWords (transposedLanes w lanes2)) := by
    have he2 : E0.names[if rev then 0 else if swap then 1 else 2]? = some (.use kStep (exprCons [
        .here (if rev then 1 else if swap then 2 else 1),
        .index (.param 1) (.op .range (.num 960) (.num (1024 * w))),
        .param 2,
        .op .bitor (.param 3) (.num 2)
      ])) := by cases rev <;> cases swap <;> rfl
    refine Has.here (E := E0) (k := if rev then 0 else if swap then 1 else 2) he2 ?_
    exact stepT_has_ok hw hCv hStep lanes1
      ((src.drop 960).take (1024 * (w - 1) + 64)) (by simp; omega) ctr (flg ||| 2)
      ht1 hS2 (Has.param (E := E0) (k := 2) rfl) hf2
  -- Untranspose: for each k in 0..<8*w, t1[w * (k % 8) + k / 8] = (lanes2 (k / 8))[k % 8] = (chunkSpec ...)[k % 8]
  have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num (8 * w))
  have hthrough : Has defs E0 (chunksOutDef w swap kBcast kStep kChain rev).body
      (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 (chunkSpec key ((src.drop (1024 * (k.toNat / 8))).take 1024) (ctr + UInt64.ofNat (k.toNat / 8)) flg)[k.toNat % 8]!
        | _ => .int 0)) := by
    refine Has.through_list hrange ?_
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
    have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
    have hmod : Has defs Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
    have hdiv : Has defs Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
    have hmul : Has defs Ek (.op .mul (.num w) (.op .mod (.var 0) (.num 8))) (.int (w * (k % 8) : Nat)) :=
      (Has.num w).op hmod (by simp only [Op.apply]; norm_cast)
    have hidx : Has defs Ek (.op .add (.op .mul (.num w) (.op .mod (.var 0) (.num 8))) (.op .div (.var 0) (.num 8)))
        (.int (w * (k % 8) + k / 8 : Nat)) :=
      hmul.op hdiv (by simp only [Op.apply]; norm_cast)
    have ht2k : Has defs Ek (.here (if rev then 0 else if swap then 1 else 2)) (valWords (transposedLanes w lanes2)) := by
      obtain ⟨F, hF⟩ := ht2
      cases F with
      | zero => simp [eval] at hF
      | succ F' => exact ⟨F' + 1, by simpa [eval, Ek, E0] using hF⟩
    refine ht2k.index hidx ?_
    simp only [element, show (0 : Int) ≤ (w * (k % 8) + k / 8 : Nat) by omega, ite_true, Int.toNat_natCast]
    have hj : k / 8 < w := by omega
    have hlt : w * (k % 8) + k / 8 < (transposedLanes w lanes2).length := by
      rw [transposedLanes_len]
      have h1 : w * (k % 8) + k / 8 < w * (k % 8 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : w * (k % 8 + 1) ≤ w * 8 := Nat.mul_le_mul_left w (by omega)
      omega
    rw [valWords_getElem? _ _ hlt]
    simp only [transposedLanes, List.getElem_map, List.getElem_range]
    have hrm : (w * (k % 8) + k / 8) % w = k / 8 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hrd : (w * (k % 8) + k / 8) / w = k % 8 := by
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
    rw [hrm, hrd]
    have hlaneEq : lanes2 (k / 8) = chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg := by
      have hjle : k / 8 ≤ w - 1 := by omega
      have h0eq : ((src.take (1024 * (w - 1) + 64)).drop (1024 * (k / 8))).take 64 =
          ((src.drop (1024 * (k / 8))).take 1024).take 64 := by
        rw [List.drop_take, List.take_take, List.take_take]
        have a1 : min 64 (1024 * (w - 1) + 64 - 1024 * (k / 8)) = 64 := by omega
        have a2 : min 64 1024 = 64 := by decide
        rw [a1, a2]
      have h1eq : (src.drop (1024 * (k / 8) + 64)).take 960 =
          ((src.drop (1024 * (k / 8))).take 1024).drop 64 := by
        rw [List.drop_take, List.drop_drop]
      have h2eq : (((src.drop 960).take (1024 * (w - 1) + 64)).drop (1024 * (k / 8))).take 64 =
          (((src.drop (1024 * (k / 8))).take 1024).drop 960).take 64 := by
        rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
        rw [Nat.add_comm 960 (1024 * (k / 8))]
        have a1 : min 64 (1024 * (w - 1) + 64 - 1024 * (k / 8)) = 64 := by omega
        have a2 : min 64 (1024 - 960) = 64 := by decide
        rw [a1, a2]
      simp only [lanes2, lanes1, lanes0, chunkSpec, h0eq, h1eq, h2eq]
    simpa [Int.toNat_natCast] using congrArg (fun v : Vector UInt32 8 => some (valU32 v[k % 8]!)) hlaneEq
  have hValEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
      | .int k => valU32 (chunkSpec key ((src.drop (1024 * (k.toNat / 8))).take 1024) (ctr + UInt64.ofNat (k.toNat / 8)) flg)[k.toNat % 8]!
      | _ => .int 0) =
      valWords ((List.range (8 * w)).map fun k =>
        (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!) := by
    simp only [valWords, List.map_map, Function.comp_def, Int.toNat_natCast]
  rw [← hValEq]; exact hthrough

/-- **Transposed multi-lane chunk specification equals `w` independent full 16-block `chunkSpec` calls**:
    `chunksW_out(key, src, ctr, flags)` (for `w = 4` NEON or `w = 16` AVX-512) evaluates to the
    flat `8 * w` words of `chunkSpec key (src[1024*j..1024*(j+1)]) (ctr + j) flags` for `j = 0..w-1`. -/
theorem chunksOut_has {defs : List Definition} {E : Env} {w : Nat} {swap : Bool} {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChain kOut : Nat}
    (hw : 0 < w)
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : defs[kBcast]? = some (bcastDef w))
    (hStep : defs[kStep]? = some (stepTDef w kCv))
    (hChain : defs[kChain]? = some (chainMidDef w kStep kChain))
    (hOut : defs[kOut]? = some (chunksOutDef w swap kBcast kStep kChain))
    (key : Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * w)
    (ctr : UInt64) (flg : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKeyIn : Has defs E eKey (valVec key))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kOut (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords ((List.range (8 * w)).map fun k =>
        (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!)) :=
  chunksOut_has_ok hw (compress_cv_ok hRotr hLe32 hG hRound hPerm hCv) (bcast_ok hBcast) hStep hChain hOut
    key src hsrcLen ctr flg hKeyIn hSrcIn hCtrIn hFlgIn

/-- **Machine-code soundness for `hash_W_chunks` (`w = 4` NEON or `w = 16` AVX-512)**:
    any object file accepted by `Accord.verify` for `hash_16_chunks_avx512` or `hash_4_chunks_neon`
    computes `w` independent full 1 KiB BLAKE3 chunk chaining values matching `chunkSpec` (`Blake3Spec.lean`). -/
private theorem hash_chunks_verified_of {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {w stack : Nat} {needs : List String} {kOut : Nat} {reqDirect : Bool}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = hashChunksProc w stack needs kOut reqDirect)
    (hOutSpec : ∀ {E : Env} (key : Vector UInt32 8) (src : List UInt8), src.length = 1024 * w →
      ∀ (ctr : UInt64) (flg : UInt8) {eKey eSrc eCtr eFlg : Expr},
        Has a.definitions E eKey (valVec key) →
        Has a.definitions E eSrc (valBytes src) →
        Has a.definitions E eCtr (.int ctr.toNat) →
        Has a.definitions E eFlg (valU8 flg) →
        Has a.definitions E (.use kOut (exprCons [eKey, eSrc, eCtr, eFlg]))
          (valWords ((List.range (8 * w)).map fun k =>
            (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!))) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let src := memBytes s.mem (s.reg (r[0]!)) (1024 * w)
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[1]!)) 8).toArray, by simp [memWords]⟩
              let ctr := UInt64.ofNat (s.reg (r[2]!))
              let flg := UInt8.ofNat (s.reg (r[3]!))
              memWords s'.mem (s.reg (r[4]!)) (8 * w) =
                (List.range (8 * w)).map fun k =>
                  (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem : (.op .eq (.param 4) (.use kOut (exprCons [.param 1, .param 0, .param 2, .param 3]))) ∈
      (hashChunksProc w stack needs kOut reqDirect).ensures := List.mem_cons_self
  have htrue := heall _ hmem
  have hnotW01 : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      (∀ i < 1024 * w, ¬ (hashChunksProc w stack needs kOut reqDirect).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i)) ∧
      (∀ i < 32, ¬ (hashChunksProc w stack needs kOut reqDirect).mayWrite armB n s (s.reg ((argRegs armB)[1]!) + i)) := by
    intro armB harmB
    have hcalledB : (hashChunksProc w stack needs kOut reqDirect).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    constructor
    · intro i hi
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 (some (1024 * w)) (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (1024 * w) rfl (by
          cases armB <;> simp [Procedure.array, hashChunksProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [hashChunksProc, List.mem_singleton] at hk; subst hk
        have h0 : (hashChunksProc w stack needs kOut reqDirect).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), 1024 * w, by
            cases armB <;> simp [Procedure.array, hashChunksProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 4 (by simp [hashChunksProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, hashChunksProc] at hap
    · intro i hi
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[1]!)) 32 rfl (by
          cases armB <;> simp [Procedure.array, hashChunksProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [hashChunksProc, List.mem_singleton] at hk; subst hk
        have h1 : (hashChunksProc w stack needs kOut reqDirect).holds armB s 1 (s.reg ((argRegs armB)[1]!) + i) :=
          ⟨s.reg ((argRegs armB)[1]!), 32, by
            cases armB <;> simp [Procedure.array, hashChunksProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 4 (by simp [hashChunksProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, hashChunksProc] at hap
  have hstep : ∀ (r0 r1 r2 r3 r4 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (1024 * w),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r1) 8,
                        Val.int (s.reg r2 % 18446744073709551616 : Nat),
                        Val.int (s.reg r3 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (8 * w)],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (1024 * w),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r1) 8,
                     Val.int (s.reg r2 % 18446744073709551616 : Nat),
                     Val.int (s.reg r3 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r4) (8 * w)] } →
      memWords s'.mem (s.reg r4) (8 * w) =
        (List.range (8 * w)).map fun k =>
          (chunkSpec ⟨(memWords s.mem (s.reg r1) 8).toArray, by simp [memWords]⟩
            ((memBytes s.mem (s.reg r0) (1024 * w) |>.drop (1024 * (k / 8))).take 1024)
            (UInt64.ofNat (s.reg r2) + UInt64.ofNat (k / 8)) (UInt8.ofNat (s.reg r3)))[k % 8]! := by
    intro r0 r1 r2 r3 r4 armB harmB hr0 hr1 hr2 hr3 hr4 hEa
    obtain ⟨hnw0, hnw1⟩ := hnotW01 armB harmB
    have hsrcS : memBytes s'.mem (s.reg r0) (1024 * w) = memBytes s.mem (s.reg r0) (1024 * w) := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg r0 + i) (harmB ▸ hr0 ▸ hnw0 i (List.mem_range.mp hi))]
    have hkeyS : memWords s'.mem (s.reg r1) 8 = memWords s.mem (s.reg r1) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg r1 + (i * 4 + k)) = s.mem (s.reg r1 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg r1 + (i * 4 + k)) (harmB ▸ hr1 ▸ hnw1 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    let srcL := memBytes s.mem (s.reg r0) (1024 * w)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r1) 8).toArray, by simp [memWords]⟩
    have hsrcEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r0) (1024 * w) = valBytes srcL := by
      rw [inMemory_u8, hsrcS]
    have hkeyEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r1) 8 = valVec keyVec := by
      rw [inMemory_u32, hkeyS]; rfl
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (8 * w) = valWords (memWords s'.mem (s.reg r4) (8 * w)) :=
      inMemory_u32 s'.mem (s.reg r4) (8 * w)
    have hctrEq : Val.int (s.reg r2 % 18446744073709551616 : Nat) = Val.int (UInt64.ofNat (s.reg r2)).toNat := by simp
    have hflgEq : Val.int (s.reg r3 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r3)) := by simp [valU8]
    have hspec := hOutSpec keyVec srcL (by simp [srcL, memBytes]) (UInt64.ofNat (s.reg r2)) (UInt8.ofNat (s.reg r3))
      (Has.param (E := Ea) (k := 1) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hkeyEq]))
      (Has.param (E := Ea) (k := 0) (by rw [hEa]; simp only [List.getElem?_cons_zero, hsrcEq]))
      (Has.param (E := Ea) (k := 2) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hctrEq]))
      (Has.param (E := Ea) (k := 3) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hflgEq]))
    have hres := (Has.param (E := Ea) (k := 4) (v := valWords (memWords s'.mem (s.reg r4) (8 * w)))
      (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])).op (o := .eq) hspec rfl
    have heqBool := Has.unique htrue hres
    injection heqBool with hdec
    have hvalEq := of_decide_eq_true hdec.symm
    unfold valWords at hvalEq
    injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, hashChunksProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 8 false harmB rfl rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, hashChunksProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 31 true harmB rfl rfl rfl rfl rfl hafter.symm

theorem hash_chunks_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {w stack : Nat} {swap : Bool} {needs : List String} {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChain kOut : Nat}
    (hw : 0 < w)
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = hashChunksProc w stack needs kOut)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : a.definitions[kBcast]? = some (bcastDef w))
    (hStep : a.definitions[kStep]? = some (stepTDef w kCv))
    (hChain : a.definitions[kChain]? = some (chainMidDef w kStep kChain))
    (hOut : a.definitions[kOut]? = some (chunksOutDef w swap kBcast kStep kChain)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let src := memBytes s.mem (s.reg (r[0]!)) (1024 * w)
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[1]!)) 8).toArray, by simp [memWords]⟩
              let ctr := UInt64.ofNat (s.reg (r[2]!))
              let flg := UInt8.ofNat (s.reg (r[3]!))
              memWords s'.mem (s.reg (r[4]!)) (8 * w) =
                (List.range (8 * w)).map fun k =>
                  (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!) s :=
  hash_chunks_verified_of accepted hproc fun {_} key src hlen ctr flg {_ _ _ _} hKey hSrc hCtr hFlg =>
    chunksOut_has hw hRotr hLe32 hG hRound hPerm hCv hBcast hStep hChain hOut key src hlen ctr flg hKey hSrc hCtr hFlg

/-- **Machine-code soundness for `hash_W_parents` (`w = 4` NEON or `w = 16` AVX-512)**:
    any object file accepted by `Accord.verify` for `hash_16_parents_avx512` or `hash_4_parents_neon`
    compresses `w` consecutive 64-byte parent blocks using `Blake3.first8 (Blake3.BLAKE3_COMPRESS ...)`
    at counter `0` and block length `64` from `Blake3Spec.lean`. -/
theorem hash_parents_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {w stack : Nat} {needs : List String} {kRotr kLe32 kG kRound kPerm kCv : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = hashParentsProc w stack needs kCv)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let src := memBytes s.mem (s.reg (r[0]!)) (64 * w)
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[1]!)) 8).toArray, by simp [memWords]⟩
              let flg := UInt8.ofNat (s.reg (r[2]!))
              memWords s'.mem (s.reg (r[3]!)) (8 * w) =
                (List.range (8 * w)).map fun k =>
                  (Blake3.first8 (Blake3.BLAKE3_COMPRESS key
                    (Blake3.wordsLE ⟨((src.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
                    0 64 flg.toUInt32))[k % 8]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem := heall _ (List.mem_cons_self (a := (hashParentsProc w stack needs kCv).ensures[0]!) )
  have hnotW01 : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      (∀ i < 64 * w, ¬ (hashParentsProc w stack needs kCv).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i)) ∧
      (∀ i < 32, ¬ (hashParentsProc w stack needs kCv).mayWrite armB n s (s.reg ((argRegs armB)[1]!) + i)) := by
    intro armB harmB
    have hcalledB : (hashParentsProc w stack needs kCv).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    constructor
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 (some (64 * w)) (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (64 * w) rfl (by
          cases armB <;> simp [Procedure.array, hashParentsProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [hashParentsProc, List.mem_singleton] at hk; subst hk
        have h0 : (hashParentsProc w stack needs kCv).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), 64 * w, by
            cases armB <;> simp [Procedure.array, hashParentsProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [hashParentsProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, hashParentsProc] at hap
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[1]!)) 32 rfl (by
          cases armB <;> simp [Procedure.array, hashParentsProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [hashParentsProc, List.mem_singleton] at hk; subst hk
        have h1 : (hashParentsProc w stack needs kCv).holds armB s 1 (s.reg ((argRegs armB)[1]!) + i) :=
          ⟨s.reg ((argRegs armB)[1]!), 32, by
            cases armB <;> simp [Procedure.array, hashParentsProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [hashParentsProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, hashParentsProc] at hap
  have hstep : ∀ (r0 r1 r2 r3 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 → (argRegs armB)[3]! = r3 →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (64 * w),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r1) 8,
                        Val.int (s.reg r2 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r3) (8 * w)],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (64 * w),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r1) 8,
                     Val.int (s.reg r2 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r3) (8 * w)] } →
      memWords s'.mem (s.reg r3) (8 * w) =
        (List.range (8 * w)).map fun k =>
          (Blake3.first8 (Blake3.BLAKE3_COMPRESS ⟨(memWords s.mem (s.reg r1) 8).toArray, by simp [memWords]⟩
            (Blake3.wordsLE ⟨(((memBytes s.mem (s.reg r0) (64 * w)).drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
            0 64 (UInt8.ofNat (s.reg r2)).toUInt32))[k % 8]! := by
    intro r0 r1 r2 r3 armB harmB hr0 hr1 hr2 hr3 hEa
    obtain ⟨hnw0, hnw1⟩ := hnotW01 armB harmB
    have hsrcS : memBytes s'.mem (s.reg r0) (64 * w) = memBytes s.mem (s.reg r0) (64 * w) := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg r0 + i) (harmB ▸ hr0 ▸ hnw0 i (List.mem_range.mp hi))]
    have hkeyS : memWords s'.mem (s.reg r1) 8 = memWords s.mem (s.reg r1) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg r1 + (i * 4 + k)) = s.mem (s.reg r1 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg r1 + (i * 4 + k)) (harmB ▸ hr1 ▸ hnw1 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    let srcL := memBytes s.mem (s.reg r0) (64 * w)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r1) 8).toArray, by simp [memWords]⟩
    have hsrcEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r0) (64 * w) = valBytes srcL := by rw [inMemory_u8, hsrcS]
    have hkeyEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r1) 8 = valVec keyVec := by rw [inMemory_u32, hkeyS]; rfl
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r3) (8 * w) = valWords (memWords s'.mem (s.reg r3) (8 * w)) :=
      inMemory_u32 s'.mem (s.reg r3) (8 * w)
    have hflgEq : Val.int (s.reg r2 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r2)) := by simp [valU8]
    have hspec : Has a.definitions Ea (.through .list (.op .range (.num 0) (.num (8 * w)))
        (.index (.use kCv (exprCons [
          .param 1,
          .index (.param 0) (.op .range
            (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
            (.op .mul (.num 64) (.op .add (.op .div (.var 0) (.num 8)) (.num 1)))),
          .num 64, .num 0, .param 2
        ])) (.op .mod (.var 0) (.num 8))))
        (valWords ((List.range (8 * w)).map fun k =>
          (Blake3.first8 (Blake3.BLAKE3_COMPRESS keyVec
            (Blake3.wordsLE ⟨((srcL.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
            0 64 (UInt8.ofNat (s.reg r2)).toUInt32))[k % 8]!)) := by
      have hrng := Has.range_zero (defs := a.definitions) (E := Ea) (Has.num (8 * w))
      have hth : Has a.definitions Ea (.through .list (.op .range (.num 0) (.num (8 * w)))
          (.index (.use kCv (exprCons [
            .param 1,
            .index (.param 0) (.op .range
              (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
              (.op .mul (.num 64) (.op .add (.op .div (.var 0) (.num 8)) (.num 1)))),
            .num 64, .num 0, .param 2
          ])) (.op .mod (.var 0) (.num 8))))
          (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
            | .int k => valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS keyVec
                (Blake3.wordsLE ⟨((srcL.drop (64 * (k.toNat / 8))).take 64).toArray⟩ 0 16)
                0 64 (UInt8.ofNat (s.reg r2)).toUInt32))[k.toNat % 8]!
            | _ => .int 0)) := by
        refine Has.through_list hrng ?_
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨k, hk, rfl⟩
        let Ek : Env := { Ea with vars := Ea.vars ++ [.int k] }
        have hvar : Has a.definitions Ek (.var 0) (.int k) := Has.var (by simp [Ek, hEa])
        have hdiv : Has a.definitions Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
          hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
        have hmod : Has a.definitions Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
          hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
        have hlo : Has a.definitions Ek (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.int (64 * (k / 8) : Nat)) :=
          (Has.num 64).op hdiv (by simp [Op.apply])
        have hadd1 : Has a.definitions Ek (.op .add (.op .div (.var 0) (.num 8)) (.num 1)) (.int (k / 8 + 1 : Nat)) :=
          hdiv.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
        have hhi : Has a.definitions Ek (.op .mul (.num 64) (.op .add (.op .div (.var 0) (.num 8)) (.num 1)))
            (.int (64 * (k / 8 + 1) : Nat)) :=
          (Has.num 64).op hadd1 (by simp only [Op.apply]; norm_cast)
        have hfit : 64 * (k / 8 + 1) ≤ srcL.length := by simp [srcL, memBytes]; omega
        have hblk : Has a.definitions Ek (.index (.param 0) (.op .range
            (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
            (.op .mul (.num 64) (.op .add (.op .div (.var 0) (.num 8)) (.num 1)))))
            (valBytes ((srcL.drop (64 * (k / 8))).take 64)) := by
          have hr : Has a.definitions Ek (.op .range
              (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
              (.op .mul (.num 64) (.op .add (.op .div (.var 0) (.num 8)) (.num 1))))
              (.list ((List.range (64 * (k / 8 + 1) - 64 * (k / 8))).map fun (t : Nat) => .int ((64 * (k / 8) : Nat) + t))) := by
            refine hlo.op hhi ?_
            simp only [Op.apply]
            have : ((64 * (k / 8 + 1) : Nat) : Int) - ((64 * (k / 8) : Nat) : Int) =
                ((64 * (k / 8 + 1) - 64 * (k / 8) : Nat) : Int) := by omega
            rw [this, Int.toNat_natCast]
          have hsub : 64 * (k / 8 + 1) - 64 * (k / 8) = 64 := by omega
          have hP0 : Has a.definitions Ek (.param 0) (valBytes srcL) :=
            Has.param (by simp only [Ek, hEa, List.getElem?_cons_zero, hsrcEq])
          have hres := hP0.index hr (slice_bytes (by omega) hfit)
          rwa [hsub] at hres
        have hP1 : Has a.definitions Ek (.param 1) (valVec keyVec) :=
          Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hkeyEq])
        have hP2 : Has a.definitions Ek (.param 2) (valU8 (UInt8.ofNat (s.reg r2))) :=
          Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hflgEq])
        have hcvRes := compress_cv_has hRotr hLe32 hG hRound hPerm hCv keyVec (by simp; omega) 64 0 (UInt8.ofNat (s.reg r2))
          hP1 hblk (Has.num 64) (Has.num 0) hP2
        let resV := Blake3.first8 (Blake3.BLAKE3_COMPRESS keyVec
            (Blake3.wordsLE ⟨((srcL.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
            0 64 (UInt8.ofNat (s.reg r2)).toUInt32)
        have hEl : element (resV.toList.map valU32) (.int (k % 8 : Nat)) = some (valU32 resV[k % 8]!) := by
          have hp : resV[k % 8]! = resV[k % 8] := getElem!_pos resV (k % 8) (Nat.mod_lt k (by decide))
          rw [hp]; exact elem_vec resV ⟨k % 8, Nat.mod_lt k (by decide)⟩
        refine hcvRes.index hmod ?_
        simpa [resV] using hEl
      have hValEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k => valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS keyVec
              (Blake3.wordsLE ⟨((srcL.drop (64 * (k.toNat / 8))).take 64).toArray⟩ 0 16)
              0 64 (UInt8.ofNat (s.reg r2)).toUInt32))[k.toNat % 8]!
          | _ => .int 0) =
          valWords ((List.range (8 * w)).map fun k =>
            (Blake3.first8 (Blake3.BLAKE3_COMPRESS keyVec
              (Blake3.wordsLE ⟨((srcL.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
              0 64 (UInt8.ofNat (s.reg r2)).toUInt32))[k % 8]!) := by
        simp only [valWords, List.map_map, Function.comp_def, Int.toNat_natCast]
      rw [← hValEq]; exact hth
    have hres := (Has.param (E := Ea) (k := 3) (v := valWords (memWords s'.mem (s.reg r3) (8 * w)))
      (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])).op (o := .eq) hspec rfl
    have heqBool := Has.unique hmem hres
    injection heqBool with hdec
    have hvalEq := of_decide_eq_true hdec.symm
    unfold valWords at hvalEq
    injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, hashParentsProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 false harmB rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, hashParentsProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 true harmB rfl rfl rfl rfl hafter.symm

/-- **Machine-code soundness for `xof_many_avx512`** (packed `len_flags` SysV 6-register ABI):
    any object file accepted by `Accord.verify` for `xof_many_avx512` writes `len(dst) / 16`
    consecutive 64-byte XOF output blocks matching `Blake3.BLAKE3_COMPRESS` from `Blake3Spec.lean`. -/
theorem xof_many_avx512_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {stack : Nat} {needs : List String} {kRotr kLe32 kG kRound kPerm kXof : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = xofManyAvx512Proc stack needs kXof)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hXof : a.definitions[kXof]? = some (compressXofDef kLe32 kRound kPerm)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let cvIn : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[0]!)) 8).toArray, by simp [memWords]⟩
              let blk := memBytes s.mem (s.reg (r[1]!)) 64
              let lf := s.reg (r[2]!)
              let blen := UInt8.ofNat (lf % 256)
              let flg := UInt8.ofNat ((lf / 256) % 256)
              let ctr := UInt64.ofNat (s.reg (r[3]!))
              let nwords := s.reg (r[5]!)
              memWords s'.mem (s.reg (r[4]!)) nwords =
                (List.range nwords).map fun k =>
                  (Blake3.BLAKE3_COMPRESS cvIn (Blake3.wordsLE ⟨blk.toArray⟩ 0 16)
                    (ctr + UInt64.ofNat (k / 16)) blen.toUInt32 flg.toUInt32)[k % 16]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem := heall _ (List.mem_cons_self (a := (xofManyAvx512Proc stack needs kXof).ensures[0]!))
  have hnotW01 : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      (∀ i < 32, ¬ (xofManyAvx512Proc stack needs kXof).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i)) ∧
      (∀ i < 64, ¬ (xofManyAvx512Proc stack needs kXof).mayWrite armB n s (s.reg ((argRegs armB)[1]!) + i)) := by
    intro armB harmB
    have hcalledB : (xofManyAvx512Proc stack needs kXof).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    constructor
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[0]!)) 32 rfl (by
          cases armB <;> simp [Procedure.array, xofManyAvx512Proc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [xofManyAvx512Proc, List.mem_singleton] at hk; subst hk
        have h0 : (xofManyAvx512Proc stack needs kXof).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), 32, by
            cases armB <;> simp [Procedure.array, xofManyAvx512Proc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 4 (by simp [xofManyAvx512Proc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, xofManyAvx512Proc] at hap
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 64) (.unsigned 1) (s.reg ((argRegs armB)[1]!)) 64 rfl (by
          cases armB <;> simp [Procedure.array, xofManyAvx512Proc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [xofManyAvx512Proc, List.mem_singleton] at hk; subst hk
        have h1 : (xofManyAvx512Proc stack needs kXof).holds armB s 1 (s.reg ((argRegs armB)[1]!) + i) :=
          ⟨s.reg ((argRegs armB)[1]!), 64, by
            cases armB <;> simp [Procedure.array, xofManyAvx512Proc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 4 (by simp [xofManyAvx512Proc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, xofManyAvx512Proc] at hap
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      Ea = { params := [(Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8,
                        (Kind.unsigned 1).inMemory s'.mem (s.reg r1) 64,
                        Val.int (s.reg r2 % 18446744073709551616 : Nat),
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (s.reg r5)],
             old := [(Kind.unsigned 4).inMemory s.mem (s.reg r0) 8,
                     (Kind.unsigned 1).inMemory s.mem (s.reg r1) 64,
                     Val.int (s.reg r2 % 18446744073709551616 : Nat),
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r4) (s.reg r5)] } →
      memWords s'.mem (s.reg r4) (s.reg r5) =
        (List.range (s.reg r5)).map fun k =>
          (Blake3.BLAKE3_COMPRESS ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
            (Blake3.wordsLE ⟨(memBytes s.mem (s.reg r1) 64).toArray⟩ 0 16)
            (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16))
            (UInt8.ofNat (s.reg r2 % 256)).toUInt32 (UInt8.ofNat ((s.reg r2 / 256) % 256)).toUInt32)[k % 16]! := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hEa
    have hcalledB : (xofManyAvx512Proc stack needs kXof).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hctrBound : s.reg r3 % 2 ^ 64 + s.reg r5 / 16 < 2 ^ 64 := by
      have hreq := hcalledB.requires _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hbefore := hcalledB.values
      have hE : E.params = [(Kind.unsigned 4).inMemory s.mem (s.reg r0) 8,
                            (Kind.unsigned 1).inMemory s.mem (s.reg r1) 64,
                            Val.int (s.reg r2 % 18446744073709551616 : Nat),
                            Val.int (s.reg r3 % 18446744073709551616 : Nat),
                            (Kind.unsigned 4).inMemory s.mem (s.reg r4) (s.reg r5)] := by
        cases armB <;> simp [Procedure.before, xofManyAvx512Proc, places, argRegs, valueAt, Kind.ofRegister] at hbefore hr0 hr1 hr2 hr3 hr4 hr5 <;>
          subst hr0 hr1 hr2 hr3 hr4 hr5 <;> rw [← hbefore] <;> simp
      have hP3 : Has a.definitions E (.param 3) (.int (s.reg r3 % 2 ^ 64 : Nat)) :=
        Has.param (by rw [hE]; rfl)
      have hP4 : Has a.definitions E (.param 4) (valWords (memWords s.mem (s.reg r4) (s.reg r5))) :=
        Has.param (by rw [hE]; simp [inMemory_u32])
      have hlen4 : Has a.definitions E (.len (.param 4)) (.int (s.reg r5)) := by
        simpa [valWords, memWords] using hP4.len
      have hdiv4 : Has a.definitions E (.op .div (.len (.param 4)) (.num 16)) (.int (s.reg r5 / 16 : Nat)) :=
        hlen4.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fdiv_nat])
      have hadd : Has a.definitions E (.op .add (.param 3) (.op .div (.len (.param 4)) (.num 16)))
          (.int (s.reg r3 % 2 ^ 64 + s.reg r5 / 16 : Nat)) :=
        hP3.op hdiv4 (by simp only [Op.apply]; norm_cast)
      have hpow : Has a.definitions E (.op .pow (.num 2) (.num 64)) (.int (2 ^ 64 : Nat)) :=
        (Has.num 2).op (Has.num 64) (by simp [Op.apply])
      have hlt := hadd.op (o := .lt) hpow rfl
      have heq := Has.unique hreq hlt
      injection heq with hd
      have := of_decide_eq_true hd.symm
      omega
    obtain ⟨hnw0, hnw1⟩ := hnotW01 armB harmB
    have hcvS : memWords s'.mem (s.reg r0) 8 = memWords s.mem (s.reg r0) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg r0 + (i * 4 + k)) = s.mem (s.reg r0 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg r0 + (i * 4 + k)) (harmB ▸ hr0 ▸ hnw0 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    have hblkS : memBytes s'.mem (s.reg r1) 64 = memBytes s.mem (s.reg r1) 64 := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg r1 + i) (harmB ▸ hr1 ▸ hnw1 i (List.mem_range.mp hi))]
    let cvVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r0) 8).toArray, by simp [memWords]⟩
    let blkL := memBytes s.mem (s.reg r1) 64
    have hcvEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r0) 8 = valVec cvVec := by rw [inMemory_u32, hcvS]; rfl
    have hblkEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r1) 64 = valBytes blkL := by rw [inMemory_u8, hblkS]
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (s.reg r5) = valWords (memWords s'.mem (s.reg r4) (s.reg r5)) :=
      inMemory_u32 s'.mem (s.reg r4) (s.reg r5)
    have hdstP : Has a.definitions Ea (.param 4) (valWords (memWords s'.mem (s.reg r4) (s.reg r5))) :=
      Has.param (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])
    have hlenDst : Has a.definitions Ea (.len (.param 4)) (.int (s.reg r5)) := by
      simpa [valWords, memWords] using hdstP.len
    have hrng := Has.range_zero hlenDst
    have hspec : Has a.definitions Ea (.through .list (.op .range (.num 0) (.len (.param 4)))
        (.index (.use kXof (exprCons [
          .param 0, .param 1,
          .op .mod (.param 2) (.num 256),
          .op .add (.param 3) (.op .div (.var 0) (.num 16)),
          .op .mod (.op .div (.param 2) (.num 256)) (.num 256)
        ])) (.op .mod (.var 0) (.num 16))))
        (valWords ((List.range (s.reg r5)).map fun k =>
          (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
            (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16))
            (UInt8.ofNat (s.reg r2 % 256)).toUInt32 (UInt8.ofNat ((s.reg r2 / 256) % 256)).toUInt32)[k % 16]!)) := by
      have hth : Has a.definitions Ea (.through .list (.op .range (.num 0) (.len (.param 4)))
          (.index (.use kXof (exprCons [
            .param 0, .param 1,
            .op .mod (.param 2) (.num 256),
            .op .add (.param 3) (.op .div (.var 0) (.num 16)),
            .op .mod (.op .div (.param 2) (.num 256)) (.num 256)
          ])) (.op .mod (.var 0) (.num 16))))
          (.list (((List.range (s.reg r5)).map fun (k : Nat) => Val.int k).map fun v => match v with
            | .int k => valU32 (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
                (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k.toNat / 16))
                (UInt8.ofNat (s.reg r2 % 256)).toUInt32 (UInt8.ofNat ((s.reg r2 / 256) % 256)).toUInt32)[k.toNat % 16]!
            | _ => .int 0)) := by
        refine Has.through_list hrng ?_
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨k, hk, rfl⟩
        let Ek : Env := { Ea with vars := Ea.vars ++ [.int k] }
        have hvar : Has a.definitions Ek (.var 0) (.int k) := Has.var (by simp [Ek, hEa])
        have hdiv : Has a.definitions Ek (.op .div (.var 0) (.num 16)) (.int (k / 16 : Nat)) :=
          hvar.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fdiv_nat])
        have hmod : Has a.definitions Ek (.op .mod (.var 0) (.num 16)) (.int (k % 16 : Nat)) :=
          hvar.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fmod_nat])
        have hP2 : Has a.definitions Ek (.param 2) (.int (s.reg r2 % 2 ^ 64 : Nat)) :=
          Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero])
        have hP3 : Has a.definitions Ek (.param 3) (.int (s.reg r3 % 2 ^ 64 : Nat)) :=
          Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero])
        have hblen : Has a.definitions Ek (.op .mod (.param 2) (.num 256)) (valU8 (UInt8.ofNat (s.reg r2 % 256))) := by
          refine hP2.op (Has.num 256) ?_
          simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]
          congr 2; simp
        have hflg : Has a.definitions Ek (.op .mod (.op .div (.param 2) (.num 256)) (.num 256))
            (valU8 (UInt8.ofNat ((s.reg r2 / 256) % 256))) := by
          have hd2 : Has a.definitions Ek (.op .div (.param 2) (.num 256)) (.int ((s.reg r2 % 2 ^ 64) / 256 : Nat)) :=
            hP2.op (Has.num 256) (by simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fdiv_nat])
          refine hd2.op (Has.num 256) ?_
          simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]
          congr 2; simp; omega
        have hctr : Has a.definitions Ek (.op .add (.param 3) (.op .div (.var 0) (.num 16)))
            (.int (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16)).toNat) := by
          refine hP3.op hdiv ?_
          simp only [Op.apply]
          have hlt64 : s.reg r3 % 2 ^ 64 + k / 16 < 2 ^ 64 := by
            have : k / 16 ≤ s.reg r5 / 16 := Nat.div_le_div_right (by omega)
            omega
          have hu : (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16)).toNat = s.reg r3 % 2 ^ 64 + k / 16 := by
            simp only [UInt64.toNat_add]
            have h3 : (UInt64.ofNat (s.reg r3)).toNat = s.reg r3 % 2 ^ 64 := rfl
            have hk16 : (UInt64.ofNat (k / 16)).toNat = (k / 16) % 2 ^ 64 := rfl
            rw [h3, hk16]; omega
          rw [hu]; norm_cast
        have hP0 : Has a.definitions Ek (.param 0) (valVec cvVec) :=
          Has.param (by simp only [Ek, hEa, List.getElem?_cons_zero, hcvEq])
        have hP1 : Has a.definitions Ek (.param 1) (valBytes blkL) :=
          Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hblkEq])
        have hxofRes := compress_xof_has hRotr hLe32 hG hRound hPerm hXof cvVec (by simp [blkL, memBytes])
          (UInt8.ofNat (s.reg r2 % 256)) (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16))
          (UInt8.ofNat ((s.reg r2 / 256) % 256)) hP0 hP1 hblen hctr hflg
        let resV := Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
            (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16))
            (UInt8.ofNat (s.reg r2 % 256)).toUInt32 (UInt8.ofNat ((s.reg r2 / 256) % 256)).toUInt32
        have hEl : element (resV.toList.map valU32) (.int (k % 16 : Nat)) = some (valU32 resV[k % 16]!) := by
          have hp : resV[k % 16]! = resV[k % 16] := getElem!_pos resV (k % 16) (Nat.mod_lt k (by decide))
          rw [hp]; exact elem_vec resV ⟨k % 16, Nat.mod_lt k (by decide)⟩
        refine hxofRes.index hmod ?_
        simpa [resV] using hEl
      have hValEq : Val.list (((List.range (s.reg r5)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k => valU32 (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
              (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k.toNat / 16))
              (UInt8.ofNat (s.reg r2 % 256)).toUInt32 (UInt8.ofNat ((s.reg r2 / 256) % 256)).toUInt32)[k.toNat % 16]!
          | _ => .int 0) =
          valWords ((List.range (s.reg r5)).map fun k =>
            (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
              (UInt64.ofNat (s.reg r3) + UInt64.ofNat (k / 16))
              (UInt8.ofNat (s.reg r2 % 256)).toUInt32 (UInt8.ofNat ((s.reg r2 / 256) % 256)).toUInt32)[k % 16]!) := by
        simp only [valWords, List.map_map, Function.comp_def, Int.toNat_natCast]
      rw [← hValEq]; exact hth
    have hres := hdstP.op (o := .eq) hspec rfl
    have heqBool := Has.unique hmem hres
    injection heqBool with hdec
    have hvalEq := of_decide_eq_true hdec.symm
    unfold valWords at hvalEq; injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, xofManyAvx512Proc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, xofManyAvx512Proc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl hafter.symm

/-- **Machine-code soundness for `xof_many_neon`** (AArch64 7-register ABI):
    any object file accepted by `Accord.verify` for `xof_many_neon` writes `len(dst) / 16`
    consecutive 64-byte XOF output blocks matching `Blake3.BLAKE3_COMPRESS` from `Blake3Spec.lean`. -/
theorem xof_many_neon_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {stack : Nat} {needs : List String} {kRotr kLe32 kG kRound kPerm kXof : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = xofManyNeonProc stack needs kXof)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hXof : a.definitions[kXof]? = some (compressXofDef kLe32 kRound kPerm)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let cvIn : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[0]!)) 8).toArray, by simp [memWords]⟩
              let blk := memBytes s.mem (s.reg (r[1]!)) 64
              let blen := UInt8.ofNat (s.reg (r[2]!))
              let ctr := UInt64.ofNat (s.reg (r[3]!))
              let flg := UInt8.ofNat (s.reg (r[4]!))
              let nwords := s.reg (r[6]!)
              memWords s'.mem (s.reg (r[5]!)) nwords =
                (List.range nwords).map fun k =>
                  (Blake3.BLAKE3_COMPRESS cvIn (Blake3.wordsLE ⟨blk.toArray⟩ 0 16)
                    (ctr + UInt64.ofNat (k / 16)) blen.toUInt32 flg.toUInt32)[k % 16]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem := heall _ (List.mem_cons_self (a := (xofManyNeonProc stack needs kXof).ensures[0]!))
  -- Note: x86-64 has only 6 argument registers, so `places` for 7-arg `xofManyNeonProc` is `none` on x86-64 (`arm = false`)!
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · exfalso; rw [harmB] at hafter; simp [Procedure.after, xofManyNeonProc, places, argRegs] at hafter
  · rw [harmB] at hafter
    simp [Procedure.after, xofManyNeonProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    have hcalledB : (xofManyNeonProc stack needs kXof).Called a.definitions true q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hctrBound : s.reg 3 % 2 ^ 64 + s.reg 6 / 16 < 2 ^ 64 := by
      have hreq := hcalledB.requires _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hbefore := hcalledB.values
      simp [Procedure.before, xofManyNeonProc, places, argRegs, valueAt, Kind.ofRegister] at hbefore
      have hP3 : Has a.definitions E (.param 3) (.int (s.reg 3 % 2 ^ 64 : Nat)) :=
        Has.param (by rw [← hbefore]; rfl)
      have hP5 : Has a.definitions E (.param 5) (valWords (memWords s.mem (s.reg 5) (s.reg 6))) :=
        Has.param (by rw [← hbefore]; simp [inMemory_u32])
      have hlen5 : Has a.definitions E (.len (.param 5)) (.int (s.reg 6)) := by
        simpa [valWords, memWords] using hP5.len
      have hdiv5 : Has a.definitions E (.op .div (.len (.param 5)) (.num 16)) (.int (s.reg 6 / 16 : Nat)) :=
        hlen5.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fdiv_nat])
      have hadd : Has a.definitions E (.op .add (.param 3) (.op .div (.len (.param 5)) (.num 16)))
          (.int (s.reg 3 % 2 ^ 64 + s.reg 6 / 16 : Nat)) :=
        hP3.op hdiv5 (by simp only [Op.apply]; norm_cast)
      have hpow : Has a.definitions E (.op .pow (.num 2) (.num 64)) (.int (2 ^ 64 : Nat)) :=
        (Has.num 2).op (Has.num 64) (by simp [Op.apply])
      have hlt := hadd.op (o := .lt) hpow rfl
      have heq := Has.unique hreq hlt
      injection heq with hd
      have := of_decide_eq_true hd.symm
      omega
    have hnw0 : ∀ i < 32, ¬ (xofManyNeonProc stack needs kXof).mayWrite true n s (s.reg 0 + i) := by
      intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 (some 8) (.unsigned 4) (s.reg 0) 32 rfl (by
          simp [Procedure.array, xofManyNeonProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [xofManyNeonProc, List.mem_singleton] at hk; subst hk
        have h0 : (xofManyNeonProc stack needs kXof).holds true s 0 (s.reg 0 + i) :=
          ⟨s.reg 0, 32, by simp [Procedure.array, xofManyNeonProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 5 (by simp [xofManyNeonProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, xofManyNeonProc] at hap
    have hnw1 : ∀ i < 64, ¬ (xofManyNeonProc stack needs kXof).mayWrite true n s (s.reg 1 + i) := by
      intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 64) (.unsigned 1) (s.reg 1) 64 rfl (by
          simp [Procedure.array, xofManyNeonProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [xofManyNeonProc, List.mem_singleton] at hk; subst hk
        have h1 : (xofManyNeonProc stack needs kXof).holds true s 1 (s.reg 1 + i) :=
          ⟨s.reg 1, 64, by simp [Procedure.array, xofManyNeonProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 5 (by simp [xofManyNeonProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, xofManyNeonProc] at hap
    have hcvS : memWords s'.mem (s.reg 0) 8 = memWords s.mem (s.reg 0) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg 0 + (i * 4 + k)) = s.mem (s.reg 0 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg 0 + (i * 4 + k)) (harmB ▸ hnw0 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    have hblkS : memBytes s'.mem (s.reg 1) 64 = memBytes s.mem (s.reg 1) 64 := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg 1 + i) (harmB ▸ hnw1 i (List.mem_range.mp hi))]
    let cvVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg 0) 8).toArray, by simp [memWords]⟩
    let blkL := memBytes s.mem (s.reg 1) 64
    have hcvEq : (Kind.unsigned 4).inMemory s'.mem (s.reg 0) 8 = valVec cvVec := by rw [inMemory_u32, hcvS]; rfl
    have hblkEq : (Kind.unsigned 1).inMemory s'.mem (s.reg 1) 64 = valBytes blkL := by rw [inMemory_u8, hblkS]
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg 5) (s.reg 6) = valWords (memWords s'.mem (s.reg 5) (s.reg 6)) :=
      inMemory_u32 s'.mem (s.reg 5) (s.reg 6)
    have hdstP : Has a.definitions Ea (.param 5) (valWords (memWords s'.mem (s.reg 5) (s.reg 6))) :=
      Has.param (by rw [← hafter]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])
    have hlenDst : Has a.definitions Ea (.len (.param 5)) (.int (s.reg 6)) := by
      simpa [valWords, memWords] using hdstP.len
    have hrng := Has.range_zero hlenDst
    have hspec : Has a.definitions Ea (.through .list (.op .range (.num 0) (.len (.param 5)))
        (.index (.use kXof (exprCons [
          .param 0, .param 1, .param 2,
          .op .add (.param 3) (.op .div (.var 0) (.num 16)),
          .param 4
        ])) (.op .mod (.var 0) (.num 16))))
        (valWords ((List.range (s.reg 6)).map fun k =>
          (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
            (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k / 16))
            (UInt8.ofNat (s.reg 2)).toUInt32 (UInt8.ofNat (s.reg 31)).toUInt32)[k % 16]!)) := by
      have hth : Has a.definitions Ea (.through .list (.op .range (.num 0) (.len (.param 5)))
          (.index (.use kXof (exprCons [
            .param 0, .param 1, .param 2,
            .op .add (.param 3) (.op .div (.var 0) (.num 16)),
            .param 4
          ])) (.op .mod (.var 0) (.num 16))))
          (.list (((List.range (s.reg 6)).map fun (k : Nat) => Val.int k).map fun v => match v with
            | .int k => valU32 (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
                (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k.toNat / 16))
                (UInt8.ofNat (s.reg 2)).toUInt32 (UInt8.ofNat (s.reg 31)).toUInt32)[k.toNat % 16]!
            | _ => .int 0)) := by
        refine Has.through_list hrng ?_
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx; rcases hx with ⟨k, hk, rfl⟩
        let Ek : Env := { Ea with vars := Ea.vars ++ [.int k] }
        have hvar : Has a.definitions Ek (.var 0) (.int k) := Has.var (by simp [Ek, ← hafter])
        have hdiv : Has a.definitions Ek (.op .div (.var 0) (.num 16)) (.int (k / 16 : Nat)) :=
          hvar.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fdiv_nat])
        have hmod : Has a.definitions Ek (.op .mod (.var 0) (.num 16)) (.int (k % 16 : Nat)) :=
          hvar.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fmod_nat])
        have hP0 : Has a.definitions Ek (.param 0) (valVec cvVec) :=
          Has.param (by simp only [Ek, ← hafter, List.getElem?_cons_zero, hcvEq])
        have hP1 : Has a.definitions Ek (.param 1) (valBytes blkL) :=
          Has.param (by simp only [Ek, ← hafter, List.getElem?_cons_succ, List.getElem?_cons_zero, hblkEq])
        have hP2 : Has a.definitions Ek (.param 2) (valU8 (UInt8.ofNat (s.reg 2))) :=
          Has.param (by simp only [Ek, ← hafter, List.getElem?_cons_succ, List.getElem?_cons_zero, valU8]; rfl)
        have hP3 : Has a.definitions Ek (.param 3) (.int (s.reg 3 % 2 ^ 64 : Nat)) :=
          Has.param (by simp only [Ek, ← hafter, List.getElem?_cons_succ, List.getElem?_cons_zero]; rfl)
        have hP4 : Has a.definitions Ek (.param 4) (valU8 (UInt8.ofNat (s.reg 31))) :=
          Has.param (by simp only [Ek, ← hafter, List.getElem?_cons_succ, List.getElem?_cons_zero, valU8]; rfl)
        have hctr : Has a.definitions Ek (.op .add (.param 3) (.op .div (.var 0) (.num 16)))
            (.int (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k / 16)).toNat) := by
          refine hP3.op hdiv ?_
          simp only [Op.apply]
          have hlt64 : s.reg 3 % 2 ^ 64 + k / 16 < 2 ^ 64 := by
            have : k / 16 ≤ s.reg 6 / 16 := Nat.div_le_div_right (by omega)
            omega
          have hu : (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k / 16)).toNat = s.reg 3 % 2 ^ 64 + k / 16 := by
            simp only [UInt64.toNat_add]
            have h3 : (UInt64.ofNat (s.reg 3)).toNat = s.reg 3 % 2 ^ 64 := rfl
            have hk16 : (UInt64.ofNat (k / 16)).toNat = (k / 16) % 2 ^ 64 := rfl
            rw [h3, hk16]; omega
          rw [hu]; norm_cast
        have hxofRes := compress_xof_has hRotr hLe32 hG hRound hPerm hXof cvVec (by simp [blkL, memBytes])
          (UInt8.ofNat (s.reg 2)) (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k / 16))
          (UInt8.ofNat (s.reg 31)) hP0 hP1 hP2 hctr hP4
        let resV := Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
            (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k / 16))
            (UInt8.ofNat (s.reg 2)).toUInt32 (UInt8.ofNat (s.reg 31)).toUInt32
        have hEl : element (resV.toList.map valU32) (.int (k % 16 : Nat)) = some (valU32 resV[k % 16]!) := by
          have hp : resV[k % 16]! = resV[k % 16] := getElem!_pos resV (k % 16) (Nat.mod_lt k (by decide))
          rw [hp]; exact elem_vec resV ⟨k % 16, Nat.mod_lt k (by decide)⟩
        refine hxofRes.index hmod ?_
        simpa [resV] using hEl
      have hValEq : Val.list (((List.range (s.reg 6)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k => valU32 (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
              (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k.toNat / 16))
              (UInt8.ofNat (s.reg 2)).toUInt32 (UInt8.ofNat (s.reg 31)).toUInt32)[k.toNat % 16]!
          | _ => .int 0) =
          valWords ((List.range (s.reg 6)).map fun k =>
            (Blake3.BLAKE3_COMPRESS cvVec (Blake3.wordsLE ⟨blkL.toArray⟩ 0 16)
              (UInt64.ofNat (s.reg 3) + UInt64.ofNat (k / 16))
              (UInt8.ofNat (s.reg 2)).toUInt32 (UInt8.ofNat (s.reg 31)).toUInt32)[k % 16]!) := by
        simp only [valWords, List.map_map, Function.comp_def, Int.toNat_natCast]
      rw [← hValEq]; exact hth
    have hres := hdstP.op (o := .eq) hspec rfl
    have heqBool := Has.unique hmem hres
    injection heqBool with hdec
    have hvalEq := of_decide_eq_true hdec.symm
    unfold valWords at hvalEq; injection hvalEq with hlistEq
    simpa [argRegs] using valWords_inj hlistEq

/-- Full 1 KiB (16-block) BLAKE3 root chunk hash specification in terms of `Blake3.BLAKE3_COMPRESS`:
    block 0 sets `CHUNK_START` (`flg ||| 1`), blocks 1..14 use `flg`, block 15 sets
    `CHUNK_END | ROOT` (`flg ||| 10`), all at counter `0`. -/
def chunkRootSpec (key : Vector UInt32 8) (chunk : List UInt8) (flg : UInt8) : Vector UInt32 8 :=
  let c0 := Blake3.first8 (Blake3.BLAKE3_COMPRESS key
    (Blake3.wordsLE ⟨(chunk.take 64).toArray⟩ 0 16) 0 64 (flg ||| 1).toUInt32)
  let c14 := chainSpec c0 (chunk.drop 64) 14 0 flg flg
  Blake3.first8 (Blake3.BLAKE3_COMPRESS c14
    (Blake3.wordsLE ⟨((chunk.drop 960).take 64).toArray⟩ 0 16) 0 64 (flg ||| 10).toUInt32)

/-- One transposed SIMD step across `w` independent chunk roots at counter `0` (`w = 8` NEON or `w = 16` AVX-512). -/
def stepRDef (w : Nat) (kCv : Nat) : Definition where
  params := [.list (some (8 * w)) (.unsigned 4), .list (some (1024 * (w - 1) + 64)) (.unsigned 1), .unsigned 1]
  body := .through .list (.op .range (.num 0) (.num (8 * w)))
    (.index (.use kCv (exprCons [
      .list (exprCons [
        .index (.param 0) (.op .mod (.var 0) (.num w)),
        .index (.param 0) (.op .add (.num w) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (2 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (3 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (4 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (5 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (6 * w)) (.op .mod (.var 0) (.num w))),
        .index (.param 0) (.op .add (.num (7 * w)) (.op .mod (.var 0) (.num w)))
      ]),
      .index (.param 1) (.op .range
        (.op .mul (.num 1024) (.op .mod (.var 0) (.num w)))
        (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64))),
      .num 64, .num 0, .param 2
    ])) (.op .div (.var 0) (.num w)))

/-- Recursive middle-blocks chaining (`b = 0..14`) at counter `0` in transposed `w`-lane layout. -/
def chainRDef (w : Nat) (kStep kChain : Nat) : Definition where
  params := [.list (some (8 * w)) (.unsigned 4), .list (some (1024 * w)) (.unsigned 1), .int, .unsigned 1]
  requires := [.op .le (.op .mul (.num 64) (.param 2)) (.num 896), .op .le (.num 0) (.param 2)]
  body := .ite (.op .eq (.param 2) (.num 0)) (.param 0)
    (.use kStep (exprCons [
      .use kChain (exprCons [.param 0, .param 1, .op .sub (.param 2) (.num 1), .param 3]),
      .index (.param 1) (.op .range
        (.op .mul (.num 64) (.param 2))
        (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64)))),
      .param 3
    ]))

/-- Final lane-order output of `w` independent 1 KiB chunk roots (`chunk_roots8_out` / `chunk_roots16_out`).
    `ord := true` puts `[t1, t0, t]` (`chunk_roots16_out`); `ord := false` puts `[t, t1, t0]` (`chunk_roots8_out`),
    matching alphabetical order of canonical `where`-binding hashes. -/
def chunkRootsOutDef (w : Nat) (ord : Bool) (kBcast kStep kChain : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some (1024 * w)) (.unsigned 1), .unsigned 1]
  names :=
    let i0 : Nat := if ord then 1 else 2
    let it : Nat := if ord then 2 else 0
    let e0 := .use kStep (exprCons [
      .use kBcast (exprCons [.param 0]),
      .index (.param 1) (.op .range (.num 0) (.num (1024 * (w - 1) + 64))),
      .op .bitor (.param 2) (.num 1)
    ])
    let eChain := .use kChain (exprCons [.here i0, .param 1, .num 14, .param 2])
    let eLast := .use kStep (exprCons [
      .here it,
      .index (.param 1) (.op .range (.num 960) (.num (1024 * w))),
      .op .bitor (.param 2) (.num 10)
    ])
    if ord then [eLast, e0, eChain] else [eChain, eLast, e0]
  body := .through .list (.op .range (.num 0) (.num (8 * w)))
    (.index (.here (if ord then 0 else 1)) (.op .add (.op .mul (.num w) (.op .mod (.var 0) (.num 8))) (.op .div (.var 0) (.num 8))))

/-- Canonical contract of `hash_W_chunk_roots` (`w = 8` NEON or `w = 16` AVX-512). -/
def hashChunkRootsProc (w stack : Nat) (needs : List String) (kOut : Nat) : Procedure where
  takes := [.list (some (1024 * w)) (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 1, .list (some (8 * w)) (.unsigned 4)]
  mayChange := [3]
  mayReveal := some [.param 2]
  stack := stackExpr stack
  needs := needs
  ensures := [.op .eq (.param 3) (.use kOut (exprCons [.param 1, .param 0, .param 2]))]

theorem stepR_has {defs : List Definition} {E : Env} {w kRotr kLe32 kG kRound kPerm kCv kStep : Nat}
    (hw : 0 < w)
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hStep : defs[kStep]? = some (stepRDef w kCv))
    (lanes : Nat → Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * (w - 1) + 64)
    (flg : UInt8)
    {eCv eSrc eFlg : Expr}
    (hCvIn : Has defs E eCv (valWords (transposedLanes w lanes)))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kStep (exprCons [eCv, eSrc, eFlg]))
      (valWords (transposedLanes w fun j =>
        Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
          (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
          0 64 flg.toUInt32))) := by
  have hargs : Has defs E (exprCons [eCv, eSrc, eFlg])
      (.list [valWords (transposedLanes w lanes), valBytes src, valU8 flg]) :=
    hCvIn.cons (hSrcIn.cons (hFlgIn.cons Has.nil))
  refine Has.use hStep hargs rfl ?_ (by intro r hr; simp [stepRDef] at hr) ?_
  · intro p hp
    simp only [stepRDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_words_fixed (transposedLanes_len w lanes)
    · exact has_bytes_fixed hsrcLen
    · exact has_u8 flg
  · let E' : Env := { params := [valWords (transposedLanes w lanes), valBytes src, valU8 flg], names := [] }
    have hrange := Has.range_zero (defs := defs) (E := E') (Has.num (8 * w))
    have hthrough : Has defs E' (stepRDef w kCv).body
        (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k =>
            let j := k.toNat % w
            let i := k.toNat / w
            valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
              (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
              0 64 flg.toUInt32))[i]!
          | _ => .int 0)) := by
      refine Has.through_list hrange ?_
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩
      let Ek : Env := { E' with vars := E'.vars ++ [.int k] }
      have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E'])
      have hmod : Has defs Ek (.op .mod (.var 0) (.num w)) (.int (k % w : Nat)) := by
        refine hvar.op (Has.num w) ?_; simp only [Op.apply, show (0 : Int) < (w : Nat) by omega, ite_true, fmod_nat]
      have hdiv : Has defs Ek (.op .div (.var 0) (.num w)) (.int (k / w : Nat)) := by
        refine hvar.op (Has.num w) ?_; simp only [Op.apply, show (0 : Int) < (w : Nat) by omega, ite_true, fdiv_nat]
      let j := k % w
      have hj : j < w := Nat.mod_lt k hw
      have hi : k / w < 8 := Nat.div_lt_of_lt_mul (by omega)
      have hcvP : Has defs Ek (.param 0) (valWords (transposedLanes w lanes)) := Has.param (by simp [Ek, E'])
      have hlaneIdx : ∀ (row : Nat) (hrow : row < 8),
          Has defs Ek (.index (.param 0) (if row = 0 then .op .mod (.var 0) (.num w) else .op .add (.num (row * w)) (.op .mod (.var 0) (.num w))))
            (valU32 (lanes j)[row]!) := by
        intro row hrow
        have hidxExpr : Has defs Ek (if row = 0 then .op .mod (.var 0) (.num w) else .op .add (.num (row * w)) (.op .mod (.var 0) (.num w)))
            (.int (row * w + j : Nat)) := by
          by_cases h0 : row = 0
          · subst h0; simp only [ite_true, Nat.zero_mul, Nat.zero_add]; exact hmod
          · simp only [h0, ite_false]
            exact (Has.num (row * w)).op hmod (by simp only [Op.apply]; norm_cast)
        refine hcvP.index hidxExpr ?_
        simp only [element, show (0 : Int) ≤ (row * w + j : Nat) by omega, ite_true, Int.toNat_natCast]
        have hlt : row * w + j < (transposedLanes w lanes).length := by
          rw [transposedLanes_len]
          have h1 : row * w + j < (row + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (row + 1) * w ≤ 8 * w := Nat.mul_le_mul_right w (by omega)
          omega
        rw [valWords_getElem? _ _ hlt]
        simp only [transposedLanes, List.getElem_map, List.getElem_range]
        have hrm : (row * w + j) % w = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hrd : (row * w + j) / w = row := by
          rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
        rw [hrm, hrd]
      have hcvList : Has defs Ek (.list (exprCons [
          .index (.param 0) (.op .mod (.var 0) (.num w)),
          .index (.param 0) (.op .add (.num w) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (2 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (3 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (4 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (5 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (6 * w)) (.op .mod (.var 0) (.num w))),
          .index (.param 0) (.op .add (.num (7 * w)) (.op .mod (.var 0) (.num w)))
        ])) (valVec (lanes j)) := by
        have h0 := hlaneIdx 0 (by omega); have h1 := hlaneIdx 1 (by omega)
        have h2 := hlaneIdx 2 (by omega); have h3 := hlaneIdx 3 (by omega)
        have h4 := hlaneIdx 4 (by omega); have h5 := hlaneIdx 5 (by omega)
        have h6 := hlaneIdx 6 (by omega); have h7 := hlaneIdx 7 (by omega)
        simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
          show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide,
          show (6 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 0 by decide, ite_false, Nat.one_mul] at h0 h1 h2 h3 h4 h5 h6 h7
        have hall := Has.list (h0.cons (h1.cons (h2.cons (h3.cons (h4.cons (h5.cons (h6.cons (h7.cons Has.nil))))))))
        have hvec8 : (lanes j).toList = [(lanes j)[0]!, (lanes j)[1]!, (lanes j)[2]!, (lanes j)[3]!,
            (lanes j)[4]!, (lanes j)[5]!, (lanes j)[6]!, (lanes j)[7]!] := by
          apply List.ext_getElem; · simp
          · intro t ht _; have ht8 : t < 8 := by simpa using ht
            match t, ht8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
        have hveq : valVec (lanes j) = Val.list [valU32 (lanes j)[0]!, valU32 (lanes j)[1]!, valU32 (lanes j)[2]!, valU32 (lanes j)[3]!,
            valU32 (lanes j)[4]!, valU32 (lanes j)[5]!, valU32 (lanes j)[6]!, valU32 (lanes j)[7]!] := by
          simp [valVec, valWords, hvec8]
        rw [hveq]; exact hall
      have hsrcP : Has defs Ek (.param 1) (valBytes src) := Has.param (by simp [Ek, E'])
      have hlo : Has defs Ek (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.int (1024 * j : Nat)) :=
        (Has.num 1024).op hmod (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs Ek (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64))
          (.int (1024 * j + 64 : Nat)) :=
        hlo.op (Has.num 64) (by simp only [Op.apply]; norm_cast)
      have hfit : 1024 * j + 64 ≤ src.length := by
        rw [hsrcLen]
        have : j ≤ w - 1 := by omega
        omega
      have hblk : Has defs Ek (.index (.param 1) (.op .range
          (.op .mul (.num 1024) (.op .mod (.var 0) (.num w)))
          (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64))))
          (valBytes ((src.drop (1024 * j)).take 64)) := by
        have hrng : Has defs Ek (.op .range
            (.op .mul (.num 1024) (.op .mod (.var 0) (.num w)))
            (.op .add (.op .mul (.num 1024) (.op .mod (.var 0) (.num w))) (.num 64)))
            (.list ((List.range ((1024 * j + 64) - 1024 * j)).map fun (t : Nat) => .int ((1024 * j : Nat) + t))) := by
          refine hlo.op hhi ?_
          simp only [Op.apply]
          have : ((1024 * j + 64 : Nat) : Int) - ((1024 * j : Nat) : Int) = ((1024 * j + 64 - 1024 * j : Nat) : Int) := by omega
          rw [this, Int.toNat_natCast]
        have hd : 1024 * j + 64 - 1024 * j = 64 := by omega
        have hr := hsrcP.index hrng (slice_bytes (by omega) hfit)
        rwa [hd] at hr
      have hblkLen : ((src.drop (1024 * j)).take 64).length = 64 := by simp; omega
      have hcvRes := compress_cv_has hRotr hLe32 hG hRound hPerm hCv (lanes j) hblkLen
        (64 : UInt8) (0 : UInt64) flg hcvList hblk (Has.num 64) (Has.num 0)
        (Has.param (E := Ek) (k := 2) (by simp [Ek, E']))
      let resV := Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
        (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16) 0 64 flg.toUInt32)
      have hEl : element (resV.toList.map valU32) (.int (k / w : Nat)) = some (valU32 resV[k / w]!) := by
        have hp : resV[k / w]! = resV[k / w] := getElem!_pos resV (k / w) hi
        rw [hp]; exact elem_vec resV ⟨k / w, hi⟩
      refine hcvRes.index hdiv ?_
      simpa [resV, j, Int.toNat_natCast] using hEl
    have hValEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k =>
          let j := k.toNat % w
          let i := k.toNat / w
          valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
            (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
            0 64 flg.toUInt32))[i]!
        | _ => .int 0) =
        valWords (transposedLanes w fun j =>
          Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
            (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
            0 64 flg.toUInt32)) := by
      simp only [valWords, transposedLanes, List.map_map, Function.comp_def, Int.toNat_natCast]
    rw [← hValEq]; exact hthrough

theorem chainR_has {defs : List Definition} {w kRotr kLe32 kG kRound kPerm kCv kStep kChain : Nat}
    (hw : 0 < w)
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hStep : defs[kStep]? = some (stepRDef w kCv))
    (hChain : defs[kChain]? = some (chainRDef w kStep kChain))
    (init : Nat → Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * w)
    (flg : UInt8) :
    ∀ (b : Nat) (_hb : b ≤ 14) {E : Env} {eCv eSrc eb eFlg : Expr},
      Has defs E eCv (valWords (transposedLanes w init)) →
      Has defs E eSrc (valBytes src) →
      Has defs E eb (.int b) →
      Has defs E eFlg (valU8 flg) →
      Has defs E (.use kChain (exprCons [eCv, eSrc, eb, eFlg]))
        (valWords (transposedLanes w fun j =>
          chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b 0 flg flg)) := by
  intro b
  induction b with
  | zero =>
    intro _ E eCv eSrc eb eFlg hCvIn hSrcIn hbIn hFlgIn
    have hargs : Has defs E (exprCons [eCv, eSrc, eb, eFlg])
        (.list [valWords (transposedLanes w init), valBytes src, .int 0, valU8 flg]) :=
      hCvIn.cons (hSrcIn.cons (hbIn.cons (hFlgIn.cons Has.nil)))
    refine Has.use hChain hargs rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainRDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact has_words_fixed (transposedLanes_len w init)
      · exact has_bytes_fixed hsrcLen
      · simp [Kind.has]
      · exact has_u8 flg
    · intro r hr
      let E0 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int 0, valU8 flg], names := [] }
      simp only [chainRDef, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hmul : Has defs E0 (.op .mul (.num 64) (.param 2)) (.int 0) :=
          (Has.num 64).op (Has.param (E := E0) (k := 2) rfl) rfl
        exact hmul.op (Has.num 896) (by decide)
      · exact (Has.num 0).op (Has.param (E := E0) (k := 2) rfl) (by decide)
    · let E0 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int 0, valU8 flg], names := [] }
      have hc : Has defs E0 (.op .eq (.param 2) (.num 0)) (.bool true) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 0) (by decide)
      exact Has.ite hc (Has.param (E := E0) (k := 0) rfl)
  | succ b ih =>
    intro _hb E eCv eSrc eb eFlg hCvIn hSrcIn hbIn hFlgIn
    have hargs : Has defs E (exprCons [eCv, eSrc, eb, eFlg])
        (.list [valWords (transposedLanes w init), valBytes src, .int (b + 1 : Nat), valU8 flg]) :=
      hCvIn.cons (hSrcIn.cons (hbIn.cons (hFlgIn.cons Has.nil)))
    refine Has.use hChain hargs rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainRDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact has_words_fixed (transposedLanes_len w init)
      · exact has_bytes_fixed hsrcLen
      · simp [Kind.has]
      · exact has_u8 flg
    · intro r hr
      let E1 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int (b + 1 : Nat), valU8 flg], names := [] }
      simp only [chainRDef, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have hmul : Has defs E1 (.op .mul (.num 64) (.param 2)) (.int ((64 * (b + 1) : Nat) : Int)) :=
          (Has.num 64).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
        exact hmul.op (Has.num 896) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
      · exact (Has.num 0).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
    · let E1 : Env := { params := [valWords (transposedLanes w init), valBytes src, .int (b + 1 : Nat), valU8 flg], names := [] }
      have hne : Has defs E1 (.op .eq (.param 2) (.num 0)) (.bool false) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 0) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hne ?_
      have hsub : Has defs E1 (.op .sub (.param 2) (.num 1)) (.int b) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
      have hrec := ih (by omega) (Has.param (E := E1) (k := 0) rfl) (Has.param (E := E1) (k := 1) rfl)
        hsub (Has.param (E := E1) (k := 3) rfl)
      have hlo : Has defs E1 (.op .mul (.num 64) (.param 2)) (.int (64 * (b + 1) : Nat)) :=
        (Has.num 64).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs E1 (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64)))
          (.int (64 * (b + 1) + (1024 * (w - 1) + 64) : Nat)) :=
        hlo.op (Has.num (1024 * (w - 1) + 64)) (by simp only [Op.apply]; norm_cast)
      have hfit : 64 * (b + 1) + (1024 * (w - 1) + 64) ≤ src.length := by rw [hsrcLen]; omega
      have hslice : Has defs E1 (.index (.param 1) (.op .range
          (.op .mul (.num 64) (.param 2))
          (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64)))))
          (valBytes ((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64))) := by
        have hrng : Has defs E1 (.op .range (.op .mul (.num 64) (.param 2))
            (.op .add (.op .mul (.num 64) (.param 2)) (.num (1024 * (w - 1) + 64))))
            (.list ((List.range ((64 * (b + 1) + (1024 * (w - 1) + 64)) - 64 * (b + 1))).map
              fun (t : Nat) => .int ((64 * (b + 1) : Nat) + t))) := by
          refine hlo.op hhi ?_
          simp only [Op.apply]
          have : ((64 * (b + 1) + (1024 * (w - 1) + 64) : Nat) : Int) - ((64 * (b + 1) : Nat) : Int) =
              ((64 * (b + 1) + (1024 * (w - 1) + 64) - 64 * (b + 1) : Nat) : Int) := by omega
          rw [this, Int.toNat_natCast]
        have hd : (64 * (b + 1) + (1024 * (w - 1) + 64)) - 64 * (b + 1) = 1024 * (w - 1) + 64 := by omega
        have hr := (Has.param (E := E1) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
        rwa [hd] at hr
      have hslLen : ((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)).length = 1024 * (w - 1) + 64 := by
        simp; omega
      have hst := stepR_has hw hRotr hLe32 hG hRound hPerm hCv hStep
        (fun j => chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b 0 flg flg)
        ((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)) hslLen flg
        hrec hslice (Has.param (E := E1) (k := 3) rfl)
      have hLaneEq : transposedLanes w (fun j =>
            Blake3.first8 (Blake3.BLAKE3_COMPRESS
              (chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b 0 flg flg)
              (Blake3.wordsLE ⟨((((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)).drop (1024 * j)).take 64).toArray⟩ 0 16)
              0 64 flg.toUInt32)) =
          transposedLanes w (fun j =>
            chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) (b + 1) 0 flg flg) := by
        simp only [transposedLanes]
        apply List.map_congr_left
        intro k hk
        have hj_lt : k % w < w := Nat.mod_lt k hw
        have hblkEq : (((src.drop (64 * (b + 1))).take (1024 * (w - 1) + 64)).drop (1024 * (k % w))).take 64 =
            (((src.drop (1024 * (k % w) + 64)).take 960).drop (64 * b)).take 64 := by
          rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
          have h1 : 64 * (b + 1) + 1024 * (k % w) = 1024 * (k % w) + 64 + 64 * b := by omega
          have h2 : min 64 (1024 * (w - 1) + 64 - 1024 * (k % w)) = 64 := by
            have : k % w ≤ w - 1 := by omega
            omega
          have h3 : min 64 (960 - 64 * b) = 64 := by omega
          rw [h1, h2, h3]
        simp only [chainSpec, ite_self, hblkEq]
      rw [← hLaneEq]; exact hst

/-- **Transposed multi-lane chunk-roots specification equals `w` independent full 1 KiB `chunkRootSpec` calls**:
    `chunk_rootsW_out(key, src, flags)` (`w = 8` NEON or `w = 16` AVX-512) evaluates to the flat `8 * w` words of
    `chunkRootSpec key (src[1024*j..1024*(j+1)]) flags` for `j = 0..w-1`. -/
theorem chunkRootsOut_has {defs : List Definition} {E : Env} {w : Nat} {ord : Bool}
    {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChain kOut : Nat}
    (hw : 0 < w)
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : defs[kBcast]? = some (bcastDef w))
    (hStep : defs[kStep]? = some (stepRDef w kCv))
    (hChain : defs[kChain]? = some (chainRDef w kStep kChain))
    (hOut : defs[kOut]? = some (chunkRootsOutDef w ord kBcast kStep kChain))
    (key : Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 1024 * w)
    (flg : UInt8)
    {eKey eSrc eFlg : Expr}
    (hKeyIn : Has defs E eKey (valVec key))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kOut (exprCons [eKey, eSrc, eFlg]))
      (valWords ((List.range (8 * w)).map fun k =>
        (chunkRootSpec key ((src.drop (1024 * (k / 8))).take 1024) flg)[k % 8]!)) := by
  have hargs : Has defs E (exprCons [eKey, eSrc, eFlg])
      (.list [valVec key, valBytes src, valU8 flg]) :=
    hKeyIn.cons (hSrcIn.cons (hFlgIn.cons Has.nil))
  refine Has.use hOut hargs rfl ?_ (by intro r hr; simp [chunkRootsOutDef] at hr) ?_
  · intro p hp
    simp only [chunkRootsOutDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed hsrcLen
    · exact has_u8 flg
  let E0 : Env := { params := [valVec key, valBytes src, valU8 flg], names := (chunkRootsOutDef w ord kBcast kStep kChain).names }
  have hS0 : Has defs E0 (.index (.param 1) (.op .range (.num 0) (.num (1024 * (w - 1) + 64))))
      (valBytes (src.take (1024 * (w - 1) + 64))) := by
    have hfit : 1024 * (w - 1) + 64 ≤ src.length := by rw [hsrcLen]; omega
    have hrng : Has defs E0 (.op .range (.num 0) (.num (1024 * (w - 1) + 64)))
        (.list ((List.range ((1024 * (w - 1) + 64) - 0)).map fun (t : Nat) => .int ((0 : Nat) + t))) := by
      refine (Has.num 0).op (Has.num (1024 * (w - 1) + 64)) ?_
      simp only [Op.apply, Nat.sub_zero]
      have hsub0 : ((1024 * (w - 1) + 64 : Nat) : Int) - ((0 : Nat) : Int) = ((1024 * (w - 1) + 64 : Nat) : Int) := by omega
      rw [hsub0, Int.toNat_natCast]
    have hP1 : Has defs E0 (.param 1) (valBytes src) := Has.param (E := E0) (k := 1) rfl
    simpa using hP1.index hrng (slice_bytes (by omega) hfit)
  have hf1 : Has defs E0 (.op .bitor (.param 2) (.num 1)) (valU8 (flg ||| 1)) := by
    have hP2 : Has defs E0 (.param 2) (valU8 flg) := Has.param (E := E0) (k := 2) rfl
    refine hP2.op (Has.num 1) ?_
    simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, Int.toNat_natCast]; rfl
  let lanes0 : Nat → Vector UInt32 8 := fun j =>
    Blake3.first8 (Blake3.BLAKE3_COMPRESS key
      (Blake3.wordsLE ⟨(((src.take (1024 * (w - 1) + 64)).drop (1024 * j)).take 64).toArray⟩ 0 16)
      0 64 (flg ||| 1).toUInt32)
  have ht0 : Has defs E0 (.here (if ord then 1 else 2)) (valWords (transposedLanes w lanes0)) := by
    refine Has.here (E := E0) (k := if ord then 1 else 2) (by cases ord <;> rfl) ?_
    exact stepR_has hw hRotr hLe32 hG hRound hPerm hCv hStep (fun _ => key)
      (src.take (1024 * (w - 1) + 64)) (by simp; omega) (flg ||| 1)
      (bcast_has hBcast key (Has.param (E := E0) (k := 0) rfl)) hS0 hf1
  let lanes1 : Nat → Vector UInt32 8 := fun j =>
    chainSpec (lanes0 j) ((src.drop (1024 * j + 64)).take 960) 14 0 flg flg
  have ht1 : Has defs E0 (.here (if ord then 2 else 0)) (valWords (transposedLanes w lanes1)) := by
    have he1 : E0.names[if ord then 2 else 0]? = some (.use kChain (exprCons [
        .here (if ord then 1 else 2), .param 1, .num 14, .param 2
      ])) := by cases ord <;> rfl
    refine Has.here (E := E0) (k := if ord then 2 else 0) he1 ?_
    exact chainR_has hw hRotr hLe32 hG hRound hPerm hCv hStep hChain lanes0 src hsrcLen flg
      14 (by omega) ht0 (Has.param (E := E0) (k := 1) rfl) (Has.num 14) (Has.param (E := E0) (k := 2) rfl)
  have hS2 : Has defs E0 (.index (.param 1) (.op .range (.num 960) (.num (1024 * w))))
      (valBytes ((src.drop 960).take (1024 * (w - 1) + 64))) := by
    have hfit : 1024 * w ≤ src.length := by rw [hsrcLen]; omega
    have hle : 960 ≤ 1024 * w := by omega
    have hsub : 1024 * w - 960 = 1024 * (w - 1) + 64 := by omega
    have hrng : Has defs E0 (.op .range (.num 960) (.num (1024 * w)))
        (.list ((List.range (1024 * w - 960)).map fun (t : Nat) => .int ((960 : Nat) + t))) := by
      refine (Has.num 960).op (Has.num (1024 * w)) ?_
      simp only [Op.apply]
      have : ((1024 * w : Nat) : Int) - ((960 : Nat) : Int) = ((1024 * w - 960 : Nat) : Int) := by omega
      rw [this, Int.toNat_natCast]
    have hP1 : Has defs E0 (.param 1) (valBytes src) := Has.param (E := E0) (k := 1) rfl
    have h := hP1.index hrng (slice_bytes hle hfit)
    rwa [hsub] at h
  have hf10 : Has defs E0 (.op .bitor (.param 2) (.num 10)) (valU8 (flg ||| 10)) := by
    have hP2 : Has defs E0 (.param 2) (valU8 flg) := Has.param (E := E0) (k := 2) rfl
    refine hP2.op (Has.num 10) ?_
    simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, Int.toNat_natCast]; rfl
  let lanes2 : Nat → Vector UInt32 8 := fun j =>
    Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes1 j)
      (Blake3.wordsLE ⟨((((src.drop 960).take (1024 * (w - 1) + 64)).drop (1024 * j)).take 64).toArray⟩ 0 16)
      0 64 (flg ||| 10).toUInt32)
  have ht2 : Has defs E0 (.here (if ord then 0 else 1)) (valWords (transposedLanes w lanes2)) := by
    have he2 : E0.names[if ord then 0 else 1]? = some (.use kStep (exprCons [
        .here (if ord then 2 else 0),
        .index (.param 1) (.op .range (.num 960) (.num (1024 * w))),
        .op .bitor (.param 2) (.num 10)
      ])) := by cases ord <;> rfl
    refine Has.here (E := E0) (k := if ord then 0 else 1) he2 ?_
    exact stepR_has hw hRotr hLe32 hG hRound hPerm hCv hStep lanes1
      ((src.drop 960).take (1024 * (w - 1) + 64)) (by simp; omega) (flg ||| 10)
      ht1 hS2 hf10
  have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num (8 * w))
  have hthrough : Has defs E0 (chunkRootsOutDef w ord kBcast kStep kChain).body
      (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 (chunkRootSpec key ((src.drop (1024 * (k.toNat / 8))).take 1024) flg)[k.toNat % 8]!
        | _ => .int 0)) := by
    refine Has.through_list hrange ?_
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
    have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
    have hmod : Has defs Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
    have hdiv : Has defs Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
    have hmul : Has defs Ek (.op .mul (.num w) (.op .mod (.var 0) (.num 8))) (.int (w * (k % 8) : Nat)) :=
      (Has.num w).op hmod (by simp only [Op.apply]; norm_cast)
    have hidx : Has defs Ek (.op .add (.op .mul (.num w) (.op .mod (.var 0) (.num 8))) (.op .div (.var 0) (.num 8)))
        (.int (w * (k % 8) + k / 8 : Nat)) :=
      hmul.op hdiv (by simp only [Op.apply]; norm_cast)
    have ht2k : Has defs Ek (.here (if ord then 0 else 1)) (valWords (transposedLanes w lanes2)) := by
      obtain ⟨F, hF⟩ := ht2
      cases F with
      | zero => simp [eval] at hF
      | succ F' => exact ⟨F' + 1, by simpa [eval, Ek, E0] using hF⟩
    refine ht2k.index hidx ?_
    simp only [element, show (0 : Int) ≤ (w * (k % 8) + k / 8 : Nat) by omega, ite_true, Int.toNat_natCast]
    have hj : k / 8 < w := by omega
    have hlt : w * (k % 8) + k / 8 < (transposedLanes w lanes2).length := by
      rw [transposedLanes_len]
      have h1 : w * (k % 8) + k / 8 < w * (k % 8 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : w * (k % 8 + 1) ≤ w * 8 := Nat.mul_le_mul_left w (by omega)
      omega
    rw [valWords_getElem? _ _ hlt]
    simp only [transposedLanes, List.getElem_map, List.getElem_range]
    have hrm : (w * (k % 8) + k / 8) % w = k / 8 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hrd : (w * (k % 8) + k / 8) / w = k % 8 := by
      rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
    rw [hrm, hrd]
    have hlaneEq : lanes2 (k / 8) = chunkRootSpec key ((src.drop (1024 * (k / 8))).take 1024) flg := by
      have hjle : k / 8 ≤ w - 1 := by omega
      have h0eq : ((src.take (1024 * (w - 1) + 64)).drop (1024 * (k / 8))).take 64 =
          ((src.drop (1024 * (k / 8))).take 1024).take 64 := by
        rw [List.drop_take, List.take_take, List.take_take]
        have a1 : min 64 (1024 * (w - 1) + 64 - 1024 * (k / 8)) = 64 := by omega
        have a2 : min 64 1024 = 64 := by decide
        rw [a1, a2]
      have h1eq : (src.drop (1024 * (k / 8) + 64)).take 960 =
          ((src.drop (1024 * (k / 8))).take 1024).drop 64 := by
        rw [List.drop_take, List.drop_drop]
      have h2eq : (((src.drop 960).take (1024 * (w - 1) + 64)).drop (1024 * (k / 8))).take 64 =
          (((src.drop (1024 * (k / 8))).take 1024).drop 960).take 64 := by
        rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
        rw [Nat.add_comm 960 (1024 * (k / 8))]
        have a1 : min 64 (1024 * (w - 1) + 64 - 1024 * (k / 8)) = 64 := by omega
        have a2 : min 64 (1024 - 960) = 64 := by decide
        rw [a1, a2]
      simp only [lanes2, lanes1, lanes0, chunkRootSpec, h0eq, h1eq, h2eq]
    simpa [Int.toNat_natCast] using congrArg (fun v : Vector UInt32 8 => some (valU32 v[k % 8]!)) hlaneEq
  have hValEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
      | .int k => valU32 (chunkRootSpec key ((src.drop (1024 * (k.toNat / 8))).take 1024) flg)[k.toNat % 8]!
      | _ => .int 0) =
      valWords ((List.range (8 * w)).map fun k =>
        (chunkRootSpec key ((src.drop (1024 * (k / 8))).take 1024) flg)[k % 8]!) := by
    simp only [valWords, List.map_map, Function.comp_def, Int.toNat_natCast]
  rw [← hValEq]; exact hthrough

/-- **Machine-code soundness for `hash_W_chunk_roots` (`w = 8` NEON or `w = 16` AVX-512)**:
    any object file accepted by `Accord.verify` for `hash_16_chunk_roots_avx512` or `hash_8_chunk_roots_neon`
    computes `w` independent full 1 KiB BLAKE3 root chunk hashes matching `chunkRootSpec` (`Blake3Spec.lean`). -/
theorem hash_chunk_roots_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {w stack : Nat} {ord : Bool} {needs : List String} {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChain kOut : Nat}
    (hw : 0 < w)
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = hashChunkRootsProc w stack needs kOut)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : a.definitions[kBcast]? = some (bcastDef w))
    (hStep : a.definitions[kStep]? = some (stepRDef w kCv))
    (hChain : a.definitions[kChain]? = some (chainRDef w kStep kChain))
    (hOut : a.definitions[kOut]? = some (chunkRootsOutDef w ord kBcast kStep kChain)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let src := memBytes s.mem (s.reg (r[0]!)) (1024 * w)
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[1]!)) 8).toArray, by simp [memWords]⟩
              let flg := UInt8.ofNat (s.reg (r[2]!))
              memWords s'.mem (s.reg (r[3]!)) (8 * w) =
                (List.range (8 * w)).map fun k =>
                  (chunkRootSpec key ((src.drop (1024 * (k / 8))).take 1024) flg)[k % 8]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem : (.op .eq (.param 3) (.use kOut (exprCons [.param 1, .param 0, .param 2]))) ∈
      (hashChunkRootsProc w stack needs kOut).ensures := List.mem_cons_self
  have htrue := heall _ hmem
  have hnotW01 : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      (∀ i < 1024 * w, ¬ (hashChunkRootsProc w stack needs kOut).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i)) ∧
      (∀ i < 32, ¬ (hashChunkRootsProc w stack needs kOut).mayWrite armB n s (s.reg ((argRegs armB)[1]!) + i)) := by
    intro armB harmB
    have hcalledB : (hashChunkRootsProc w stack needs kOut).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    constructor
    · intro i hi
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 (some (1024 * w)) (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (1024 * w) rfl (by
          cases armB <;> simp [Procedure.array, hashChunkRootsProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [hashChunkRootsProc, List.mem_singleton] at hk; subst hk
        have h0 : (hashChunkRootsProc w stack needs kOut).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), 1024 * w, by
            cases armB <;> simp [Procedure.array, hashChunkRootsProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [hashChunkRootsProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, hashChunkRootsProc] at hap
    · intro i hi
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[1]!)) 32 rfl (by
          cases armB <;> simp [Procedure.array, hashChunkRootsProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [hashChunkRootsProc, List.mem_singleton] at hk; subst hk
        have h1 : (hashChunkRootsProc w stack needs kOut).holds armB s 1 (s.reg ((argRegs armB)[1]!) + i) :=
          ⟨s.reg ((argRegs armB)[1]!), 32, by
            cases armB <;> simp [Procedure.array, hashChunkRootsProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [hashChunkRootsProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, hashChunkRootsProc] at hap
  have hstep : ∀ (r0 r1 r2 r3 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 → (argRegs armB)[3]! = r3 →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (1024 * w),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r1) 8,
                        Val.int (s.reg r2 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r3) (8 * w)],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (1024 * w),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r1) 8,
                     Val.int (s.reg r2 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r3) (8 * w)] } →
      memWords s'.mem (s.reg r3) (8 * w) =
        (List.range (8 * w)).map fun k =>
          (chunkRootSpec ⟨(memWords s.mem (s.reg r1) 8).toArray, by simp [memWords]⟩
            ((memBytes s.mem (s.reg r0) (1024 * w) |>.drop (1024 * (k / 8))).take 1024)
            (UInt8.ofNat (s.reg r2)))[k % 8]! := by
    intro r0 r1 r2 r3 armB harmB hr0 hr1 hr2 hr3 hEa
    obtain ⟨hnw0, hnw1⟩ := hnotW01 armB harmB
    have hsrcS : memBytes s'.mem (s.reg r0) (1024 * w) = memBytes s.mem (s.reg r0) (1024 * w) := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg r0 + i) (harmB ▸ hr0 ▸ hnw0 i (List.mem_range.mp hi))]
    have hkeyS : memWords s'.mem (s.reg r1) 8 = memWords s.mem (s.reg r1) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg r1 + (i * 4 + k)) = s.mem (s.reg r1 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg r1 + (i * 4 + k)) (harmB ▸ hr1 ▸ hnw1 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    let srcL := memBytes s.mem (s.reg r0) (1024 * w)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r1) 8).toArray, by simp [memWords]⟩
    have hsrcEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r0) (1024 * w) = valBytes srcL := by
      rw [inMemory_u8, hsrcS]
    have hkeyEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r1) 8 = valVec keyVec := by
      rw [inMemory_u32, hkeyS]; rfl
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r3) (8 * w) = valWords (memWords s'.mem (s.reg r3) (8 * w)) :=
      inMemory_u32 s'.mem (s.reg r3) (8 * w)
    have hflgEq : Val.int (s.reg r2 % 256 : Nat) = valU8 (UInt8.ofNat (s.reg r2)) := by simp [valU8]
    have hspec := chunkRootsOut_has hw hRotr hLe32 hG hRound hPerm hCv hBcast hStep hChain hOut
      keyVec srcL (by simp [srcL, memBytes]) (UInt8.ofNat (s.reg r2))
      (Has.param (E := Ea) (k := 1) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hkeyEq]))
      (Has.param (E := Ea) (k := 0) (by rw [hEa]; simp only [List.getElem?_cons_zero, hsrcEq]))
      (Has.param (E := Ea) (k := 2) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hflgEq]))
    have hres := (Has.param (E := Ea) (k := 3) (v := valWords (memWords s'.mem (s.reg r3) (8 * w)))
      (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])).op (o := .eq) hspec rfl
    have heqBool := Has.unique htrue hres
    injection heqBool with hdec
    have hvalEq := of_decide_eq_true hdec.symm
    unfold valWords at hvalEq
    injection hvalEq with hlistEq
    exact valWords_inj hlistEq
  dsimp only [arm]
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter
    simp [Procedure.after, hashChunkRootsProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 7 6 2 1 false harmB rfl rfl rfl rfl hafter.symm
  · rw [harmB] at hafter
    simp [Procedure.after, hashChunkRootsProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter
    exact hstep 0 1 2 3 true harmB rfl rfl rfl rfl hafter.symm

/-! ### Horizontal 4-way ZMM chunk layout (`hash_4_chunks_avx512`) -/

/-- Broadcast `key : [8]u32` into horizontal 4-chunk ZMM layout:
    `[key[0..3] × 4, key[4..7] × 4]`. -/
def bcast4hDef : Definition where
  params := [.list (some 8) (.unsigned 4)]
  body := .list (exprCons [
    .index (.param 0) (.num 0), .index (.param 0) (.num 1), .index (.param 0) (.num 2), .index (.param 0) (.num 3),
    .index (.param 0) (.num 0), .index (.param 0) (.num 1), .index (.param 0) (.num 2), .index (.param 0) (.num 3),
    .index (.param 0) (.num 0), .index (.param 0) (.num 1), .index (.param 0) (.num 2), .index (.param 0) (.num 3),
    .index (.param 0) (.num 0), .index (.param 0) (.num 1), .index (.param 0) (.num 2), .index (.param 0) (.num 3),
    .index (.param 0) (.num 4), .index (.param 0) (.num 5), .index (.param 0) (.num 6), .index (.param 0) (.num 7),
    .index (.param 0) (.num 4), .index (.param 0) (.num 5), .index (.param 0) (.num 6), .index (.param 0) (.num 7),
    .index (.param 0) (.num 4), .index (.param 0) (.num 5), .index (.param 0) (.num 6), .index (.param 0) (.num 7),
    .index (.param 0) (.num 4), .index (.param 0) (.num 5), .index (.param 0) (.num 6), .index (.param 0) (.num 7)
  ])

/-- One horizontal 4-chunk ZMM step (`step4h`). -/
def step4hDef (kCv : Nat) : Definition where
  params := [.list (some 32) (.unsigned 4), .list (some 3136) (.unsigned 1), .unsigned 8, .unsigned 1]
  body := .through .list (.op .range (.num 0) (.num 32))
    (let lane := .op .div (.op .mod (.var 0) (.num 16)) (.num 4)
     let base := .op .mul (.num 4) lane
     .index (.use kCv (exprCons [
      .list (exprCons [
        .index (.param 0) base,
        .index (.param 0) (.op .add base (.num 1)),
        .index (.param 0) (.op .add base (.num 2)),
        .index (.param 0) (.op .add base (.num 3)),
        .index (.param 0) (.op .add (.num 16) base),
        .index (.param 0) (.op .add (.op .add (.num 16) base) (.num 1)),
        .index (.param 0) (.op .add (.op .add (.num 16) base) (.num 2)),
        .index (.param 0) (.op .add (.op .add (.num 16) base) (.num 3))
      ]),
      .index (.param 1) (.op .range
        (.op .mul (.num 1024) lane)
        (.op .add (.op .mul (.num 1024) lane) (.num 64))),
      .num 64,
      .op .mod (.op .add (.param 2) lane) (.op .pow (.num 2) (.num 64)),
      .param 3
    ])) (.op .add (.op .mul (.num 4) (.op .div (.var 0) (.num 16))) (.op .mod (.var 0) (.num 4))))

/-- Final lane-order output of 4 full 1 KiB chunks in horizontal ZMM layout (`chunks4h_out`).
    `ord := false` puts `[t1, t0, t]`; `ord := true` puts `[t, t0, t1]`. -/
def chunks4hOutDef (kBcast kStep kChain : Nat) (ord : Bool := false) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 4096) (.unsigned 1), .unsigned 8, .unsigned 1]
  names :=
    let eLast := .use kStep (exprCons [
      .here (if ord then 0 else 2),
      .index (.param 1) (.op .range (.num 960) (.num 4096)),
      .param 2,
      .op .bitor (.param 3) (.num 2)
    ])
    let e0 := .use kStep (exprCons [
      .use kBcast (exprCons [.param 0]),
      .index (.param 1) (.op .range (.num 0) (.num 3136)),
      .param 2,
      .op .bitor (.param 3) (.num 1)
    ])
    let eChain := .use kChain (exprCons [.here 1, .param 1, .num 14, .param 2, .param 3])
    if ord then [eChain, e0, eLast] else [eLast, e0, eChain]
  body := .through .list (.op .range (.num 0) (.num 32))
    (.index (.here (if ord then 2 else 0)) (.op .add
      (.op .add (.op .mul (.num 16) (.op .div (.op .mod (.var 0) (.num 8)) (.num 4)))
        (.op .mul (.num 4) (.op .div (.var 0) (.num 8))))
      (.op .mod (.var 0) (.num 4))))

private def horiz4Lanes (lanes : Nat → Vector UInt32 8) : List UInt32 :=
  (List.range 32).map fun k => (lanes ((k % 16) / 4))[4 * (k / 16) + k % 4]!

private theorem horiz4Lanes_len (lanes : Nat → Vector UInt32 8) :
    (horiz4Lanes lanes).length = 32 := by simp [horiz4Lanes]

private theorem bcast4h_has {defs : List Definition} {E : Env} {kBcast : Nat}
    (hBcast : defs[kBcast]? = some bcast4hDef)
    (key : Vector UInt32 8) {eKey : Expr} (hKeyIn : Has defs E eKey (valVec key)) :
    Has defs E (.use kBcast (exprCons [eKey])) (valWords (horiz4Lanes (fun _ => key))) := by
  have hargs : Has defs E (exprCons [eKey]) (.list [valVec key]) := hKeyIn.cons Has.nil
  refine Has.use hBcast hargs rfl ?_ (by intro r hr; simp [bcast4hDef] at hr) ?_
  · intro p hp
    simp only [bcast4hDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; exact has_vec key
  let E0 : Env := { params := [valVec key], names := [] }
  have hk : ∀ i : Nat, i < 8 → Has defs E0 (.index (.param 0) (.num i)) (valU32 key[i]!) := by
    intro i hi
    refine (Has.param (E := E0) (k := 0) rfl).index (Has.num i) ?_
    have hp : key[i]! = key[i] := getElem!_pos key i hi
    rw [hp]; exact elem_vec key ⟨i, hi⟩
  have hcons := Has.list (
    (hk 0 (by decide)).cons ((hk 1 (by decide)).cons ((hk 2 (by decide)).cons ((hk 3 (by decide)).cons (
    (hk 0 (by decide)).cons ((hk 1 (by decide)).cons ((hk 2 (by decide)).cons ((hk 3 (by decide)).cons (
    (hk 0 (by decide)).cons ((hk 1 (by decide)).cons ((hk 2 (by decide)).cons ((hk 3 (by decide)).cons (
    (hk 0 (by decide)).cons ((hk 1 (by decide)).cons ((hk 2 (by decide)).cons ((hk 3 (by decide)).cons (
    (hk 4 (by decide)).cons ((hk 5 (by decide)).cons ((hk 6 (by decide)).cons ((hk 7 (by decide)).cons (
    (hk 4 (by decide)).cons ((hk 5 (by decide)).cons ((hk 6 (by decide)).cons ((hk 7 (by decide)).cons (
    (hk 4 (by decide)).cons ((hk 5 (by decide)).cons ((hk 6 (by decide)).cons ((hk 7 (by decide)).cons (
    (hk 4 (by decide)).cons ((hk 5 (by decide)).cons ((hk 6 (by decide)).cons ((hk 7 (by decide)).cons
      Has.nil))))))))))))))))))))))))))))))))
  simpa [bcast4hDef, exprCons, valWords, horiz4Lanes, List.range, List.range.loop] using hcons

private theorem step4h_has_ok {defs : List Definition} {E : Env}
    {kCv kStep : Nat} (hCv : CompressCvOk defs kCv)
    (hStep : defs[kStep]? = some (step4hDef kCv))
    (lanes : Nat → Vector UInt32 8)
    (src : List UInt8) (hsrcLen : src.length = 3136)
    (ctr : UInt64) (flg : UInt8)
    {eCv eSrc eCtr eFlg : Expr}
    (hCvIn : Has defs E eCv (valWords (horiz4Lanes lanes)))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kStep (exprCons [eCv, eSrc, eCtr, eFlg]))
      (valWords (horiz4Lanes fun j =>
        Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
          (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
          (ctr + UInt64.ofNat j) 64 flg.toUInt32))) := by
  have hargs : Has defs E (exprCons [eCv, eSrc, eCtr, eFlg])
      (.list [valWords (horiz4Lanes lanes), valBytes src, .int ctr.toNat, valU8 flg]) :=
    hCvIn.cons (hSrcIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil)))
  refine Has.use hStep hargs rfl ?_ (by intro r hr; simp [step4hDef] at hr) ?_
  · intro p hp
    simp only [step4hDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_words_fixed (horiz4Lanes_len lanes)
    · exact has_bytes_fixed hsrcLen
    · exact has_u64 ctr
    · exact has_u8 flg
  let E0 : Env := { params := [valWords (horiz4Lanes lanes), valBytes src, .int ctr.toNat, valU8 flg], names := [] }
  have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num 32)
  have hthrough : Has defs E0 (step4hDef kCv).body
      (.list (((List.range 32).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k =>
          valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes ((k.toNat % 16) / 4))
            (Blake3.wordsLE ⟨((src.drop (1024 * ((k.toNat % 16) / 4))).take 64).toArray⟩ 0 16)
            (ctr + UInt64.ofNat ((k.toNat % 16) / 4)) 64 flg.toUInt32))[4 * (k.toNat / 16) + k.toNat % 4]!
        | _ => .int 0)) := by
    refine Has.through_list hrange ?_
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
    have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
    have hmod16 : Has defs Ek (.op .mod (.var 0) (.num 16)) (.int (k % 16 : Nat)) :=
      hvar.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fmod_nat])
    let laneE : Expr := .op .div (.op .mod (.var 0) (.num 16)) (.num 4)
    have hlane : Has defs Ek laneE (.int ((k % 16) / 4 : Nat)) :=
      hmod16.op (Has.num 4) (by simp only [Op.apply, show (0 : Int) < (4 : Nat) by decide, ite_true, fdiv_nat])
    let baseE : Expr := .op .mul (.num 4) laneE
    have hbase : Has defs Ek baseE (.int (4 * ((k % 16) / 4) : Nat)) :=
      (Has.num 4).op hlane (by simp only [Op.apply]; norm_cast)
    have hP0 : Has defs Ek (.param 0) (valWords (horiz4Lanes lanes)) := Has.param (E := Ek) (k := 0) rfl
    have hP1 : Has defs Ek (.param 1) (valBytes src) := Has.param (E := Ek) (k := 1) rfl
    have hP2 : Has defs Ek (.param 2) (.int ctr.toNat) := Has.param (E := Ek) (k := 2) rfl
    have hP3 : Has defs Ek (.param 3) (valU8 flg) := Has.param (E := Ek) (k := 3) rfl
    have hlaneLt : (k % 16) / 4 < 4 := by omega
    have hget : ∀ (off : Nat) (eIdx : Expr),
        Has defs Ek eIdx (.int (off : Nat)) → off < 32 →
        Has defs Ek (.index (.param 0) eIdx)
          (valU32 (lanes ((off % 16) / 4))[4 * (off / 16) + off % 4]!) := by
      intro off eIdx hIdx hoff
      refine hP0.index hIdx ?_
      simp only [element, show (0 : Int) ≤ (off : Nat) by omega, ite_true, Int.toNat_natCast]
      rw [valWords_getElem? _ _ (by rw [horiz4Lanes_len]; exact hoff)]
      simp only [horiz4Lanes, List.getElem_map, List.getElem_range]
    have hbase16 : Has defs Ek (.op .add (.num 16) baseE) (.int (16 + 4 * ((k % 16) / 4) : Nat)) :=
      (Has.num 16).op hbase (by simp only [Op.apply]; norm_cast)
    have hcv_i : ∀ (d : Nat) (hd : d < 4),
        Has defs Ek (if d = 0 then .index (.param 0) baseE else .index (.param 0) (.op .add baseE (.num d)))
          (valU32 (lanes ((k % 16) / 4))[d]!) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0; simp only [ite_true]
        have h := hget (4 * ((k % 16) / 4)) baseE hbase (by omega)
        have h1 : (4 * ((k % 16) / 4) % 16) / 4 = (k % 16) / 4 := by omega
        have h2 : 4 * (4 * ((k % 16) / 4) / 16) + 4 * ((k % 16) / 4) % 4 = 0 := by omega
        rwa [h1, h2] at h
      · simp only [hd0, ite_false]
        have hIdx : Has defs Ek (.op .add baseE (.num d)) (.int (4 * ((k % 16) / 4) + d : Nat)) :=
          hbase.op (Has.num d) (by simp only [Op.apply]; norm_cast)
        have h := hget (4 * ((k % 16) / 4) + d) _ hIdx (by omega)
        have h1 : ((4 * ((k % 16) / 4) + d) % 16) / 4 = (k % 16) / 4 := by omega
        have h2 : 4 * ((4 * ((k % 16) / 4) + d) / 16) + (4 * ((k % 16) / 4) + d) % 4 = d := by omega
        rwa [h1, h2] at h
    have hcv_hi : ∀ (d : Nat) (hd : d < 4),
        Has defs Ek (if d = 0 then .index (.param 0) (.op .add (.num 16) baseE)
                     else .index (.param 0) (.op .add (.op .add (.num 16) baseE) (.num d)))
          (valU32 (lanes ((k % 16) / 4))[4 + d]!) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0; simp only [ite_true]
        have h := hget (16 + 4 * ((k % 16) / 4)) _ hbase16 (by omega)
        have h1 : ((16 + 4 * ((k % 16) / 4)) % 16) / 4 = (k % 16) / 4 := by omega
        have h2 : 4 * ((16 + 4 * ((k % 16) / 4)) / 16) + (16 + 4 * ((k % 16) / 4)) % 4 = 4 := by omega
        rwa [h1, h2] at h
      · simp only [hd0, ite_false]
        have hIdx : Has defs Ek (.op .add (.op .add (.num 16) baseE) (.num d)) (.int (16 + 4 * ((k % 16) / 4) + d : Nat)) :=
          hbase16.op (Has.num d) (by simp only [Op.apply]; norm_cast)
        have h := hget (16 + 4 * ((k % 16) / 4) + d) _ hIdx (by omega)
        have h1 : ((16 + 4 * ((k % 16) / 4) + d) % 16) / 4 = (k % 16) / 4 := by omega
        have h2 : 4 * ((16 + 4 * ((k % 16) / 4) + d) / 16) + (16 + 4 * ((k % 16) / 4) + d) % 4 = 4 + d := by omega
        rwa [h1, h2] at h
    have hcvList : Has defs Ek (.list (exprCons [
        .index (.param 0) baseE,
        .index (.param 0) (.op .add baseE (.num 1)),
        .index (.param 0) (.op .add baseE (.num 2)),
        .index (.param 0) (.op .add baseE (.num 3)),
        .index (.param 0) (.op .add (.num 16) baseE),
        .index (.param 0) (.op .add (.op .add (.num 16) baseE) (.num 1)),
        .index (.param 0) (.op .add (.op .add (.num 16) baseE) (.num 2)),
        .index (.param 0) (.op .add (.op .add (.num 16) baseE) (.num 3))]))
        (valVec (lanes ((k % 16) / 4))) := by
      have h0 := hcv_i 0 (by decide); have h1 := hcv_i 1 (by decide)
      have h2 := hcv_i 2 (by decide); have h3 := hcv_i 3 (by decide)
      have h4 := hcv_hi 0 (by decide); have h5 := hcv_hi 1 (by decide)
      have h6 := hcv_hi 2 (by decide); have h7 := hcv_hi 3 (by decide)
      simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (3 : Nat) ≠ 0 by decide, ite_false] at h0 h1 h2 h3 h4 h5 h6 h7
      have hall := Has.list (h0.cons (h1.cons (h2.cons (h3.cons (h4.cons (h5.cons (h6.cons (h7.cons Has.nil))))))))
      let lv := lanes ((k % 16) / 4)
      have hvec8 : lv.toList = [lv[0]!, lv[1]!, lv[2]!, lv[3]!, lv[4]!, lv[5]!, lv[6]!, lv[7]!] := by
        apply List.ext_getElem
        · simp
        · intro t ht _
          have ht8 : t < 8 := by simpa using ht
          match t, ht8 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
      have hveq : valVec lv = Val.list [valU32 lv[0]!, valU32 lv[1]!, valU32 lv[2]!, valU32 lv[3]!,
          valU32 lv[4]!, valU32 lv[5]!, valU32 lv[6]!, valU32 lv[7]!] := by
        simp [valVec, valWords, hvec8]
      rw [hveq]; exact hall
    have hlo : Has defs Ek (.op .mul (.num 1024) laneE) (.int (1024 * ((k % 16) / 4) : Nat)) :=
      (Has.num 1024).op hlane (by simp only [Op.apply]; norm_cast)
    have hhi : Has defs Ek (.op .add (.op .mul (.num 1024) laneE) (.num 64))
        (.int (1024 * ((k % 16) / 4) + 64 : Nat)) :=
      hlo.op (Has.num 64) (by simp only [Op.apply]; norm_cast)
    have hblkFit : 1024 * ((k % 16) / 4) + 64 ≤ src.length := by rw [hsrcLen]; omega
    have hblk : Has defs Ek (.index (.param 1) (.op .range (.op .mul (.num 1024) laneE)
        (.op .add (.op .mul (.num 1024) laneE) (.num 64))))
        (valBytes ((src.drop (1024 * ((k % 16) / 4))).take 64)) := by
      have hrng : Has defs Ek (.op .range (.op .mul (.num 1024) laneE)
          (.op .add (.op .mul (.num 1024) laneE) (.num 64)))
          (.list ((List.range ((1024 * ((k % 16) / 4) + 64) - 1024 * ((k % 16) / 4))).map
            fun (t : Nat) => .int ((1024 * ((k % 16) / 4) : Nat) + t))) := by
        refine hlo.op hhi ?_
        simp only [Op.apply]
        have : ((1024 * ((k % 16) / 4) + 64 : Nat) : Int) - ((1024 * ((k % 16) / 4) : Nat) : Int) =
            ((1024 * ((k % 16) / 4) + 64 - 1024 * ((k % 16) / 4) : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      have hd : (1024 * ((k % 16) / 4) + 64) - 1024 * ((k % 16) / 4) = 64 := by omega
      have hr := hP1.index hrng (slice_bytes (by omega) hblkFit)
      rwa [hd] at hr
    have hctr : Has defs Ek (.op .mod (.op .add (.param 2) laneE) (.op .pow (.num 2) (.num 64)))
        (.int (ctr + UInt64.ofNat ((k % 16) / 4)).toNat) := by
      have hadd : Has defs Ek (.op .add (.param 2) laneE) (.int (ctr.toNat + (k % 16) / 4 : Nat)) :=
        hP2.op hlane (by simp only [Op.apply]; norm_cast)
      have hpow : Has defs Ek (.op .pow (.num 2) (.num 64)) (.int (2 ^ 64 : Nat)) :=
        (Has.num 2).op (Has.num 64) (by simp [Op.apply])
      refine hadd.op hpow ?_
      simp only [Op.apply, show (0 : Int) < (2 ^ 64 : Nat) by decide, ite_true, fmod_nat]
      congr 1
      have hadd64 : (ctr + UInt64.ofNat ((k % 16) / 4)).toNat = (ctr.toNat + (k % 16) / 4) % 2 ^ 64 := by
        simp [UInt64.toNat_add]
      rw [hadd64]
    have hblkLen : ((src.drop (1024 * ((k % 16) / 4))).take 64).length = 64 := by simp; omega
    have hcomp := hCv
      (lanes ((k % 16) / 4)) hblkLen 64 (ctr + UInt64.ofNat ((k % 16) / 4)) flg
      hcvList hblk (Has.num 64) hctr hP3
    have hdiv16 : Has defs Ek (.op .div (.var 0) (.num 16)) (.int (k / 16 : Nat)) :=
      hvar.op (Has.num 16) (by simp only [Op.apply, show (0 : Int) < (16 : Nat) by decide, ite_true, fdiv_nat])
    have hmod4 : Has defs Ek (.op .mod (.var 0) (.num 4)) (.int (k % 4 : Nat)) :=
      hvar.op (Has.num 4) (by simp only [Op.apply, show (0 : Int) < (4 : Nat) by decide, ite_true, fmod_nat])
    have hmul4 : Has defs Ek (.op .mul (.num 4) (.op .div (.var 0) (.num 16))) (.int (4 * (k / 16) : Nat)) :=
      (Has.num 4).op hdiv16 (by simp only [Op.apply]; norm_cast)
    have hresIdx : Has defs Ek (.op .add (.op .mul (.num 4) (.op .div (.var 0) (.num 16))) (.op .mod (.var 0) (.num 4)))
        (.int (4 * (k / 16) + k % 4 : Nat)) :=
      hmul4.op hmod4 (by simp only [Op.apply]; norm_cast)
    let resV := Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes ((k % 16) / 4))
      (Blake3.wordsLE ⟨((src.drop (1024 * ((k % 16) / 4))).take 64).toArray⟩ 0 16)
      (ctr + UInt64.ofNat ((k % 16) / 4)) 64 flg.toUInt32)
    have hEl : element (resV.toList.map valU32) (.int (4 * (k / 16) + k % 4 : Nat)) = some (valU32 resV[4 * (k / 16) + k % 4]!) := by
      have hi8 : 4 * (k / 16) + k % 4 < 8 := by omega
      have hp : resV[4 * (k / 16) + k % 4]! = resV[4 * (k / 16) + k % 4] := getElem!_pos resV _ hi8
      rw [hp]; exact elem_vec resV ⟨4 * (k / 16) + k % 4, hi8⟩
    refine hcomp.index hresIdx ?_
    simpa [resV] using hEl
  have hValEq : Val.list (((List.range 32).map fun (k : Nat) => Val.int k).map fun v => match v with
      | .int k =>
        valU32 (Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes ((k.toNat % 16) / 4))
          (Blake3.wordsLE ⟨((src.drop (1024 * ((k.toNat % 16) / 4))).take 64).toArray⟩ 0 16)
          (ctr + UInt64.ofNat ((k.toNat % 16) / 4)) 64 flg.toUInt32))[4 * (k.toNat / 16) + k.toNat % 4]!
      | _ => .int 0) =
      valWords (horiz4Lanes fun j =>
        Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes j)
          (Blake3.wordsLE ⟨((src.drop (1024 * j)).take 64).toArray⟩ 0 16)
          (ctr + UInt64.ofNat j) 64 flg.toUInt32)) := by
    simp only [valWords, horiz4Lanes, List.map_map, Function.comp_def, Int.toNat_natCast]
  rw [← hValEq]; exact hthrough

private theorem chain4hMid_has_ok {defs : List Definition} {E : Env}
    {kCv kStep kChain : Nat} {withReq : Bool} (hCv : CompressCvOk defs kCv)
    (hStep : defs[kStep]? = some (step4hDef kCv))
    (hChain : defs[kChain]? = some (chainMidDef 4 kStep kChain withReq))
    (init : Nat → Vector UInt32 8)
    (src : List UInt8) (hsrcLen : src.length = 4096)
    (ctr : UInt64) (flg : UInt8)
    (b : Nat) (hb : b ≤ 14)
    {eCv eSrc eb eCtr eFlg : Expr}
    (hCvIn : Has defs E eCv (valWords (horiz4Lanes init)))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hbIn : Has defs E eb (.int b))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kChain (exprCons [eCv, eSrc, eb, eCtr, eFlg]))
      (valWords (horiz4Lanes fun j =>
        chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)) := by
  induction b generalizing E eCv eSrc eb eCtr eFlg with
  | zero =>
    have hargs : Has defs E (exprCons [eCv, eSrc, eb, eCtr, eFlg])
        (.list [valWords (horiz4Lanes init), valBytes src, .int 0, .int ctr.toNat, valU8 flg]) :=
      hCvIn.cons (hSrcIn.cons (hbIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil))))
    refine Has.use hChain hargs rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainMidDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact has_words_fixed (horiz4Lanes_len init)
      · exact has_bytes_fixed hsrcLen
      · simp [Kind.has]
      · exact has_u64 ctr
      · exact has_u8 flg
    · intro r hr
      let E1 : Env := { params := [valWords (horiz4Lanes init), valBytes src, .int 0, .int ctr.toNat, valU8 flg], names := [] }
      cases withReq
      · simp [chainMidDef] at hr
      · simp only [chainMidDef, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ((Has.num 64).op (Has.param (E := E1) (k := 2) rfl) rfl).op (Has.num 896) (by simp [Op.apply])
        · exact (Has.num 0).op (Has.param (E := E1) (k := 2) rfl) (by simp [Op.apply])
    · let E1 : Env := { params := [valWords (horiz4Lanes init), valBytes src, .int 0, .int ctr.toNat, valU8 flg], names := [] }
      have heq : Has defs E1 (.op .eq (.param 2) (.num 0)) (.bool true) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 0) (by simp [Op.apply])
      exact Has.ite heq (Has.param (E := E1) (k := 0) rfl)
  | succ b ih =>
    have hargs : Has defs E (exprCons [eCv, eSrc, eb, eCtr, eFlg])
        (.list [valWords (horiz4Lanes init), valBytes src, .int (b + 1 : Nat), .int ctr.toNat, valU8 flg]) :=
      hCvIn.cons (hSrcIn.cons (hbIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil))))
    refine Has.use hChain hargs rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainMidDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact has_words_fixed (horiz4Lanes_len init)
      · exact has_bytes_fixed hsrcLen
      · simp [Kind.has]
      · exact has_u64 ctr
      · exact has_u8 flg
    · intro r hr
      let E1 : Env := { params := [valWords (horiz4Lanes init), valBytes src, .int (b + 1 : Nat), .int ctr.toNat, valU8 flg], names := [] }
      cases withReq
      · simp [chainMidDef] at hr
      · simp only [chainMidDef, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have hmul : Has defs E1 (.op .mul (.num 64) (.param 2)) (.int ((64 * (b + 1) : Nat) : Int)) :=
            (Has.num 64).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
          exact hmul.op (Has.num 896) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
        · exact (Has.num 0).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
    · let E1 : Env := { params := [valWords (horiz4Lanes init), valBytes src, .int (b + 1 : Nat), .int ctr.toNat, valU8 flg], names := [] }
      have hne : Has defs E1 (.op .eq (.param 2) (.num 0)) (.bool false) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 0) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hne ?_
      have hsub : Has defs E1 (.op .sub (.param 2) (.num 1)) (.int b) :=
        (Has.param (E := E1) (k := 2) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
      have hrec := ih (by omega) (Has.param (E := E1) (k := 0) rfl) (Has.param (E := E1) (k := 1) rfl)
        hsub (Has.param (E := E1) (k := 3) rfl) (Has.param (E := E1) (k := 4) rfl)
      have hlo : Has defs E1 (.op .mul (.num 64) (.param 2)) (.int (64 * (b + 1) : Nat)) :=
        (Has.num 64).op (Has.param (E := E1) (k := 2) rfl) (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs E1 (.op .add (.op .mul (.num 64) (.param 2)) (.num 3136))
          (.int (64 * (b + 1) + 3136 : Nat)) :=
        hlo.op (Has.num 3136) (by simp only [Op.apply]; norm_cast)
      have hfit : 64 * (b + 1) + 3136 ≤ src.length := by rw [hsrcLen]; omega
      have hslice : Has defs E1 (.index (.param 1) (.op .range
          (.op .mul (.num 64) (.param 2))
          (.op .add (.op .mul (.num 64) (.param 2)) (.num 3136))))
          (valBytes ((src.drop (64 * (b + 1))).take 3136)) := by
        have hrng : Has defs E1 (.op .range (.op .mul (.num 64) (.param 2))
            (.op .add (.op .mul (.num 64) (.param 2)) (.num 3136)))
            (.list ((List.range ((64 * (b + 1) + 3136) - 64 * (b + 1))).map
              fun (t : Nat) => .int ((64 * (b + 1) : Nat) + t))) := by
          refine hlo.op hhi ?_
          simp only [Op.apply]
          have : ((64 * (b + 1) + 3136 : Nat) : Int) - ((64 * (b + 1) : Nat) : Int) =
              ((64 * (b + 1) + 3136 - 64 * (b + 1) : Nat) : Int) := by omega
          rw [this, Int.toNat_natCast]
        have hd : (64 * (b + 1) + 3136) - 64 * (b + 1) = 3136 := by omega
        have hr := (Has.param (E := E1) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
        rwa [hd] at hr
      have hslLen : ((src.drop (64 * (b + 1))).take 3136).length = 3136 := by simp; omega
      have hst := step4h_has_ok hCv hStep
        (fun j => chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)
        ((src.drop (64 * (b + 1))).take 3136) hslLen ctr flg
        hrec hslice (Has.param (E := E1) (k := 3) rfl) (Has.param (E := E1) (k := 4) rfl)
      have hLaneEq : horiz4Lanes (fun j =>
            Blake3.first8 (Blake3.BLAKE3_COMPRESS
              (chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) b (ctr + UInt64.ofNat j) flg flg)
              (Blake3.wordsLE ⟨((((src.drop (64 * (b + 1))).take 3136).drop (1024 * j)).take 64).toArray⟩ 0 16)
              (ctr + UInt64.ofNat j) 64 flg.toUInt32)) =
          horiz4Lanes (fun j =>
            chainSpec (init j) ((src.drop (1024 * j + 64)).take 960) (b + 1) (ctr + UInt64.ofNat j) flg flg) := by
        simp only [horiz4Lanes]
        apply List.map_congr_left
        intro k hk
        have hblkEq : (((src.drop (64 * (b + 1))).take 3136).drop (1024 * ((k % 16) / 4))).take 64 =
            (((src.drop (1024 * ((k % 16) / 4) + 64)).take 960).drop (64 * b)).take 64 := by
          rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
          have h1 : 64 * (b + 1) + 1024 * ((k % 16) / 4) = 1024 * ((k % 16) / 4) + 64 + 64 * b := by omega
          have h2 : min 64 (3136 - 1024 * ((k % 16) / 4)) = 64 := by omega
          have h3 : min 64 (960 - 64 * b) = 64 := by omega
          rw [h1, h2, h3]
        simp only [chainSpec, ite_self, hblkEq]
      rw [← hLaneEq]; exact hst

/-- **Horizontal 4-way ZMM chunk specification equals 4 independent full 16-block `chunkSpec` calls**
    (generalized over `CompressCvOk`, `withReq`, and `ord`). -/
theorem chunks4hOut_has_ok {defs : List Definition} {E : Env}
    {kCv kBcast kStep kChain kOut : Nat} {withReq ord : Bool}
    (hCv : CompressCvOk defs kCv)
    (hBcast : defs[kBcast]? = some bcast4hDef)
    (hStep : defs[kStep]? = some (step4hDef kCv))
    (hChain : defs[kChain]? = some (chainMidDef 4 kStep kChain withReq))
    (hOut : defs[kOut]? = some (chunks4hOutDef kBcast kStep kChain ord))
    (key : Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 4096)
    (ctr : UInt64) (flg : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKeyIn : Has defs E eKey (valVec key))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kOut (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords ((List.range 32).map fun k =>
        (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!)) := by
  have hargs : Has defs E (exprCons [eKey, eSrc, eCtr, eFlg])
      (.list [valVec key, valBytes src, .int ctr.toNat, valU8 flg]) :=
    hKeyIn.cons (hSrcIn.cons (hCtrIn.cons (hFlgIn.cons Has.nil)))
  refine Has.use hOut hargs rfl ?_ (by intro r hr; simp [chunks4hOutDef] at hr) ?_
  · intro p hp
    simp only [chunks4hOutDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed hsrcLen
    · exact has_u64 ctr
    · exact has_u8 flg
  let E0 : Env := { params := [valVec key, valBytes src, .int ctr.toNat, valU8 flg], names := (chunks4hOutDef kBcast kStep kChain ord).names }
  have hS0 : Has defs E0 (.index (.param 1) (.op .range (.num 0) (.num 3136)))
      (valBytes (src.take 3136)) := by
    have hfit : 3136 ≤ src.length := by rw [hsrcLen]; omega
    have hrng : Has defs E0 (.op .range (.num 0) (.num 3136))
        (.list ((List.range (3136 - 0)).map fun (t : Nat) => .int ((0 : Nat) + t))) := by
      refine (Has.num 0).op (Has.num 3136) ?_
      simp only [Op.apply, Nat.sub_zero]; rfl
    have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
    simpa using h
  have hf1 : Has defs E0 (.op .bitor (.param 3) (.num 1)) (valU8 (flg ||| 1)) := by
    refine (Has.param (E := E0) (k := 3) rfl).op (Has.num 1) ?_
    simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, Int.toNat_natCast]; rfl
  let lanes0 : Nat → Vector UInt32 8 := fun j =>
    Blake3.first8 (Blake3.BLAKE3_COMPRESS key
      (Blake3.wordsLE ⟨(((src.take 3136).drop (1024 * j)).take 64).toArray⟩ 0 16)
      (ctr + UInt64.ofNat j) 64 (flg ||| 1).toUInt32)
  have ht0 : Has defs E0 (.here 1) (valWords (horiz4Lanes lanes0)) := by
    refine Has.here (E := E0) (k := 1) (by cases ord <;> rfl) ?_
    exact step4h_has_ok hCv hStep (fun _ => key)
      (src.take 3136) (by simp; omega) ctr (flg ||| 1)
      (bcast4h_has hBcast key (Has.param (E := E0) (k := 0) rfl)) hS0 (Has.param (E := E0) (k := 2) rfl) hf1
  let lanes1 : Nat → Vector UInt32 8 := fun j =>
    chainSpec (lanes0 j) ((src.drop (1024 * j + 64)).take 960) 14 (ctr + UInt64.ofNat j) flg flg
  have ht1 : Has defs E0 (.here (if ord then 0 else 2)) (valWords (horiz4Lanes lanes1)) := by
    refine Has.here (E := E0) (k := if ord then 0 else 2) (by cases ord <;> rfl) ?_
    exact chain4hMid_has_ok hCv hStep hChain lanes0 src hsrcLen ctr flg
      14 (by omega) ht0 (Has.param (E := E0) (k := 1) rfl) (Has.num 14) (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
  have hS2 : Has defs E0 (.index (.param 1) (.op .range (.num 960) (.num 4096)))
      (valBytes ((src.drop 960).take 3136)) := by
    have hfit : 4096 ≤ src.length := by rw [hsrcLen]; omega
    have hrng : Has defs E0 (.op .range (.num 960) (.num 4096))
        (.list ((List.range (4096 - 960)).map fun (t : Nat) => .int ((960 : Nat) + t))) := by
      refine (Has.num 960).op (Has.num 4096) ?_
      simp only [Op.apply]; rfl
    have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
    exact h
  have hf2 : Has defs E0 (.op .bitor (.param 3) (.num 2)) (valU8 (flg ||| 2)) := by
    refine (Has.param (E := E0) (k := 3) rfl).op (Has.num 2) ?_
    simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, Int.toNat_natCast]; rfl
  let lanes2 : Nat → Vector UInt32 8 := fun j =>
    Blake3.first8 (Blake3.BLAKE3_COMPRESS (lanes1 j)
      (Blake3.wordsLE ⟨((((src.drop 960).take 3136).drop (1024 * j)).take 64).toArray⟩ 0 16)
      (ctr + UInt64.ofNat j) 64 (flg ||| 2).toUInt32)
  have ht2 : Has defs E0 (.here (if ord then 2 else 0)) (valWords (horiz4Lanes lanes2)) := by
    have he2 : E0.names[if ord then 2 else 0]? = some (.use kStep (exprCons [
        .here (if ord then 0 else 2),
        .index (.param 1) (.op .range (.num 960) (.num 4096)),
        .param 2,
        .op .bitor (.param 3) (.num 2)])) := by
      cases ord <;> rfl
    refine Has.here (E := E0) (k := if ord then 2 else 0) he2 ?_
    exact step4h_has_ok hCv hStep lanes1
      ((src.drop 960).take 3136) (by simp; omega) ctr (flg ||| 2)
      ht1 hS2 (Has.param (E := E0) (k := 2) rfl) hf2
  have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num 32)
  have hthrough : Has defs E0 (chunks4hOutDef kBcast kStep kChain ord).body
      (.list (((List.range 32).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 (chunkSpec key ((src.drop (1024 * (k.toNat / 8))).take 1024) (ctr + UInt64.ofNat (k.toNat / 8)) flg)[k.toNat % 8]!
        | _ => .int 0)) := by
    refine Has.through_list hrange ?_
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
    have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
    have hmod8 : Has defs Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
    have hdiv8 : Has defs Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
    have hmod4 : Has defs Ek (.op .mod (.var 0) (.num 4)) (.int (k % 4 : Nat)) :=
      hvar.op (Has.num 4) (by simp only [Op.apply, show (0 : Int) < (4 : Nat) by decide, ite_true, fmod_nat])
    have hhi4 : Has defs Ek (.op .div (.op .mod (.var 0) (.num 8)) (.num 4)) (.int ((k % 8) / 4 : Nat)) :=
      hmod8.op (Has.num 4) (by simp only [Op.apply, show (0 : Int) < (4 : Nat) by decide, ite_true, fdiv_nat])
    have hm16 : Has defs Ek (.op .mul (.num 16) (.op .div (.op .mod (.var 0) (.num 8)) (.num 4)))
        (.int (16 * ((k % 8) / 4) : Nat)) :=
      (Has.num 16).op hhi4 (by simp only [Op.apply]; norm_cast)
    have hm4 : Has defs Ek (.op .mul (.num 4) (.op .div (.var 0) (.num 8))) (.int (4 * (k / 8) : Nat)) :=
      (Has.num 4).op hdiv8 (by simp only [Op.apply]; norm_cast)
    have hadd1 : Has defs Ek (.op .add (.op .mul (.num 16) (.op .div (.op .mod (.var 0) (.num 8)) (.num 4)))
        (.op .mul (.num 4) (.op .div (.var 0) (.num 8)))) (.int (16 * ((k % 8) / 4) + 4 * (k / 8) : Nat)) :=
      hm16.op hm4 (by simp only [Op.apply]; norm_cast)
    have hidx : Has defs Ek (.op .add (.op .add (.op .mul (.num 16) (.op .div (.op .mod (.var 0) (.num 8)) (.num 4)))
        (.op .mul (.num 4) (.op .div (.var 0) (.num 8)))) (.op .mod (.var 0) (.num 4)))
        (.int (16 * ((k % 8) / 4) + 4 * (k / 8) + k % 4 : Nat)) :=
      hadd1.op hmod4 (by simp only [Op.apply]; norm_cast)
    have ht2k : Has defs Ek (.here (if ord then 2 else 0)) (valWords (horiz4Lanes lanes2)) := by
      obtain ⟨F, hF⟩ := ht2
      cases F with
      | zero => simp [eval] at hF
      | succ F' => exact ⟨F' + 1, by simpa [eval, Ek, E0] using hF⟩
    refine ht2k.index hidx ?_
    simp only [element, show (0 : Int) ≤ (16 * ((k % 8) / 4) + 4 * (k / 8) + k % 4 : Nat) by omega, ite_true, Int.toNat_natCast]
    have hlt : 16 * ((k % 8) / 4) + 4 * (k / 8) + k % 4 < (horiz4Lanes lanes2).length := by
      rw [horiz4Lanes_len]; omega
    rw [valWords_getElem? _ _ hlt]
    simp only [horiz4Lanes, List.getElem_map, List.getElem_range]
    have h1 : ((16 * ((k % 8) / 4) + 4 * (k / 8) + k % 4) % 16) / 4 = k / 8 := by omega
    have h2 : 4 * ((16 * ((k % 8) / 4) + 4 * (k / 8) + k % 4) / 16) +
        (16 * ((k % 8) / 4) + 4 * (k / 8) + k % 4) % 4 = k % 8 := by omega
    rw [h1, h2]
    have hlaneEq : lanes2 (k / 8) = chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg := by
      have h0eq : ((src.take 3136).drop (1024 * (k / 8))).take 64 =
          ((src.drop (1024 * (k / 8))).take 1024).take 64 := by
        rw [List.drop_take, List.take_take, List.take_take]
        have a1 : min 64 (3136 - 1024 * (k / 8)) = 64 := by omega
        have a2 : min 64 1024 = 64 := by decide
        rw [a1, a2]
      have h1eq : (src.drop (1024 * (k / 8) + 64)).take 960 =
          ((src.drop (1024 * (k / 8))).take 1024).drop 64 := by
        rw [List.drop_take, List.drop_drop]
      have h2eq : (((src.drop 960).take 3136).drop (1024 * (k / 8))).take 64 =
          (((src.drop (1024 * (k / 8))).take 1024).drop 960).take 64 := by
        rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
        rw [Nat.add_comm 960 (1024 * (k / 8))]
        have a1 : min 64 (3136 - 1024 * (k / 8)) = 64 := by omega
        have a2 : min 64 (1024 - 960) = 64 := by decide
        rw [a1, a2]
      simp only [lanes2, lanes1, lanes0, chunkSpec, h0eq, h1eq, h2eq]
    simpa [Int.toNat_natCast] using congrArg (fun v : Vector UInt32 8 => some (valU32 v[k % 8]!)) hlaneEq
  have hValEq : Val.list (((List.range 32).map fun (k : Nat) => Val.int k).map fun v => match v with
      | .int k => valU32 (chunkSpec key ((src.drop (1024 * (k.toNat / 8))).take 1024) (ctr + UInt64.ofNat (k.toNat / 8)) flg)[k.toNat % 8]!
      | _ => .int 0) =
      valWords ((List.range 32).map fun k =>
        (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!) := by
    simp only [valWords, List.map_map, Function.comp_def, Int.toNat_natCast]
  rw [← hValEq]; exact hthrough

/-- **Horizontal 4-way ZMM chunk specification equals 4 independent full 16-block `chunkSpec` calls**:
    `chunks4h_out(key, src, ctr, flags)` evaluates to the flat 32 words of
    `chunkSpec key (src[1024*j..1024*(j+1)]) (ctr + j) flags` for `j = 0..3`. -/
theorem chunks4hOut_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChain kOut : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : defs[kBcast]? = some bcast4hDef)
    (hStep : defs[kStep]? = some (step4hDef kCv))
    (hChain : defs[kChain]? = some (chainMidDef 4 kStep kChain))
    (hOut : defs[kOut]? = some (chunks4hOutDef kBcast kStep kChain))
    (key : Vector UInt32 8) (src : List UInt8) (hsrcLen : src.length = 4096)
    (ctr : UInt64) (flg : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKeyIn : Has defs E eKey (valVec key))
    (hSrcIn : Has defs E eSrc (valBytes src))
    (hCtrIn : Has defs E eCtr (.int ctr.toNat))
    (hFlgIn : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kOut (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords ((List.range 32).map fun k =>
        (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!)) :=
  chunks4hOut_has_ok (compress_cv_ok hRotr hLe32 hG hRound hPerm hCv) hBcast hStep hChain hOut
    key src hsrcLen ctr flg hKeyIn hSrcIn hCtrIn hFlgIn

/-- **Machine-code soundness for horizontal 4-way ZMM `hash_4_chunks_avx512`**:
    any object file accepted by `Accord.verify` for `hash_4_chunks_avx512` computes 4 independent
    full 1 KiB BLAKE3 chunk chaining values matching `chunkSpec` (`Blake3Spec.lean`). -/
theorem hash_4_chunks_h_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {stack : Nat} {needs : List String} {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChain kOut : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = hashChunksProc 4 stack needs kOut true)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : a.definitions[kBcast]? = some bcast4hDef)
    (hStep : a.definitions[kStep]? = some (step4hDef kCv))
    (hChain : a.definitions[kChain]? = some (chainMidDef 4 kStep kChain))
    (hOut : a.definitions[kOut]? = some (chunks4hOutDef kBcast kStep kChain)) :
    let arm := table.rows.any fun r => r.name == "svc0"
    ∀ world : List Ode.Program, Ode.Linked world a.fns →
      ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧
        ∀ s E n, a.contract.Called a.definitions arm q.base (Ode.InCode world) s E n →
          ∃ may : Ode.Perm,
            (∀ addr, may.read addr = true → a.contract.mayRead arm n s addr) ∧
            (∀ addr, may.write addr = true → a.contract.mayWrite arm n s addr) ∧
            Ode.RunsPlain world may q (fun s' =>
              a.contract.Returned arm n s s' ∧
              let r := argRegs arm
              let src := memBytes s.mem (s.reg (r[0]!)) 4096
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[1]!)) 8).toArray, by simp [memWords]⟩
              let ctr := UInt64.ofNat (s.reg (r[2]!))
              let flg := UInt8.ofNat (s.reg (r[3]!))
              memWords s'.mem (s.reg (r[4]!)) 32 =
                (List.range 32).map fun k =>
                  (chunkSpec key ((src.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flg)[k % 8]!) s :=
  hash_chunks_verified_of accepted hproc fun {_} key src hlen ctr flg {_ _ _ _} hKey hSrc hCtr hFlg =>
    chunks4hOut_has hRotr hLe32 hG hRound hPerm hCv hBcast hStep hChain hOut key src hlen ctr flg hKey hSrc hCtr hFlg

end AccordBlake3
