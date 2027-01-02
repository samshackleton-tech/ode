import AccordBlake3

/-!
# Whole-message Accord 1 BLAKE3 contracts equal `Blake3.blake3` in `Blake3Spec.lean`

This file extends `AccordBlake3.lean` to whole-message arbitrary-length (`0 B` to `< 2^62 B`)
one-shot BLAKE3 contracts:

- `blake3_hash_avx512` (x86-64 AVX-512, 4/16/32-way SIMD subtrees)
- `blake3_hash_sha3` (AArch64 NEON + `FEAT_SHA3` + scalar GPR chunks, 4/8-way SIMD subtrees)
- `blake3_hash_neon` (AArch64 plain NEON `sri32` + scalar GPR chunks, 4/8-way SIMD subtrees)

Every theorem below connects `Accord.verify_sound` (`SoundAccord1Verify.lean`) directly to
`Blake3.blake3` (covering `Blake3.hash`, `Blake3.keyed_hash`, and both phases of
`Blake3.derive_key`) in `Blake3Spec.lean`, resting on standard Lean axioms only.
-/

namespace AccordBlake3
open Accord Specified

/-! ## Canonical whole-message Accord 1 definitions -/

/-- The 14 `where`-bindings of `compress_words`, in canonical alphabetical hash order. -/
def compressWordsNames (kRound kPerm : Nat) : List Expr := [
  .use kRound (exprCons [.here 13, .here 10]),  -- 0: r4
  .use kRound (exprCons [.here 7, .param 1]),   -- 1: r1
  .use kPerm  (exprCons [.here 4]),             -- 2: m5
  .use kRound (exprCons [.here 0, .here 4]),    -- 3: r5
  .use kPerm  (exprCons [.here 10]),            -- 4: m4
  .use kRound (exprCons [.here 1, .here 8]),    -- 5: r2
  .use kRound (exprCons [.here 3, .here 2]),    -- 6: r6
  exprList [                                    -- 7: s0
    .index (.param 0) (.num 0), .index (.param 0) (.num 1),
    .index (.param 0) (.num 2), .index (.param 0) (.num 3),
    .index (.param 0) (.num 4), .index (.param 0) (.num 5),
    .index (.param 0) (.num 6), .index (.param 0) (.num 7),
    .num 1779033703, .num 3144134277, .num 1013904242, .num 2773480762,
    .op .mod (.param 3) (.op .pow (.num 2) (.num 32)),
    .op .div (.param 3) (.op .pow (.num 2) (.num 32)),
    .param 2, .param 4
  ],
  .use kPerm  (exprCons [.param 1]),            -- 8: m1
  .use kRound (exprCons [.here 6, .here 12]),   -- 9: r7
  .use kPerm  (exprCons [.here 11]),            -- 10: m3
  .use kPerm  (exprCons [.here 8]),             -- 11: m2
  .use kPerm  (exprCons [.here 2]),             -- 12: m6
  .use kRound (exprCons [.here 5, .here 11])    -- 13: r3
]

/-- `compress_words(cv, m0, block_len, counter, flags)` on a 16-word message block. -/
def compressWordsDef (kRound kPerm : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 16) (.unsigned 4), .unsigned 1, .unsigned 8, .unsigned 1]
  names := compressWordsNames kRound kPerm
  body := exprList [
    .op .xor (.index (.here 9) (.num 0)) (.index (.here 9) (.num 8)),
    .op .xor (.index (.here 9) (.num 1)) (.index (.here 9) (.num 9)),
    .op .xor (.index (.here 9) (.num 2)) (.index (.here 9) (.num 10)),
    .op .xor (.index (.here 9) (.num 3)) (.index (.here 9) (.num 11)),
    .op .xor (.index (.here 9) (.num 4)) (.index (.here 9) (.num 12)),
    .op .xor (.index (.here 9) (.num 5)) (.index (.here 9) (.num 13)),
    .op .xor (.index (.here 9) (.num 6)) (.index (.here 9) (.num 14)),
    .op .xor (.index (.here 9) (.num 7)) (.index (.here 9) (.num 15))
  ]

/-- `compress_cv` delegating to `compress_words` after loading 16 little-endian words. -/
def compressCvWrapDef (kCw kLe32 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1), .unsigned 1, .unsigned 8, .unsigned 1]
  body := .use kCw (exprCons [
    .param 0,
    exprList ((List.range 16).map fun i => .use kLe32 (exprCons [.param 1, .num i])),
    .param 2, .param 3, .param 4
  ])

def pad64ByteDef : Definition where
  params := [.list none (.unsigned 1), .int, .int, .int]
  body := .ite (.op .lt (.param 3) (.param 2)) (.index (.param 0) (.op .add (.param 1) (.param 3))) (.num 0)

def pad64WordDef (kPadB : Nat) : Definition where
  params := [.list none (.unsigned 1), .int, .int, .int]
  body := .op .mod
    (.op .add
      (.op .add
        (.op .add
          (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .mul (.num 4) (.param 3)]))
          (.op .mul (.num 256) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 1)]))))
        (.op .mul (.num 65536) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 2)]))))
      (.op .mul (.num 16777216) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 3)]))))
    (.op .pow (.num 2) (.num 32))

def pad64WordsDef (kPadW : Nat) : Definition where
  params := [.list none (.unsigned 1), .int, .int]
  body := .through .list (.op .range (.num 0) (.num 16))
    (.use kPadW (exprCons [.param 0, .param 1, .param 2, .var 0]))

def chainBlocksDef (kCv kSelf : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .unsigned 8, .unsigned 1, .unsigned 1]
  body := .ite (.op .eq (.param 3) (.num 0)) (.param 0)
    (.use kCv (exprCons [
      .use kSelf (exprCons [.param 0, .param 1, .param 2, .op .sub (.param 3) (.num 1), .param 4, .param 5, .param 6]),
      .index (.param 1) (.op .range
        (.op .add (.param 2) (.op .mul (.num 64) (.op .sub (.param 3) (.num 1))))
        (.op .add (.param 2) (.op .mul (.num 64) (.param 3)))),
      .num 64,
      .param 4,
      .ite (.op .eq (.param 3) (.num 1)) (.param 5) (.param 6)
    ]))

def chunkCvDef (kCw kCv kPadWs kChain : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .unsigned 8, .unsigned 1, .unsigned 1]
  body :=
    let kExpr := .op .div (.op .sub (.param 3) (.num 1)) (.num 64)
    let offExpr := .op .add (.param 2) (.op .mul (.num 64) kExpr)
    let remExpr := .op .sub (.param 3) (.op .mul (.num 64) kExpr)
    let chExpr := .use kChain (exprCons [.param 0, .param 1, .param 2, kExpr, .param 4, .op .bitor (.param 5) (.num 1), .param 5])
    .ite (.op .eq (.param 3) (.num 64))
      (.use kCv (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 64))),
        .num 64, .param 4, .op .bitor (.op .bitor (.param 5) (.num 3)) (.param 6)]))
      (.ite (.op .lt (.param 3) (.num 64))
        (.use kCw (exprCons [.param 0, .use kPadWs (exprCons [.param 1, .param 2, .param 3]),
          .op .mod (.param 3) (.num 256), .param 4, .op .bitor (.op .bitor (.param 5) (.num 3)) (.param 6)]))
        (.ite (.op .eq (.op .mod (.param 3) (.num 64)) (.num 0))
          (.use kCv (exprCons [chExpr, .index (.param 1) (.op .range offExpr (.op .add offExpr (.num 64))),
            .num 64, .param 4, .op .bitor (.op .bitor (.param 5) (.num 2)) (.param 6)]))
          (.use kCw (exprCons [chExpr, .use kPadWs (exprCons [.param 1, offExpr, remExpr]),
            .op .mod remExpr (.num 256), .param 4, .op .bitor (.op .bitor (.param 5) (.num 2)) (.param 6)]))))

def parentCvDef (kCw : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 8) (.unsigned 4), .list (some 8) (.unsigned 4), .unsigned 1, .unsigned 1]
  body := .use kCw (exprCons [
    .param 0,
    exprList ((List.range 8).map (fun i => .index (.param 1) (.num i)) ++
              (List.range 8).map (fun i => .index (.param 2) (.num i))),
    .num 64, .num 0, .op .bitor (.op .bitor (.param 3) (.num 4)) (.param 4)
  ])

/-- `parentsW(key, cvs, flags)` compressing `w` pairs of 8-word CVs into `8 * w` words (`w = 4, 8, 16`). -/
def parentsDef (w kParent : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some (16 * w)) (.unsigned 4), .unsigned 1]
  body :=
    let base := .op .mul (.num 16) (.op .div (.var 0) (.num 8))
    let atIdx (off : Nat) : Expr := if off == 0 then .index (.param 1) base else .index (.param 1) (.op .add base (.num off))
    .through .list (.op .range (.num 0) (.num (8 * w)))
      (.index (.use kParent (exprCons [
        .param 0,
        exprList ((List.range 8).map atIdx),
        exprList ((List.range 8).map fun i => atIdx (8 + i)),
        .param 2, .num 0
      ])) (.op .mod (.var 0) (.num 8)))

def reduce4Def (kParent : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 32) (.unsigned 4), .unsigned 1, .unsigned 1]
  body :=
    let slice8 (off : Nat) : Expr := exprList ((List.range 8).map fun i => .index (.param 1) (.num (off + i)))
    .use kParent (exprCons [
      .param 0,
      .use kParent (exprCons [.param 0, slice8 0, slice8 8, .param 2, .num 0]),
      .use kParent (exprCons [.param 0, slice8 16, slice8 24, .param 2, .num 0]),
      .param 2, .param 3
    ])

/-- Comprehension broadcast `list k in 0..<8*w of key[k div w]` into transposed `w`-lane layout. -/
def bcastListDef (w : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4)]
  body := .through .list (.op .range (.num 0) (.num (8 * w)))
    (.index (.param 0) (.op .div (.var 0) (.num w)))

theorem bcastList_ok {defs : List Definition} {w kBcast : Nat} (hw : 0 < w)
    (hBcast : defs[kBcast]? = some (bcastListDef w)) : BcastOk defs w kBcast := by
  intro E key eKey hKey
  refine Has.use hBcast (hKey.cons Has.nil) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [bcastListDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; exact has_vec key
  · let E0 : Env := { params := [valVec key], names := [] }
    dsimp only [bcastListDef]
    have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num (8 * w))
    have hth : Has defs E0 (.through .list (.op .range (.num 0) (.num (8 * w))) (.index (.param 0) (.op .div (.var 0) (.num w))))
        (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k => valU32 key[k.toNat / w]!
          | _ => .int 0)) := by
      refine Has.through_list hrange ?_
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩
      let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
      have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
      have hdiv : Has defs Ek (.op .div (.var 0) (.num w)) (.int (k / w : Nat)) :=
        hvar.op (Has.num w) (by simp only [Op.apply, show (0 : Int) < (w : Nat) by omega, ite_true, fdiv_nat])
      have hi8 : k / w < 8 := Nat.div_lt_of_lt_mul (by omega)
      have hkp : Has defs Ek (.param 0) (valVec key) := Has.param (E := Ek) (k := 0) (by simp [Ek, E0])
      refine hkp.index hdiv ?_
      dsimp only
      rw [Int.toNat_natCast, getElem!_pos key (k / w) hi8]
      exact elem_vec key ⟨k / w, hi8⟩
    have hEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 key[k.toNat / w]!
        | _ => .int 0) = valWords (transposedLanes w (fun _ => key)) := by
      simp only [valWords, transposedLanes, List.map_map, Function.comp_def, Int.toNat_natCast]
    rw [← hEq]; exact hth

def sub4Def (kRed4 kChunks4 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 4096) (.unsigned 1), .unsigned 8, .unsigned 1, .unsigned 1]
  body := .use kRed4 (exprCons [.param 0, .use kChunks4 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3, .param 4])

def sub8Def (kRed4 kP4 kChunks8 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 8192) (.unsigned 1), .unsigned 8, .unsigned 1, .unsigned 1]
  body := .use kRed4 (exprCons [
    .param 0,
    .use kP4 (exprCons [.param 0, .use kChunks8 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3]),
    .param 3, .param 4
  ])

def sub16Def (kRed4 kP4 kP8 kChunks16 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 16384) (.unsigned 1), .unsigned 8, .unsigned 1, .unsigned 1]
  body := .use kRed4 (exprCons [
    .param 0,
    .use kP4 (exprCons [.param 0,
      .use kP8 (exprCons [.param 0, .use kChunks16 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3]),
      .param 3]),
    .param 3, .param 4
  ])

def sub32Def (kRed4 kP4 kP8 kP16 kChunks32 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 32768) (.unsigned 1), .unsigned 8, .unsigned 1, .unsigned 1]
  body := .use kRed4 (exprCons [
    .param 0,
    .use kP4 (exprCons [.param 0,
      .use kP8 (exprCons [.param 0,
        .use kP16 (exprCons [.param 0, .use kChunks32 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3]),
        .param 3]),
      .param 3]),
    .param 3, .param 4
  ])

def topLimitAvx512Def : Definition where
  params := [.int]
  body :=
    .ite (.op .le (.param 0) (.num 1024)) (.num 0)
      (.ite (.op .le (.param 0) (.num 4096)) (.num 4095)
        (.ite (.op .le (.param 0) (.num 16384)) (.num 16383)
          (.ite (.op .le (.param 0) (.num 65536)) (.num 65535)
            (.ite (.op .le (.param 0) (.num 1048576)) (.num 1048575)
              (.num 4611686018427387903)))))

def topLimitArm64Def : Definition where
  params := [.int]
  body :=
    .ite (.op .le (.param 0) (.num 1024)) (.num 0)
      (.ite (.op .le (.param 0) (.num 4096)) (.num 4095)
        (.ite (.op .le (.param 0) (.num 8192)) (.num 8191)
          (.ite (.op .le (.param 0) (.num 65536)) (.num 65535)
            (.ite (.op .le (.param 0) (.num 1048576)) (.num 1048575)
              (.num 4611686018427387903)))))

def treeAtAvx512Def (kChunk kParent kSub4 kSub16 kSub32 kSelf : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .int, .unsigned 1, .unsigned 1]
  body :=
    let ctrExpr := .op .mod (.op .div (.param 2) (.num 1024)) (.op .pow (.num 2) (.num 64))
    let half := .op .div (.param 4) (.num 2)
    let cut := .op .add half (.num 1)
    .ite (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0)))
      (.use kChunk (exprCons [.param 0, .param 1, .param 2, .param 3, ctrExpr, .param 5, .param 6]))
      (.ite (.op .eq (.param 3) (.num 32768))
        (.use kSub32 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 32768))), ctrExpr, .param 5, .param 6]))
        (.ite (.op .eq (.param 3) (.num 16384))
          (.use kSub16 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 16384))), ctrExpr, .param 5, .param 6]))
          (.ite (.op .eq (.param 3) (.num 4096))
            (.use kSub4 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 4096))), ctrExpr, .param 5, .param 6]))
            (.ite (.op .le (.param 3) cut)
              (.use kSelf (exprCons [.param 0, .param 1, .param 2, .param 3, half, .param 5, .param 6]))
              (.use kParent (exprCons [
                .param 0,
                .use kSelf (exprCons [.param 0, .param 1, .param 2, cut, half, .param 5, .num 0]),
                .use kSelf (exprCons [.param 0, .param 1, .op .add (.op .add (.param 2) half) (.num 1), .op .sub (.param 3) cut, half, .param 5, .num 0]),
                .param 5, .param 6
              ]))))))

def treeAtArm64Def (kChunk kParent kSub4 kSub8 kSelf : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .int, .unsigned 1, .unsigned 1]
  body :=
    let ctrExpr := .op .mod (.op .div (.param 2) (.num 1024)) (.op .pow (.num 2) (.num 64))
    let half := .op .div (.param 4) (.num 2)
    let cut := .op .add half (.num 1)
    .ite (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0)))
      (.use kChunk (exprCons [.param 0, .param 1, .param 2, .param 3, ctrExpr, .param 5, .param 6]))
      (.ite (.op .eq (.param 3) (.num 8192))
        (.use kSub8 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 8192))), ctrExpr, .param 5, .param 6]))
        (.ite (.op .eq (.param 3) (.num 4096))
          (.use kSub4 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 4096))), ctrExpr, .param 5, .param 6]))
          (.ite (.op .le (.param 3) cut)
            (.use kSelf (exprCons [.param 0, .param 1, .param 2, .param 3, half, .param 5, .param 6]))
            (.use kParent (exprCons [
              .param 0,
              .use kSelf (exprCons [.param 0, .param 1, .param 2, cut, half, .param 5, .num 0]),
              .use kSelf (exprCons [.param 0, .param 1, .op .add (.op .add (.param 2) half) (.num 1), .op .sub (.param 3) cut, half, .param 5, .num 0]),
              .param 5, .param 6
            ])))))

/-- Canonical whole-message procedure contract (`blake3_hash_{avx512,sha3,neon}`). -/
def blake3HashProc (needs : List String) (kTree kTop : Nat) : Procedure where
  takes := [.list none (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 1, .list (some 8) (.unsigned 4)]
  requires := [.op .lt (.len (.param 0)) (.num 4611686018427387904)]
  mayChange := [3]
  mayReveal := [Expr.len (.param 0), Expr.param 2]
  stack := stackExpr 24576
  needs := needs
  ensures := [.op .eq (.param 3) (.use kTree (exprCons [
    .param 1, .param 0, .num 0, .len (.param 0),
    .use kTop (exprCons [.len (.param 0)]), .param 2, .num 8
  ]))]

/-! ## Evaluation lemmas for `compress_words`, `compress_cv`, `pad64_words`, `chunk_cv`, `parent_cv` -/

/-- The 8-word chaining value (if `root = 0`) or 8-word root hash (if `root = 8`) of a `Blake3.Node`. -/
def nodeCv (nd : Blake3.Node) (root : UInt8) : Vector UInt32 8 :=
  Blake3.first8 (Blake3.BLAKE3_COMPRESS nd.h nd.m nd.t nd.len (nd.flags ||| root.toUInt32))

theorem nodeCv_zero (nd : Blake3.Node) : nodeCv nd 0 = nd.cv := by
  unfold nodeCv Blake3.Node.cv
  have h : nd.flags ||| (0 : UInt8).toUInt32 = nd.flags := by
    apply UInt32.toNat_inj.mp; simp
  rw [h]

theorem compress_words_has {defs : List Definition} {kRotr kG kRound kPerm kCw : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    {E : Env} {ecv em elen ectr eflg : Expr}
    (h : Vector UInt32 8) (m0 : Vector UInt32 16) (len : UInt8) (t : UInt64) (flags : UInt8)
    (hcv : Has defs E ecv (valVec h)) (hm : Has defs E em (valVec m0))
    (hl : Has defs E elen (valU8 len)) (ht : Has defs E ectr (.int t.toNat)) (hf : Has defs E eflg (valU8 flags)) :
    Has defs E (.use kCw (exprCons [ecv, em, elen, ectr, eflg]))
      (valVec (Blake3.first8 (Blake3.BLAKE3_COMPRESS h m0 t len.toUInt32 flags.toUInt32))) := by
  refine Has.use hCw (Has.cons hcv (Has.cons hm (Has.cons hl (Has.cons ht (Has.cons hf Has.nil))))) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [compressWordsDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec h
    · exact has_vec m0
    · exact has_u8 len
    · exact has_u64 t
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec h, valVec m0, valU8 len, .int t.toNat, valU8 flags], names := compressWordsNames kRound kPerm }
    have hAt (i : Fin 8) : Has defs E0 (.index (.param 0) (.num i.val)) (valU32 h[i]) :=
      (Has.param rfl).index (Has.num i.val) (elem_vec h i)
    have hlenU : Has defs E0 (.param 2) (valU32 len.toUInt32) := by
      have : valU8 len = valU32 len.toUInt32 := by simp [valU8, valU32]
      rw [← this]; exact Has.param rfl
    have hflgU : Has defs E0 (.param 4) (valU32 flags.toUInt32) := by
      have : valU8 flags = valU32 flags.toUInt32 := by simp [valU8, valU32]
      rw [← this]; exact Has.param rfl
    have hs0 : Has defs E0 (.here 7) (valVec (Specified.begin_ h t len.toUInt32 flags.toUInt32)) := by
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
    have hr1 : Has defs E0 (.here 1) (valVec r1) := Has.here rfl (round_has hRotr hG hRound s0 m0 hs0 (Has.param rfl))
    have hm1 : Has defs E0 (.here 8) (valVec m1) := Has.here rfl (permute_has hPerm m0 (Has.param rfl))
    have hr2 : Has defs E0 (.here 5) (valVec r2) := Has.here rfl (round_has hRotr hG hRound r1 m1 hr1 hm1)
    have hm2 : Has defs E0 (.here 11) (valVec m2) := Has.here rfl (permute_has hPerm m1 hm1)
    have hr3 : Has defs E0 (.here 13) (valVec r3) := Has.here rfl (round_has hRotr hG hRound r2 m2 hr2 hm2)
    have hm3 : Has defs E0 (.here 10) (valVec m3) := Has.here rfl (permute_has hPerm m2 hm2)
    have hr4 : Has defs E0 (.here 0) (valVec r4) := Has.here rfl (round_has hRotr hG hRound r3 m3 hr3 hm3)
    have hm4 : Has defs E0 (.here 4) (valVec m4) := Has.here rfl (permute_has hPerm m3 hm3)
    have hr5 : Has defs E0 (.here 3) (valVec r5) := Has.here rfl (round_has hRotr hG hRound r4 m4 hr4 hm4)
    have hm5 : Has defs E0 (.here 2) (valVec m5) := Has.here rfl (permute_has hPerm m4 hm4)
    have hr6 : Has defs E0 (.here 6) (valVec r6) := Has.here rfl (round_has hRotr hG hRound r5 m5 hr5 hm5)
    have hm6 : Has defs E0 (.here 12) (valVec m6) := Has.here rfl (permute_has hPerm m5 hm5)
    have hr7 : Has defs E0 (.here 9) (valVec (Specified.turns 7 s0 m0)) :=
      Has.here rfl (round_has hRotr hG hRound r6 m6 hr6 hm6)
    let r7 := Specified.turns 7 s0 m0
    have rAt (i : Fin 16) : Has defs E0 (.index (.here 9) (.num i.val)) (valU32 r7[i]) :=
      hr7.index (Has.num i.val) (elem_vec r7 i)
    rw [Specified.compress_is]
    unfold valVec valWords; rw [first8_end r7 h]
    exact Has.list (
      Has.cons (has_u32_xor (rAt 0) (rAt 8)) (Has.cons (has_u32_xor (rAt 1) (rAt 9))
      (Has.cons (has_u32_xor (rAt 2) (rAt 10)) (Has.cons (has_u32_xor (rAt 3) (rAt 11))
      (Has.cons (has_u32_xor (rAt 4) (rAt 12)) (Has.cons (has_u32_xor (rAt 5) (rAt 13))
      (Has.cons (has_u32_xor (rAt 6) (rAt 14)) (Has.cons (has_u32_xor (rAt 7) (rAt 15)) Has.nil))))))))

theorem compress_cv_wrap_ok {defs : List Definition} {kRotr kLe32 kG kRound kPerm kCw kCv : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32)) :
    CompressCvOk defs kCv := by
  intro E h bs hlen len t flags ecv eb elen ectr eflg hcv hb hl ht hf
  refine Has.use hCv (Has.cons hcv (Has.cons hb (Has.cons hl (Has.cons ht (Has.cons hf Has.nil))))) rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [compressCvWrapDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec h
    · exact has_bytes_fixed hlen
    · exact has_u8 len
    · exact has_u64 t
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec h, valBytes bs, valU8 len, .int t.toNat, valU8 flags], names := [] }
    let m0 := Blake3.wordsLE ⟨bs.toArray⟩ 0 16
    have m0i (i : Fin 16) : Has defs E0 (.use kLe32 (exprCons [.param 1, .num i.val])) (valU32 m0[i]) :=
      le32_has hLe32 hlen i (Has.param rfl) (Has.num i.val)
    have hm0List : m0.toList = [m0[0], m0[1], m0[2], m0[3], m0[4], m0[5], m0[6], m0[7],
        m0[8], m0[9], m0[10], m0[11], m0[12], m0[13], m0[14], m0[15]] := by
      obtain ⟨⟨l⟩, hl⟩ := m0
      match l, hl with | [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_], _ => rfl
    have hm0 : Has defs E0 (exprList ((List.range 16).map fun i => .use kLe32 (exprCons [.param 1, .num i]))) (valVec m0) := by
      unfold valVec valWords; rw [hm0List]
      exact Has.list (
        Has.cons (m0i 0) (Has.cons (m0i 1) (Has.cons (m0i 2) (Has.cons (m0i 3)
        (Has.cons (m0i 4) (Has.cons (m0i 5) (Has.cons (m0i 6) (Has.cons (m0i 7)
        (Has.cons (m0i 8) (Has.cons (m0i 9) (Has.cons (m0i 10) (Has.cons (m0i 11)
        (Has.cons (m0i 12) (Has.cons (m0i 13) (Has.cons (m0i 14) (Has.cons (m0i 15) Has.nil))))))))))))))))
    exact compress_words_has hRotr hG hRound hPerm hCw h m0 len t flags
      (Has.param rfl) hm0 (Has.param rfl) (Has.param rfl) (Has.param rfl)

theorem pad64Byte_has {defs : List Definition} {E : Env} {kPadB : Nat}
    (hPadB : defs[kPadB]? = some pad64ByteDef)
    (src : List UInt8) (pos n j : Nat) (hfit : pos + n ≤ src.length)
    {eSrc ePos en ej : Expr}
    (hSrc : Has defs E eSrc (valBytes src)) (hPos : Has defs E ePos (.int pos))
    (hn : Has defs E en (.int n)) (hj : Has defs E ej (.int j)) :
    Has defs E (.use kPadB (exprCons [eSrc, ePos, en, ej]))
      (.int (ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ j).toNat) := by
  have hargs := hSrc.cons (hPos.cons (hn.cons (hj.cons Has.nil)))
  refine Has.use hPadB hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [pad64ByteDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_bytes_dyn src
    · simp [Kind.has]
    · simp [Kind.has]
    · simp [Kind.has]
  · let E0 : Env := { params := [valBytes src, .int pos, .int n, .int j], names := [] }
    by_cases hlt : j < n
    · have hcond : Has defs E0 (.op .lt (.param 3) (.param 2)) (.bool true) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.param (E := E0) (k := 2) rfl)
          (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
      refine Has.ite hcond ?_
      have hidx : Has defs E0 (.op .add (.param 1) (.param 3)) (.int (pos + j : Nat)) :=
        (Has.param (E := E0) (k := 1) rfl).op (Has.param (E := E0) (k := 3) rfl)
          (by simp only [Op.apply]; norm_cast)
      have hget : ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ j = src[pos + j]'(by omega) := by
        have hlen : ((src.drop pos).take n).length = n := by simp; omega
        have hge : ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ j =
            (((src.drop pos).take n).toArray)[j]! := rfl
        rw [hge, getElem!_pos ((src.drop pos).take n).toArray j (by simp [hlen, hlt])]
        simp [List.getElem_take, List.getElem_drop]
      rw [hget]
      exact (Has.param (E := E0) (k := 0) rfl).index hidx (elem_bytes (by omega))
    · have hcond : Has defs E0 (.op .lt (.param 3) (.param 2)) (.bool false) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.param (E := E0) (k := 2) rfl)
          (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
      refine Has.ite hcond ?_
      have hget : (ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ j).toNat = 0 := by
        have hlen : ((src.drop pos).take n).length = n := by simp; omega
        have hge : ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ j =
            (((src.drop pos).take n).toArray)[j]! := rfl
        rw [hge, getElem!_neg _ _ (by simp [hlen]; omega)]
        rfl
      rw [hget]; exact Has.num 0

theorem pad64Word_has {defs : List Definition} {E : Env} {kPadB kPadW : Nat}
    (hPadB : defs[kPadB]? = some pad64ByteDef)
    (hPadW : defs[kPadW]? = some (pad64WordDef kPadB))
    (src : List UInt8) (pos n : Nat) (hfit : pos + n ≤ src.length) (i : Fin 16)
    {eSrc ePos en ei : Expr}
    (hSrc : Has defs E eSrc (valBytes src)) (hPos : Has defs E ePos (.int pos))
    (hn : Has defs E en (.int n)) (hi : Has defs E ei (.int i.val)) :
    Has defs E (.use kPadW (exprCons [eSrc, ePos, en, ei]))
      (valU32 (Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ 0 16)[i]) := by
  have hargs := hSrc.cons (hPos.cons (hn.cons (hi.cons Has.nil)))
  refine Has.use hPadW hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [pad64WordDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_bytes_dyn src
    · simp [Kind.has]
    · simp [Kind.has]
    · simp [Kind.has]
  · let E0 : Env := { params := [valBytes src, .int pos, .int n, .int i.val], names := [] }
    let ba : ByteArray := ⟨((src.drop pos).take n).toArray⟩
    have h4i : Has defs E0 (.op .mul (.num 4) (.param 3)) (.int (4 * i.val : Nat)) :=
      (Has.num 4).op (Has.param (E := E0) (k := 3) rfl) (by simp only [Op.apply]; norm_cast)
    have h4i1 : Has defs E0 (.op .add (.op .mul (.num 4) (.param 3)) (.num 1)) (.int (4 * i.val + 1 : Nat)) :=
      h4i.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
    have h4i2 : Has defs E0 (.op .add (.op .mul (.num 4) (.param 3)) (.num 2)) (.int (4 * i.val + 2 : Nat)) :=
      h4i.op (Has.num 2) (by simp only [Op.apply]; norm_cast)
    have h4i3 : Has defs E0 (.op .add (.op .mul (.num 4) (.param 3)) (.num 3)) (.int (4 * i.val + 3 : Nat)) :=
      h4i.op (Has.num 3) (by simp only [Op.apply]; norm_cast)
    let b0 := ba.get! (4 * i.val); let b1 := ba.get! (4 * i.val + 1)
    let b2 := ba.get! (4 * i.val + 2); let b3 := ba.get! (4 * i.val + 3)
    have hb0 := pad64Byte_has hPadB src pos n (4 * i.val) hfit (Has.param (k := 0) rfl) (Has.param (k := 1) rfl) (Has.param (k := 2) rfl) h4i
    have hb1 := pad64Byte_has hPadB src pos n (4 * i.val + 1) hfit (Has.param (k := 0) rfl) (Has.param (k := 1) rfl) (Has.param (k := 2) rfl) h4i1
    have hb2 := pad64Byte_has hPadB src pos n (4 * i.val + 2) hfit (Has.param (k := 0) rfl) (Has.param (k := 1) rfl) (Has.param (k := 2) rfl) h4i2
    have hb3 := pad64Byte_has hPadB src pos n (4 * i.val + 3) hfit (Has.param (k := 0) rfl) (Has.param (k := 1) rfl) (Has.param (k := 2) rfl) h4i3
    have hm1 : Has defs E0 (.op .mul (.num 256) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 1)])))
        (.int (256 * b1.toNat : Nat)) :=
      (Has.num 256).op hb1 (by simp only [Op.apply]; norm_cast)
    have hm2 : Has defs E0 (.op .mul (.num 65536) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 2)])))
        (.int (65536 * b2.toNat : Nat)) :=
      (Has.num 65536).op hb2 (by simp only [Op.apply]; norm_cast)
    have hm3 : Has defs E0 (.op .mul (.num 16777216) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 3)])))
        (.int (16777216 * b3.toNat : Nat)) :=
      (Has.num 16777216).op hb3 (by simp only [Op.apply]; norm_cast)
    have ha1 : Has defs E0 (.op .add (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .mul (.num 4) (.param 3)]))
        (.op .mul (.num 256) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 1)]))))
        (.int (b0.toNat + 256 * b1.toNat : Nat)) :=
      hb0.op hm1 (by simp only [Op.apply]; norm_cast)
    have ha2 : Has defs E0 (.op .add
        (.op .add (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .mul (.num 4) (.param 3)]))
          (.op .mul (.num 256) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 1)]))))
        (.op .mul (.num 65536) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 2)]))))
        (.int (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat : Nat)) :=
      ha1.op hm2 (by simp only [Op.apply]; norm_cast)
    have ha3 : Has defs E0 (.op .add
        (.op .add
          (.op .add (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .mul (.num 4) (.param 3)]))
            (.op .mul (.num 256) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 1)]))))
          (.op .mul (.num 65536) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 2)]))))
        (.op .mul (.num 16777216) (.use kPadB (exprCons [.param 0, .param 1, .param 2, .op .add (.op .mul (.num 4) (.param 3)) (.num 3)]))))
        (.int (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat)) :=
      ha2.op hm3 (by simp only [Op.apply]; norm_cast)
    have hpow : Has defs E0 (.op .pow (.num 2) (.num 32)) (.int (2 ^ 32 : Nat)) :=
      (Has.num 2).op (Has.num 32) (by simp [Op.apply])
    refine ha3.op hpow ?_
    simp only [Op.apply, show (0 : Int) < (2 ^ 32 : Nat) by decide, ite_true, fmod_nat, valU32]
    congr 1
    have hlt : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 2 ^ 32 := by
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt; omega
    rw [Nat.mod_eq_of_lt hlt]
    have hw := Specified.word_of b0 b1 b2 b3
    have hwv : (Blake3.wordsLE ba 0 16)[i] =
        (b0.toUInt32 <<< 0) ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
      simp [Blake3.wordsLE, b0, b1, b2, b3]
    rw [hwv]
    have hwNat : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat =
        ((b0.toUInt32 <<< 0) ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat := by
      have h := congrArg (·.val) hw
      simpa [Specified.W, Blake3Words.word, Nat.mod_eq_of_lt hlt] using h.symm
    exact congrArg (fun n : Nat => Val.int n) hwNat

theorem pad64Words_has {defs : List Definition} {E : Env} {kPadB kPadW kPadWs : Nat}
    (hPadB : defs[kPadB]? = some pad64ByteDef)
    (hPadW : defs[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : defs[kPadWs]? = some (pad64WordsDef kPadW))
    (src : List UInt8) (pos n : Nat) (hfit : pos + n ≤ src.length)
    {eSrc ePos en : Expr}
    (hSrc : Has defs E eSrc (valBytes src)) (hPos : Has defs E ePos (.int pos)) (hn : Has defs E en (.int n)) :
    Has defs E (.use kPadWs (exprCons [eSrc, ePos, en]))
      (valVec (Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ 0 16)) := by
  have hargs := hSrc.cons (hPos.cons (hn.cons Has.nil))
  refine Has.use hPadWs hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [pad64WordsDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_bytes_dyn src
    · simp [Kind.has]
    · simp [Kind.has]
  · let E0 : Env := { params := [valBytes src, .int pos, .int n], names := [] }
    let m0 := Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ 0 16
    have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num 16)
    have hth : Has defs E0 (pad64WordsDef kPadW).body
        (.list (((List.range 16).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k => valU32 m0[k.toNat]!
          | _ => .int 0)) := by
      refine Has.through_list hrange ?_
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩
      let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
      have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
      have hp := pad64Word_has hPadB hPadW src pos n hfit ⟨k, hk⟩
        (Has.param (k := 0) (by simp [Ek, E0])) (Has.param (k := 1) (by simp [Ek, E0])) (Has.param (k := 2) (by simp [Ek, E0])) hvar
      have hget : m0[k]! = m0[k]'hk := getElem!_pos m0 k hk
      dsimp only
      rw [Int.toNat_natCast, hget]; exact hp
    have hEqList : (((List.range 16).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 m0[k.toNat]!
        | _ => .int 0) = m0.toList.map valU32 := by
      rw [List.map_map]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk16 : k < 16 := by simpa using hk1
        rw [List.getElem_map, List.getElem_range]
        dsimp only [Function.comp_def]
        rw [Int.toNat_natCast, getElem!_pos m0 k hk16, List.getElem_map]
        rfl
    have hEq : Val.list (((List.range 16).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 m0[k.toNat]!
        | _ => .int 0) = valVec m0 := congrArg Val.list hEqList
    rw [← hEq]; exact hth

theorem chainBlocks_has {defs : List Definition} {kCv kChain : Nat}
    (hCv : CompressCvOk defs kCv) (hChain : defs[kChain]? = some (chainBlocksDef kCv kChain))
    (key : Vector UInt32 8) (src : List UInt8) (pos : Nat) (ctr : UInt64) (fFirst fMid : UInt8) :
    ∀ (k : Nat), pos + 64 * k ≤ src.length → ∀ {E : Env} {eKey eSrc ePos ek eCtr eF1 eF2 : Expr},
      Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
      Has defs E ePos (.int pos) → Has defs E ek (.int k) →
      Has defs E eCtr (.int ctr.toNat) → Has defs E eF1 (valU8 fFirst) → Has defs E eF2 (valU8 fMid) →
      Has defs E (.use kChain (exprCons [eKey, eSrc, ePos, ek, eCtr, eF1, eF2]))
        (valVec (chainSpec key (src.drop pos) k ctr fFirst fMid)) := by
  intro k
  induction k with
  | zero =>
    intro _ E eKey eSrc ePos ek eCtr eF1 eF2 hK hS hP hk hC h1 h2
    have hargs := hK.cons (hS.cons (hP.cons (hk.cons (hC.cons (h1.cons (h2.cons Has.nil))))))
    refine Has.use hChain hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [chainBlocksDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u64 ctr
      · exact has_u8 fFirst
      · exact has_u8 fMid
    · let E0 : Env := { params := [valVec key, valBytes src, .int pos, .int 0, .int ctr.toNat, valU8 fFirst, valU8 fMid], names := [] }
      have heq0 : Has defs E0 (.op .eq (.param 3) (.num 0)) (.bool true) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.num 0) (by decide)
      exact Has.ite heq0 (Has.param (E := E0) (k := 0) rfl)
  | succ k ih =>
    intro hfit E eKey eSrc ePos ek eCtr eF1 eF2 hK hS hP hk hC h1 h2
    have hargs := hK.cons (hS.cons (hP.cons (hk.cons (hC.cons (h1.cons (h2.cons Has.nil))))))
    refine Has.use hChain hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [chainBlocksDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u64 ctr
      · exact has_u8 fFirst
      · exact has_u8 fMid
    · let E0 : Env := { params := [valVec key, valBytes src, .int pos, .int (k + 1 : Nat), .int ctr.toNat, valU8 fFirst, valU8 fMid], names := [] }
      have hne : Has defs E0 (.op .eq (.param 3) (.num 0)) (.bool false) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.num 0)
          (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hne ?_
      have hsub : Has defs E0 (.op .sub (.param 3) (.num 1)) (.int k) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
      have hrec := ih (by omega) (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
        (Has.param (E := E0) (k := 2) rfl) hsub (Has.param (E := E0) (k := 4) rfl)
        (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
      have hlo : Has defs E0 (.op .add (.param 2) (.op .mul (.num 64) (.op .sub (.param 3) (.num 1))))
          (.int (pos + 64 * k : Nat)) :=
        (Has.param (E := E0) (k := 2) rfl).op ((Has.num 64).op hsub (by simp only [Op.apply]; norm_cast))
          (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs E0 (.op .add (.param 2) (.op .mul (.num 64) (.param 3)))
          (.int (pos + 64 * (k + 1) : Nat)) :=
        (Has.param (E := E0) (k := 2) rfl).op ((Has.num 64).op (Has.param (E := E0) (k := 3) rfl)
          (by simp only [Op.apply]; norm_cast)) (by simp only [Op.apply]; norm_cast)
      have hrng : Has defs E0 (.op .range
            (.op .add (.param 2) (.op .mul (.num 64) (.op .sub (.param 3) (.num 1))))
            (.op .add (.param 2) (.op .mul (.num 64) (.param 3))))
          (.list ((List.range ((pos + 64 * (k + 1)) - (pos + 64 * k))).map fun (t : Nat) => .int ((pos + 64 * k : Nat) + t))) := by
        refine hlo.op hhi ?_
        simp only [Op.apply]
        have : ((pos + 64 * (k + 1) : Nat) : Int) - ((pos + 64 * k : Nat) : Int) =
            ((pos + 64 * (k + 1) - (pos + 64 * k) : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      have hsub64 : (pos + 64 * (k + 1)) - (pos + 64 * k) = 64 := by omega
      have hblk : Has defs E0 (.index (.param 1) (.op .range
            (.op .add (.param 2) (.op .mul (.num 64) (.op .sub (.param 3) (.num 1))))
            (.op .add (.param 2) (.op .mul (.num 64) (.param 3)))))
          (valBytes ((src.drop (pos + 64 * k)).take 64)) := by
        have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
        rwa [hsub64] at h
      have hflg : Has defs E0 (.ite (.op .eq (.param 3) (.num 1)) (.param 5) (.param 6))
          (valU8 (if k = 0 then fFirst else fMid)) := by
        cases k with
        | zero =>
          have heq1 : Has defs E0 (.op .eq (.param 3) (.num 1)) (.bool true) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1) (by decide)
          exact Has.ite heq1 (Has.param (E := E0) (k := 5) rfl)
        | succ k' =>
          have hne1 : Has defs E0 (.op .eq (.param 3) (.num 1)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          exact Has.ite hne1 (Has.param (E := E0) (k := 6) rfl)
      have hblkLen : ((src.drop (pos + 64 * k)).take 64).length = 64 := by simp; omega
      have hstep := hCv (chainSpec key (src.drop pos) k ctr fFirst fMid) hblkLen 64 ctr
        (if k = 0 then fFirst else fMid) hrec hblk (Has.num 64) (Has.param (E := E0) (k := 4) rfl) hflg
      have hdrop : (src.drop (pos + 64 * k)).take 64 = ((src.drop pos).drop (64 * k)).take 64 := by
        rw [List.drop_drop]
      dsimp only [chainBlocksDef]
      simpa [chainSpec, hdrop, E0] using hstep

/-- Relating `chainSpec` on `k` full 64-byte blocks to the loop inside `Blake3.chunkNode`. -/
theorem chainSpec_eq_foldl (key : Vector UInt32 8) (mode : UInt8) (src : List UInt8) (pos n : Nat)
    (ctr : Nat) (hfit : pos + n ≤ src.length) :
    ∀ k, 64 * k ≤ n → k ≤ (n - 1) / 64 →
      chainSpec key (src.drop pos) k ctr.toUInt64 (mode ||| 1) mode =
      (List.range' 0 k).foldl
        (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h
          (Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ (64 * j) 16)
          ctr.toUInt64 64
          (mode.toUInt32 ||| (if j = 0 then Blake3.CHUNK_START else 0) |||
            (if j + 1 = Blake3.blockCount n then Blake3.CHUNK_END else 0))))
        key := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro h64 hkle
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    simp only [chainSpec, ← ih (by omega) (by omega)]
    have hbc : Blake3.blockCount n = (n - 1) / 64 + 1 := by unfold Blake3.blockCount; omega
    have hnotlast : ¬ (k + 1 = Blake3.blockCount n) := by omega
    have hfl : (if k = 0 then mode ||| 1 else mode).toUInt32 =
        mode.toUInt32 ||| (if k = 0 then Blake3.CHUNK_START else 0) |||
          (if k + 1 = Blake3.blockCount n then Blake3.CHUNK_END else 0) := by
      rw [ite_eq_right hnotlast]
      by_cases hk0 : k = 0
      · subst hk0; simp [Blake3.CHUNK_START]
      · simp [hk0]
    have hwords : Blake3.wordsLE ⟨(((src.drop pos).drop (64 * k)).take 64).toArray⟩ 0 16 =
        Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ (64 * k) 16 := by
      ext j hj
      simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
      have hb : ∀ r < 4,
          (ByteArray.get! ⟨(((src.drop pos).drop (64 * k)).take 64).toArray⟩ (4 * j + r)) =
          (ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ (64 * k + 4 * j + r)) := by
        intro r hr
        have hlt1 : 4 * j + r < (((src.drop pos).drop (64 * k)).take 64).length := by simp; omega
        have hlt2 : 64 * k + 4 * j + r < ((src.drop pos).take n).length := by simp; omega
        show ((((src.drop pos).drop (64 * k)).take 64).toArray)[4 * j + r]! =
             (((src.drop pos).take n).toArray)[64 * k + 4 * j + r]!
        rw [getElem!_pos _ _ (by simpa using hlt1), getElem!_pos _ _ (by simpa using hlt2)]
        simp [List.getElem_take, List.getElem_drop, Nat.add_assoc]
      rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    rw [hfl, hwords]

theorem chunkNode_eq (key : Vector UInt32 8) (mode : UInt32) (c : ByteArray) (i n : Nat) (sz : c.size = n) :
    Blake3.chunkNode key mode c i =
      { h := (List.range' 0 ((n - 1) / 64)).foldl
          (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE c (64 * j) 16) i.toUInt64 64
            (mode ||| (if j = 0 then Blake3.CHUNK_START else 0) |||
              (if j + 1 = Blake3.blockCount n then Blake3.CHUNK_END else 0)))) key
        m := Blake3.wordsLE c (64 * ((n - 1) / 64)) 16
        t := i.toUInt64
        len := (n - 64 * ((n - 1) / 64)).toUInt32
        flags := mode ||| (if (n - 1) / 64 = 0 then Blake3.CHUNK_START else 0) |||
          (if (n - 1) / 64 + 1 = Blake3.blockCount n then Blake3.CHUNK_END else 0) } := by
  have blocks : Blake3.blockCount n = (n - 1) / 64 + 1 := by unfold Blake3.blockCount; omega
  unfold Blake3.chunkNode
  simp only [sz, blocks, Nat.add_sub_cancel, Id.run_bind, Id.run_pure,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one]

/-- **`chunk_cv` in Accord 1 equals `nodeCv (Blake3.chunkNode ...)`** for any chunk of length `n ≤ 1024`. -/
theorem chunkCv_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hPadB : defs[kPadB]? = some pad64ByteDef) (hPadW : defs[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : defs[kPadWs]? = some (pad64WordsDef kPadW))
    (hChain : defs[kChain]? = some (chainBlocksDef kCv kChain))
    (hChunk : defs[kChunk]? = some (chunkCvDef kCw kCv kPadWs kChain))
    (key : Vector UInt32 8) (src : List UInt8) (pos n ctr : Nat)
    (hn : n ≤ 1024) (hfit : pos + n ≤ src.length) (flags root : UInt8)
    {eKey eSrc ePos en eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key)) (hSrc : Has defs E eSrc (valBytes src))
    (hPos : Has defs E ePos (.int pos)) (hN : Has defs E en (.int n))
    (hCtr : Has defs E eCtr (.int ctr.toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kChunk (exprCons [eKey, eSrc, ePos, en, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.chunkNode key flags.toUInt32 ⟨((src.drop pos).take n).toArray⟩ ctr) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hPos.cons (hN.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))))
  refine Has.use hChunk hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [chunkCvDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_dyn src
    · simp [Kind.has]
    · simp [Kind.has]
    · exact has_u64 ctr.toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes src, .int pos, .int n, .int ctr.toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    dsimp only [chunkCvDef]
    have hsz : (ByteArray.mk ((src.drop pos).take n).toArray).size = n := by simp [ByteArray.size]; omega
    rw [chunkNode_eq key flags.toUInt32 _ ctr n hsz]
    unfold nodeCv
    by_cases h64 : n = 64
    · subst h64
      have hc : Has defs E0 (.op .eq (.param 3) (.num 64)) (.bool true) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.num 64) (by decide)
      refine Has.ite hc ?_
      have hrng : Has defs E0 (.op .range (.param 2) (.op .add (.param 2) (.num 64)))
          (.list ((List.range ((pos + 64) - pos)).map fun (t : Nat) => .int ((pos : Nat) + t))) := by
        refine (Has.param (E := E0) (k := 2) rfl).op
          ((Has.param (E := E0) (k := 2) rfl).op (Has.num 64) (by simp only [Op.apply]; norm_cast)) ?_
        simp only [Op.apply]
        have : ((pos + 64 : Nat) : Int) - ((pos : Nat) : Int) = ((pos + 64 - pos : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      have hblk : Has defs E0 (.index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 64))))
          (valBytes ((src.drop pos).take 64)) := by
        have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit)
        rwa [Nat.add_sub_cancel_left] at h
      have hfl3 : Has defs E0 (.op .bitor (.op .bitor (.param 5) (.num 3)) (.param 6)) (valU8 ((flags ||| 3) ||| root)) := by
        have h1 : Has defs E0 (.op .bitor (.param 5) (.num 3)) (valU8 (flags ||| 3)) :=
          (Has.param (E := E0) (k := 5) rfl).op (Has.num 3)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
        exact h1.op (Has.param (E := E0) (k := 6) rfl)
          (by simp only [Op.apply, valU8, show (0 : Int) ≤ (flags ||| 3).toNat by omega,
                show (0 : Int) ≤ root.toNat by omega, Int.toNat_natCast]; rfl)
      have hres := hCvOk key (by simp; omega) 64 ctr.toUInt64 ((flags ||| 3) ||| root)
        (Has.param (E := E0) (k := 0) rfl) hblk (Has.num 64) (Has.param (E := E0) (k := 4) rfl) hfl3
      have hfeq : ((flags ||| 3) ||| root).toUInt32 =
          (flags.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END) ||| root.toUInt32 := by
        apply UInt32.toNat_inj.mp
        simp [Blake3.CHUNK_START, Blake3.CHUNK_END, Nat.or_assoc]
      simpa [Blake3.blockCount, hfeq, E0] using hres
    · have hc1 : Has defs E0 (.op .eq (.param 3) (.num 64)) (.bool false) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.num 64)
          (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hc1 ?_
      by_cases hlt64 : n < 64
      · have hc2 : Has defs E0 (.op .lt (.param 3) (.num 64)) (.bool true) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 64)
            (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
        refine Has.ite hc2 ?_
        have hpad := pad64Words_has hPadB hPadW hPadWs src pos n hfit
          (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
        have hlen : Has defs E0 (.op .mod (.param 3) (.num 256)) (valU8 (UInt8.ofNat n)) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 256)
            (by simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]; rfl)
        have hfl3 : Has defs E0 (.op .bitor (.op .bitor (.param 5) (.num 3)) (.param 6)) (valU8 ((flags ||| 3) ||| root)) := by
          have h1 : Has defs E0 (.op .bitor (.param 5) (.num 3)) (valU8 (flags ||| 3)) :=
            (Has.param (E := E0) (k := 5) rfl).op (Has.num 3)
              (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
          exact h1.op (Has.param (E := E0) (k := 6) rfl)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ (flags ||| 3).toNat by omega,
                  show (0 : Int) ≤ root.toNat by omega, Int.toNat_natCast]; rfl)
        have hres := compress_words_has hRotr hG hRound hPerm hCw key
          (Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ 0 16) (UInt8.ofNat n) ctr.toUInt64 ((flags ||| 3) ||| root)
          (Has.param (E := E0) (k := 0) rfl) hpad hlen (Has.param (E := E0) (k := 4) rfl) hfl3
        have hk0 : (n - 1) / 64 = 0 := by omega
        have hbc1 : Blake3.blockCount n = 1 := by unfold Blake3.blockCount; omega
        have hleq : (UInt8.ofNat n).toUInt32 = n.toUInt32 := by
          apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]; omega
        have hfeq : ((flags ||| 3) ||| root).toUInt32 =
            (flags.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END) ||| root.toUInt32 := by
          apply UInt32.toNat_inj.mp
          simp [Blake3.CHUNK_START, Blake3.CHUNK_END, Nat.or_assoc]
        simpa [hk0, hbc1, hleq, hfeq, E0] using hres
      · have hc2 : Has defs E0 (.op .lt (.param 3) (.num 64)) (.bool false) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 64)
            (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
        refine Has.ite hc2 ?_
        have hgt64 : 64 < n := by omega
        let k := (n - 1) / 64
        have hkPos : 0 < k := by simp only [k]; omega
        have hkExpr : Has defs E0 (.op .div (.op .sub (.param 3) (.num 1)) (.num 64)) (.int k) := by
          have hs : Has defs E0 (.op .sub (.param 3) (.num 1)) (.int (n - 1 : Nat)) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
          exact hs.op (Has.num 64) (by simp only [Op.apply, show (0 : Int) < (64 : Nat) by decide, ite_true, fdiv_nat]; rfl)
        have hf1 : Has defs E0 (.op .bitor (.param 5) (.num 1)) (valU8 (flags ||| 1)) :=
          (Has.param (E := E0) (k := 5) rfl).op (Has.num 1)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
        have hch := chainBlocks_has hCvOk hChain key src pos ctr.toUInt64 (flags ||| 1) flags k (by omega)
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) hkExpr (Has.param (E := E0) (k := 4) rfl) hf1 (Has.param (E := E0) (k := 5) rfl)
        have hchEq := chainSpec_eq_foldl key flags src pos n ctr hfit k (by omega) (by omega)
        have hoff : Has defs E0 (.op .add (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64))))
            (.int (pos + 64 * k : Nat)) :=
          (Has.param (E := E0) (k := 2) rfl).op ((Has.num 64).op hkExpr (by simp only [Op.apply]; norm_cast))
            (by simp only [Op.apply]; norm_cast)
        have hfl2 : Has defs E0 (.op .bitor (.op .bitor (.param 5) (.num 2)) (.param 6)) (valU8 ((flags ||| 2) ||| root)) := by
          have h1 : Has defs E0 (.op .bitor (.param 5) (.num 2)) (valU8 (flags ||| 2)) :=
            (Has.param (E := E0) (k := 5) rfl).op (Has.num 2)
              (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
          exact h1.op (Has.param (E := E0) (k := 6) rfl)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ (flags ||| 2).toNat by omega,
                  show (0 : Int) ≤ root.toNat by omega, Int.toNat_natCast]; rfl)
        have hbc : Blake3.blockCount n = k + 1 := by unfold Blake3.blockCount; simp only [k]; omega
        have hfeq : ((flags ||| 2) ||| root).toUInt32 =
            (flags.toUInt32 ||| (if k = 0 then Blake3.CHUNK_START else 0) |||
              (if k + 1 = Blake3.blockCount n then Blake3.CHUNK_END else 0)) ||| root.toUInt32 := by
          rw [ite_eq_right (by omega), ite_eq_left hbc.symm]
          apply UInt32.toNat_inj.mp
          simp [Blake3.CHUNK_END, Nat.or_assoc]
        have hwordsEq : Blake3.wordsLE ⟨((src.drop (pos + 64 * k)).take (n - 64 * k)).toArray⟩ 0 16 =
            Blake3.wordsLE ⟨((src.drop pos).take n).toArray⟩ (64 * k) 16 := by
          ext j hj
          simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
          have hb : ∀ r < 4,
              ByteArray.get! ⟨((src.drop (pos + 64 * k)).take (n - 64 * k)).toArray⟩ (4 * j + r) =
              ByteArray.get! ⟨((src.drop pos).take n).toArray⟩ (64 * k + 4 * j + r) := by
            intro r hr
            show (((src.drop (pos + 64 * k)).take (n - 64 * k)).toArray)[4 * j + r]! =
                 (((src.drop pos).take n).toArray)[64 * k + 4 * j + r]!
            by_cases hlt : 4 * j + r < n - 64 * k
            · rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
              simp [List.getElem_take, List.getElem_drop, Nat.add_assoc]
            · rw [getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by simp; omega)]
          rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
        have hmod64 : Has defs E0 (.op .mod (.param 3) (.num 64)) (.int (n % 64 : Nat)) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 64)
            (by simp only [Op.apply, show (0 : Int) < (64 : Nat) by decide, ite_true, fmod_nat])
        by_cases hm0 : n % 64 = 0
        · have hc3 : Has defs E0 (.op .eq (.op .mod (.param 3) (.num 64)) (.num 0)) (.bool true) :=
            hmod64.op (Has.num 0) (by simp only [Op.apply, hm0]; rfl)
          refine Has.ite hc3 ?_
          have hrem64 : n - 64 * k = 64 := by simp only [k]; omega
          have hrng : Has defs E0 (.op .range
                (.op .add (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64))))
                (.op .add (.op .add (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64)))) (.num 64)))
              (.list ((List.range ((pos + 64 * k + 64) - (pos + 64 * k))).map fun (t : Nat) => .int ((pos + 64 * k : Nat) + t))) := by
            refine hoff.op (hoff.op (Has.num 64) (by simp only [Op.apply]; norm_cast)) ?_
            simp only [Op.apply]
            have : ((pos + 64 * k + 64 : Nat) : Int) - ((pos + 64 * k : Nat) : Int) =
                ((pos + 64 * k + 64 - (pos + 64 * k) : Nat) : Int) := by omega
            rw [this, Int.toNat_natCast]
          have hblk : Has defs E0 (.index (.param 1) (.op .range
                (.op .add (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64))))
                (.op .add (.op .add (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64)))) (.num 64))))
              (valBytes ((src.drop (pos + 64 * k)).take 64)) := by
            have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) (by omega))
            rwa [Nat.add_sub_cancel_left] at h
          have hres := hCvOk (chainSpec key (src.drop pos) k ctr.toUInt64 (flags ||| 1) flags)
            (by simp; omega) 64 ctr.toUInt64 ((flags ||| 2) ||| root) hch hblk (Has.num 64) (Has.param (E := E0) (k := 4) rfl) hfl2
          rw [hrem64] at hwordsEq
          simpa [k, hchEq, hwordsEq, hrem64, hfeq, E0] using hres
        · have hc3 : Has defs E0 (.op .eq (.op .mod (.param 3) (.num 64)) (.num 0)) (.bool false) :=
            hmod64.op (Has.num 0)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          refine Has.ite hc3 ?_
          have hrem : Has defs E0 (.op .sub (.param 3) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64))))
              (.int (n - 64 * k : Nat)) :=
            (Has.param (E := E0) (k := 3) rfl).op ((Has.num 64).op hkExpr (by simp only [Op.apply]; norm_cast))
              (by simp only [Op.apply]; congr 2; omega)
          have hpad := pad64Words_has hPadB hPadW hPadWs src (pos + 64 * k) (n - 64 * k) (by omega)
            (Has.param (E := E0) (k := 1) rfl) hoff hrem
          have hlen : Has defs E0 (.op .mod (.op .sub (.param 3) (.op .mul (.num 64) (.op .div (.op .sub (.param 3) (.num 1)) (.num 64)))) (.num 256))
              (valU8 (UInt8.ofNat (n - 64 * k))) :=
            hrem.op (Has.num 256)
              (by simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]; rfl)
          have hres := compress_words_has hRotr hG hRound hPerm hCw
            (chainSpec key (src.drop pos) k ctr.toUInt64 (flags ||| 1) flags)
            (Blake3.wordsLE ⟨((src.drop (pos + 64 * k)).take (n - 64 * k)).toArray⟩ 0 16)
            (UInt8.ofNat (n - 64 * k)) ctr.toUInt64 ((flags ||| 2) ||| root)
            hch hpad hlen (Has.param (E := E0) (k := 4) rfl) hfl2
          have hleq : (UInt8.ofNat (n - 64 * k)).toUInt32 = (n - 64 * k).toUInt32 := by
            apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]; omega
          simpa [k, hchEq, hwordsEq, hleq, hfeq, E0] using hres

theorem parentCv_has {defs : List Definition} {E : Env}
    {kRotr kG kRound kPerm kCw kParent : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (key left right : Vector UInt32 8) (flags root : UInt8)
    {eKey eL eR eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key)) (hL : Has defs E eL (valVec left))
    (hR : Has defs E eR (valVec right)) (hFlg : Has defs E eFlg (valU8 flags))
    (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kParent (exprCons [eKey, eL, eR, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.parentNode key flags.toUInt32 left right) root)) := by
  have hargs := hKey.cons (hL.cons (hR.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hParent hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [parentCvDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_vec left
    · exact has_vec right
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valVec left, valVec right, valU8 flags, valU8 root], names := [] }
    have lAt (i : Fin 8) : Has defs E0 (.index (.param 1) (.num i.val)) (valU32 left[i]) :=
      (Has.param rfl).index (Has.num i.val) (elem_vec left i)
    have rAt (i : Fin 8) : Has defs E0 (.index (.param 2) (.num i.val)) (valU32 right[i]) :=
      (Has.param rfl).index (Has.num i.val) (elem_vec right i)
    have hlr : (left ++ right).toList =
        [left[0], left[1], left[2], left[3], left[4], left[5], left[6], left[7],
         right[0], right[1], right[2], right[3], right[4], right[5], right[6], right[7]] := by
      obtain ⟨⟨l1⟩, h1⟩ := left; obtain ⟨⟨l2⟩, h2⟩ := right
      match l1, h1, l2, h2 with
      | [_,_,_,_,_,_,_,_], _, [_,_,_,_,_,_,_,_], _ => rfl
    have hm : Has defs E0 (exprList ((List.range 8).map (fun i => .index (.param 1) (.num i)) ++
        (List.range 8).map (fun i => .index (.param 2) (.num i)))) (valVec (left ++ right)) := by
      unfold valVec valWords; rw [hlr]
      exact Has.list (
        Has.cons (lAt 0) (Has.cons (lAt 1) (Has.cons (lAt 2) (Has.cons (lAt 3)
        (Has.cons (lAt 4) (Has.cons (lAt 5) (Has.cons (lAt 6) (Has.cons (lAt 7)
        (Has.cons (rAt 0) (Has.cons (rAt 1) (Has.cons (rAt 2) (Has.cons (rAt 3)
        (Has.cons (rAt 4) (Has.cons (rAt 5) (Has.cons (rAt 6) (Has.cons (rAt 7) Has.nil))))))))))))))))
    have hfl : Has defs E0 (.op .bitor (.op .bitor (.param 3) (.num 4)) (.param 4)) (valU8 ((flags ||| 4) ||| root)) := by
      have h1 : Has defs E0 (.op .bitor (.param 3) (.num 4)) (valU8 (flags ||| 4)) :=
        (Has.param (E := E0) (k := 3) rfl).op (Has.num 4)
          (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
      exact h1.op (Has.param (E := E0) (k := 4) rfl)
        (by simp only [Op.apply, valU8, show (0 : Int) ≤ (flags ||| 4).toNat by omega,
              show (0 : Int) ≤ root.toNat by omega, Int.toNat_natCast]; rfl)
    have hres := compress_words_has hRotr hG hRound hPerm hCw key (left ++ right) 64 0 ((flags ||| 4) ||| root)
      (Has.param (E := E0) (k := 0) rfl) hm (Has.num 64) (Has.num 0) hfl
    have hfeq : ((flags ||| 4) ||| root).toUInt32 = (flags.toUInt32 ||| Blake3.PARENT) ||| root.toUInt32 := by
      apply UInt32.toNat_inj.mp; simp [Blake3.PARENT]
    dsimp only [parentCvDef]
    simpa [nodeCv, Blake3.parentNode, hfeq, E0] using hres

/-! ## Subtree reductions (`parentsW`, `reduce4`, `sub4`, `sub8`, `sub16`, `sub32`) and `Blake3.tree.go` -/

/-- Pack `w` 8-word vectors into a flat `8 * w`-word list. -/
def flatCVs (w : Nat) (f : Nat → Vector UInt32 8) : List UInt32 :=
  (List.range (8 * w)).map fun k => (f (k / 8))[k % 8]!

theorem flatCVs_len (w : Nat) (f : Nat → Vector UInt32 8) : (flatCVs w f).length = 8 * w := by
  simp [flatCVs]

theorem parents_has {defs : List Definition} {E : Env}
    {w kRotr kG kRound kPerm kCw kParent kParents : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hParents : defs[kParents]? = some (parentsDef w kParent))
    (key : Vector UInt32 8) (f : Nat → Vector UInt32 8) (flags : UInt8)
    {eKey eCvs eFlg : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hCvs : Has defs E eCvs (valWords (flatCVs (2 * w) f)))
    (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kParents (exprCons [eKey, eCvs, eFlg]))
      (valWords (flatCVs w fun j => (Blake3.parentNode key flags.toUInt32 (f (2 * j)) (f (2 * j + 1))).cv)) := by
  have hargs := hKey.cons (hCvs.cons (hFlg.cons Has.nil))
  refine Has.use hParents hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [parentsDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_vec key
    · exact has_words_fixed (by rw [flatCVs_len]; omega)
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valWords (flatCVs (2 * w) f), valU8 flags], names := [] }
    have hrange := Has.range_zero (defs := defs) (E := E0) (Has.num (8 * w))
    have hth : Has defs E0 (parentsDef w kParent).body
        (.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
          | .int k => valU32 (Blake3.parentNode key flags.toUInt32 (f (2 * (k.toNat / 8))) (f (2 * (k.toNat / 8) + 1))).cv[k.toNat % 8]!
          | _ => .int 0)) := by
      refine Has.through_list hrange ?_
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨k, hk, rfl⟩
      let Ek : Env := { E0 with vars := E0.vars ++ [.int k] }
      have hvar : Has defs Ek (.var 0) (.int k) := Has.var (by simp [Ek, E0])
      have hdiv8 : Has defs Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
        hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
      have hmod8 : Has defs Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
        hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
      have hbase : Has defs Ek (.op .mul (.num 16) (.op .div (.var 0) (.num 8))) (.int (16 * (k / 8) : Nat)) :=
        (Has.num 16).op hdiv8 (by simp only [Op.apply]; norm_cast)
      have hcvsP : Has defs Ek (.param 1) (valWords (flatCVs (2 * w) f)) := Has.param (by simp [Ek, E0])
      have hAtL (i : Fin 8) : Has defs Ek
          (if i.val == 0 then .index (.param 1) (.op .mul (.num 16) (.op .div (.var 0) (.num 8)))
           else .index (.param 1) (.op .add (.op .mul (.num 16) (.op .div (.var 0) (.num 8))) (.num i.val)))
          (valU32 (f (2 * (k / 8)))[i]) := by
        have hlt : 16 * (k / 8) + i.val < (flatCVs (2 * w) f).length := by rw [flatCVs_len]; omega
        have hel : element ((flatCVs (2 * w) f).map valU32) (.int (16 * (k / 8) + i.val : Nat)) =
            some (valU32 (f (2 * (k / 8)))[i]) := by
          simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
          rw [valWords_getElem? _ _ hlt]
          simp only [flatCVs, List.getElem_map, List.getElem_range]
          have h1 : (16 * (k / 8) + i.val) / 8 = 2 * (k / 8) := by omega
          have h2 : (16 * (k / 8) + i.val) % 8 = i.val := by omega
          rw [h1, h2, getElem!_pos (f (2 * (k / 8))) i.val i.isLt]; rfl
        by_cases h0 : i.val = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte]
          exact hcvsP.index hbase (by simpa [h0] using hel)
        · have hne : (i.val == 0) = false := beq_false_of_ne h0
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact hcvsP.index (hbase.op (Has.num i.val) (by simp only [Op.apply]; norm_cast)) hel
      have hAtR (i : Fin 8) : Has defs Ek
          (.index (.param 1) (.op .add (.op .mul (.num 16) (.op .div (.var 0) (.num 8))) (.num (8 + i.val))))
          (valU32 (f (2 * (k / 8) + 1))[i]) := by
        have hlt : 16 * (k / 8) + (8 + i.val) < (flatCVs (2 * w) f).length := by rw [flatCVs_len]; omega
        have hel : element ((flatCVs (2 * w) f).map valU32) (.int (16 * (k / 8) + (8 + i.val) : Nat)) =
            some (valU32 (f (2 * (k / 8) + 1))[i]) := by
          simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
          rw [valWords_getElem? _ _ hlt]
          simp only [flatCVs, List.getElem_map, List.getElem_range]
          have h1 : (16 * (k / 8) + (8 + i.val)) / 8 = 2 * (k / 8) + 1 := by omega
          have h2 : (16 * (k / 8) + (8 + i.val)) % 8 = i.val := by omega
          rw [h1, h2, getElem!_pos (f (2 * (k / 8) + 1)) i.val i.isLt]; rfl
        exact hcvsP.index (hbase.op (Has.num (8 + i.val)) (by simp only [Op.apply]; norm_cast)) hel
      have hVec8 : ∀ (v : Vector UInt32 8), v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
        intro ⟨⟨l⟩, hl⟩; match l, hl with | [_,_,_,_,_,_,_,_], _ => rfl
      have hL : Has defs Ek (exprList ((List.range 8).map fun off =>
            if off == 0 then .index (.param 1) (.op .mul (.num 16) (.op .div (.var 0) (.num 8)))
            else .index (.param 1) (.op .add (.op .mul (.num 16) (.op .div (.var 0) (.num 8))) (.num off))))
          (valVec (f (2 * (k / 8)))) := by
        unfold valVec valWords; rw [hVec8]
        exact Has.list (Has.cons (hAtL 0) (Has.cons (hAtL 1) (Has.cons (hAtL 2) (Has.cons (hAtL 3)
          (Has.cons (hAtL 4) (Has.cons (hAtL 5) (Has.cons (hAtL 6) (Has.cons (hAtL 7) Has.nil))))))))
      have hR : Has defs Ek (exprList ((List.range 8).map fun i =>
            if 8 + i == 0 then .index (.param 1) (.op .mul (.num 16) (.op .div (.var 0) (.num 8)))
            else .index (.param 1) (.op .add (.op .mul (.num 16) (.op .div (.var 0) (.num 8))) (.num (8 + i)))))
          (valVec (f (2 * (k / 8) + 1))) := by
        unfold valVec valWords; rw [hVec8]
        exact Has.list (Has.cons (hAtR 0) (Has.cons (hAtR 1) (Has.cons (hAtR 2) (Has.cons (hAtR 3)
          (Has.cons (hAtR 4) (Has.cons (hAtR 5) (Has.cons (hAtR 6) (Has.cons (hAtR 7) Has.nil))))))))
      have hp := parentCv_has hRotr hG hRound hPerm hCw hParent key (f (2 * (k / 8))) (f (2 * (k / 8) + 1)) flags 0
        (Has.param (k := 0) (by simp [Ek, E0])) hL hR (Has.param (k := 2) (by simp [Ek, E0])) (Has.num 0)
      rw [nodeCv_zero] at hp
      have hm8 : k % 8 < 8 := Nat.mod_lt k (by decide)
      refine hp.index hmod8 ?_
      let pv := (Blake3.parentNode key flags.toUInt32 (f (2 * (k / 8))) (f (2 * (k / 8) + 1))).cv
      have hget : pv[k % 8]! = pv[k % 8]'hm8 := getElem!_pos pv (k % 8) hm8
      dsimp only
      rw [Int.toNat_natCast]
      change element (pv.toList.map valU32) (.int (k % 8 : Nat)) = some (valU32 pv[k % 8]!)
      rw [hget]; exact elem_vec pv ⟨k % 8, hm8⟩
    have hEq : Val.list (((List.range (8 * w)).map fun (k : Nat) => Val.int k).map fun v => match v with
        | .int k => valU32 (Blake3.parentNode key flags.toUInt32 (f (2 * (k.toNat / 8))) (f (2 * (k.toNat / 8) + 1))).cv[k.toNat % 8]!
        | _ => .int 0) =
        valWords (flatCVs w fun j => (Blake3.parentNode key flags.toUInt32 (f (2 * j)) (f (2 * j + 1))).cv) := by
      simp only [valWords, flatCVs, List.map_map, Function.comp_def, Int.toNat_natCast]
    rw [← hEq]; exact hth

theorem reduce4_has {defs : List Definition} {E : Env}
    {kRotr kG kRound kPerm kCw kParent kRed4 : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (key : Vector UInt32 8) (f : Nat → Vector UInt32 8) (flags root : UInt8)
    {eKey eCvs eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hCvs : Has defs E eCvs (valWords (flatCVs 4 f)))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kRed4 (exprCons [eKey, eCvs, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.parentNode key flags.toUInt32
        (Blake3.parentNode key flags.toUInt32 (f 0) (f 1)).cv
        (Blake3.parentNode key flags.toUInt32 (f 2) (f 3)).cv) root)) := by
  have hargs := hKey.cons (hCvs.cons (hFlg.cons (hRoot.cons Has.nil)))
  refine Has.use hRed4 hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [reduce4Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_words_fixed (flatCVs_len 4 f)
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valWords (flatCVs 4 f), valU8 flags, valU8 root], names := [] }
    have hSlice (q : Nat) (hq : q < 4) :
        Has defs E0 (exprList ((List.range 8).map fun i => .index (.param 1) (.num (8 * q + i)))) (valVec (f q)) := by
      have hAt (i : Fin 8) : Has defs E0 (.index (.param 1) (.num (8 * q + i.val))) (valU32 (f q)[i]) := by
        refine (Has.param (E := E0) (k := 1) rfl).index (Has.num (8 * q + i.val)) ?_
        have hlt : 8 * q + i.val < (flatCVs 4 f).length := by rw [flatCVs_len]; omega
        simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        rw [valWords_getElem? _ _ hlt]
        simp only [flatCVs, List.getElem_map, List.getElem_range]
        have h1 : (8 * q + i.val) / 8 = q := by omega
        have h2 : (8 * q + i.val) % 8 = i.val := by omega
        rw [h1, h2, getElem!_pos (f q) i.val i.isLt]; rfl
      have hVec8 : (f q).toList = [(f q)[0], (f q)[1], (f q)[2], (f q)[3], (f q)[4], (f q)[5], (f q)[6], (f q)[7]] := by
        obtain ⟨⟨l⟩, hl⟩ := f q; match l, hl with | [_,_,_,_,_,_,_,_], _ => rfl
      unfold valVec valWords; rw [hVec8]
      exact Has.list (Has.cons (hAt 0) (Has.cons (hAt 1) (Has.cons (hAt 2) (Has.cons (hAt 3)
        (Has.cons (hAt 4) (Has.cons (hAt 5) (Has.cons (hAt 6) (Has.cons (hAt 7) Has.nil))))))))
    have hp0 := parentCv_has hRotr hG hRound hPerm hCw hParent key (f 0) (f 1) flags 0
      (Has.param (k := 0) rfl) (hSlice 0 (by omega)) (hSlice 1 (by omega)) (Has.param (k := 2) rfl) (Has.num 0)
    have hp1 := parentCv_has hRotr hG hRound hPerm hCw hParent key (f 2) (f 3) flags 0
      (Has.param (k := 0) rfl) (hSlice 2 (by omega)) (hSlice 3 (by omega)) (Has.param (k := 2) rfl) (Has.num 0)
    rw [nodeCv_zero] at hp0 hp1
    exact parentCv_has hRotr hG hRound hPerm hCw hParent key
      (Blake3.parentNode key flags.toUInt32 (f 0) (f 1)).cv
      (Blake3.parentNode key flags.toUInt32 (f 2) (f 3)).cv
      flags root (Has.param (k := 0) rfl) hp0 hp1 (Has.param (k := 2) rfl) (Has.param (k := 3) rfl)

/-- The array of all chunk nodes of a message `src`, matching `Blake3.blake3`. -/
def allChunks (key : Vector UInt32 8) (mode : UInt32) (src : List UInt8) : Array Blake3.Node :=
  (Array.range (max 1 ((src.length + 1023) / 1024))).map fun i =>
    Blake3.chunkNode key mode ((ByteArray.mk src.toArray).extract (1024 * i) (1024 * (i + 1))) i

theorem extract_eq_drop_take (src : List UInt8) (lo hi : Nat) :
    (ByteArray.mk src.toArray).extract lo hi = ByteArray.mk ((src.drop lo).take (hi - lo)).toArray := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, List.extract_toArray, List.extract_eq_take_drop]

theorem chunkSpec_eq_chunkNode_cv (key : Vector UInt32 8) (chunk : List UInt8)
    (hlen : chunk.length = 1024) (c : Nat) (flags : UInt8) :
    chunkSpec key chunk c.toUInt64 flags = (Blake3.chunkNode key flags.toUInt32 ⟨chunk.toArray⟩ c).cv := by
  have hsz : (ByteArray.mk chunk.toArray).size = 1024 := by simp [ByteArray.size, hlen]
  rw [Blake3.Node.cv, chunkNode_eq key flags.toUInt32 _ c 1024 hsz]
  have h15 : (1024 - 1) / 64 = 15 := by decide
  have hbc : Blake3.blockCount 1024 = 16 := by decide
  have hrem : 1024 - 64 * 15 = 64 := by decide
  rw [h15, hbc, hrem]
  have hch : chainSpec (Blake3.first8 (Blake3.BLAKE3_COMPRESS key
      (Blake3.wordsLE ⟨(chunk.take 64).toArray⟩ 0 16) c.toUInt64 64 (flags ||| 1).toUInt32))
      (chunk.drop 64) 14 c.toUInt64 flags flags =
      chainSpec key (chunk.drop 0) 15 c.toUInt64 (flags ||| 1) flags := by
    have hstep : ∀ k, k ≤ 14 →
        chainSpec (Blake3.first8 (Blake3.BLAKE3_COMPRESS key
          (Blake3.wordsLE ⟨(chunk.take 64).toArray⟩ 0 16) c.toUInt64 64 (flags ||| 1).toUInt32))
          (chunk.drop 64) k c.toUInt64 flags flags =
        chainSpec key chunk (k + 1) c.toUInt64 (flags ||| 1) flags := by
      intro k
      induction k with
      | zero => intro _; simp [chainSpec]
      | succ k ih =>
        intro hk
        simp only [chainSpec, ih (by omega), ite_self, Nat.succ_ne_zero, ↓reduceIte]
        have hdrop : ((chunk.drop 64).drop (64 * k)).take 64 = (chunk.drop (64 * (k + 1))).take 64 := by
          rw [List.drop_drop]; congr 2; omega
        rw [hdrop]
    simpa using hstep 14 (by omega)
  have hfold := chainSpec_eq_foldl key flags chunk 0 1024 c (by omega) 15 (by omega) (by omega)
  have htake1024 : (chunk.drop 0).take 1024 = chunk := by
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [htake1024, hbc] at hfold
  dsimp only
  rw [chunkSpec, hch, hfold]
  have hwordsLast : Blake3.wordsLE ⟨((chunk.drop 960).take 64).toArray⟩ 0 16 =
      Blake3.wordsLE ⟨chunk.toArray⟩ (64 * 15) 16 := by
    ext j hj
    simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
    have hb : ∀ r < 4,
        ByteArray.get! ⟨((chunk.drop 960).take 64).toArray⟩ (4 * j + r) =
        ByteArray.get! ⟨chunk.toArray⟩ (64 * 15 + 4 * j + r) := by
      intro r hr
      show (((chunk.drop 960).take 64).toArray)[4 * j + r]! = chunk.toArray[64 * 15 + 4 * j + r]!
      rw [getElem!_pos _ _ (by simp [hlen]; omega), getElem!_pos _ _ (by simp [hlen]; omega)]
      simp [List.getElem_take, List.getElem_drop, Nat.add_assoc]
    rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  have hflLast : (flags ||| 2).toUInt32 =
      flags.toUInt32 ||| (if (15 : Nat) = 0 then Blake3.CHUNK_START else 0) |||
        (if (15 : Nat) + 1 = 16 then Blake3.CHUNK_END else 0) := by
    apply UInt32.toNat_inj.mp; simp [Blake3.CHUNK_END]
  rw [hwordsLast, hflLast]; rfl

theorem treeGo_step_pow2 (key : Vector UInt32 8) (mode : UInt32) (chunks : Array Blake3.Node)
    (c m : Nat) (hm : ∃ k, m = 2 ^ k) :
    Blake3.tree.go key mode chunks c (2 * m) =
      Blake3.parentNode key mode
        (Blake3.tree.go key mode chunks c m).cv
        (Blake3.tree.go key mode chunks (c + m) m).cv := by
  rcases hm with ⟨k, rfl⟩
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hgt1 : ¬ (2 * 2 ^ k ≤ 1) := by omega
  have hlc : Blake3.leftCount (2 * 2 ^ k) = 2 ^ k := by
    unfold Blake3.leftCount
    have h1 : 2 ^ k ≤ 2 * 2 ^ k - 1 := by omega
    have h2 : 2 * 2 ^ k - 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hlog : (2 * 2 ^ k - 1).log2 = k := by
      have hle : k ≤ (2 * 2 ^ k - 1).log2 := (Nat.le_log2 (by omega)).mpr h1
      have hlt : (2 * 2 ^ k - 1).log2 < k + 1 := (Nat.log2_lt (by omega)).mpr h2
      omega
    rw [hlog]
  rw [Blake3.tree.go, dite_eq_right hgt1]
  simp only [hlc, show 2 * 2 ^ k - 2 ^ k = 2 ^ k by omega]

theorem treeGo_one (key : Vector UInt32 8) (mode : UInt32) (src : List UInt8) (c : Nat)
    (hc : 1024 * c + 1024 ≤ src.length) :
    Blake3.tree.go key mode (allChunks key mode src) c 1 =
      Blake3.chunkNode key mode ⟨((src.drop (1024 * c)).take 1024).toArray⟩ c := by
  rw [Blake3.tree.go, dite_eq_left (Nat.le_refl 1)]
  have hlt : c < (allChunks key mode src).size := by
    simp only [allChunks, Array.size_map, Array.size_range]; omega
  rw [getElem!_pos (allChunks key mode src) c hlt]
  simp only [allChunks, Array.getElem_map, Array.getElem_range]
  rw [extract_eq_drop_take, show 1024 * (c + 1) - 1024 * c = 1024 by omega]

theorem chunksW_eq_treeGo_one (key : Vector UInt32 8) (flags : UInt8) (src : List UInt8)
    (c w : Nat) (hfit : 1024 * c + 1024 * w ≤ src.length) :
    ((List.range (8 * w)).map fun k =>
      (chunkSpec key ((((src.drop (1024 * c)).take (1024 * w)).drop (1024 * (k / 8))).take 1024)
        (c.toUInt64 + UInt64.ofNat (k / 8)) flags)[k % 8]!) =
    flatCVs w fun j => (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + j) 1).cv := by
  unfold flatCVs
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  have hj : k / 8 < w := by omega
  have hslice : (((src.drop (1024 * c)).take (1024 * w)).drop (1024 * (k / 8))).take 1024 =
      (src.drop (1024 * (c + k / 8))).take 1024 := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    have h1 : 1024 * c + 1024 * (k / 8) = 1024 * (c + k / 8) := by omega
    have h2 : min 1024 (1024 * w - 1024 * (k / 8)) = 1024 := by omega
    rw [h1, h2]
  have hctr : c.toUInt64 + UInt64.ofNat (k / 8) = (c + k / 8).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, Nat.toUInt64]
  dsimp only
  rw [hslice, hctr, chunkSpec_eq_chunkNode_cv key _ (by simp; omega),
      treeGo_one key flags.toUInt32 src (c + k / 8) (by omega)]

theorem parents_treeGo {defs : List Definition} {E : Env}
    {w m kRotr kG kRound kPerm kCw kParent kParents : Nat}
    (hm : ∃ k, m = 2 ^ k)
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hParents : defs[kParents]? = some (parentsDef w kParent))
    (key : Vector UInt32 8) (chunks : Array Blake3.Node) (c : Nat) (flags : UInt8)
    {eKey eCvs eFlg : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hCvs : Has defs E eCvs (valWords (flatCVs (2 * w) fun j => (Blake3.tree.go key flags.toUInt32 chunks (c + m * j) m).cv)))
    (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kParents (exprCons [eKey, eCvs, eFlg]))
      (valWords (flatCVs w fun j => (Blake3.tree.go key flags.toUInt32 chunks (c + (2 * m) * j) (2 * m)).cv)) := by
  have hp := parents_has hRotr hG hRound hPerm hCw hParent hParents key
    (fun j => (Blake3.tree.go key flags.toUInt32 chunks (c + m * j) m).cv) flags hKey hCvs hFlg
  have heq : (fun j => (Blake3.parentNode key flags.toUInt32
      (Blake3.tree.go key flags.toUInt32 chunks (c + m * (2 * j)) m).cv
      (Blake3.tree.go key flags.toUInt32 chunks (c + m * (2 * j + 1)) m).cv).cv) =
      (fun j => (Blake3.tree.go key flags.toUInt32 chunks (c + (2 * m) * j) (2 * m)).cv) := by
    funext j
    rw [treeGo_step_pow2 key flags.toUInt32 chunks (c + (2 * m) * j) m hm]
    have h1 : c + m * (2 * j) = c + 2 * m * j := by
      rw [Nat.mul_left_comm m 2 j, Nat.mul_assoc]
    have h2 : c + m * (2 * j + 1) = c + 2 * m * j + m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm m 2 j, Nat.mul_assoc, Nat.add_assoc]
    rw [h1, h2]
  rwa [heq] at hp

theorem reduce4_treeGo {defs : List Definition} {E : Env}
    {m kRotr kG kRound kPerm kCw kParent kRed4 : Nat}
    (hm : ∃ k, m = 2 ^ k)
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (key : Vector UInt32 8) (chunks : Array Blake3.Node) (c : Nat) (flags root : UInt8)
    {eKey eCvs eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hCvs : Has defs E eCvs (valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 chunks (c + m * j) m).cv)))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kRed4 (exprCons [eKey, eCvs, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 chunks c (4 * m)) root)) := by
  have hr := reduce4_has hRotr hG hRound hPerm hCw hParent hRed4 key
    (fun j => (Blake3.tree.go key flags.toUInt32 chunks (c + m * j) m).cv) flags root hKey hCvs hFlg hRoot
  rcases hm with ⟨k, rfl⟩
  have h2m : ∃ k', 2 * 2 ^ k = 2 ^ k' := ⟨k + 1, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have ht4 : Blake3.tree.go key flags.toUInt32 chunks c (4 * 2 ^ k) =
      Blake3.parentNode key flags.toUInt32
        (Blake3.parentNode key flags.toUInt32
          (Blake3.tree.go key flags.toUInt32 chunks (c + 2 ^ k * 0) (2 ^ k)).cv
          (Blake3.tree.go key flags.toUInt32 chunks (c + 2 ^ k * 1) (2 ^ k)).cv).cv
        (Blake3.parentNode key flags.toUInt32
          (Blake3.tree.go key flags.toUInt32 chunks (c + 2 ^ k * 2) (2 ^ k)).cv
          (Blake3.tree.go key flags.toUInt32 chunks (c + 2 ^ k * 3) (2 ^ k)).cv).cv := by
    have h4eq : 4 * 2 ^ k = 2 * (2 * 2 ^ k) := by omega
    rw [h4eq, treeGo_step_pow2 key flags.toUInt32 chunks c (2 * 2 ^ k) h2m,
        treeGo_step_pow2 key flags.toUInt32 chunks c (2 ^ k) ⟨k, rfl⟩,
        treeGo_step_pow2 key flags.toUInt32 chunks (c + 2 * 2 ^ k) (2 ^ k) ⟨k, rfl⟩]
    have a0 : c + 2 ^ k * 0 = c := by omega
    have a1 : c + 2 ^ k * 1 = c + 2 ^ k := by omega
    have a2 : c + 2 ^ k * 2 = c + 2 * 2 ^ k := by omega
    have a3 : c + 2 ^ k * 3 = c + 2 * 2 ^ k + 2 ^ k := by omega
    rw [a0, a1, a2, a3]
  rwa [← ht4] at hr

theorem sub4h_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kRed4 kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hBcast : defs[kBcast]? = some bcast4hDef)
    (hStep : defs[kStep]? = some (step4hDef kCv))
    (hChain : defs[kChain]? = some (chainMidDef 4 kStep kChain false))
    (hOut : defs[kOut]? = some (chunks4hOutDef kBcast kStep kChain true))
    (hSub : defs[kSub]? = some (sub4Def kRed4 kOut))
    (key : Vector UInt32 8) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 4096 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 4096)))
    (hCtr : Has defs E eCtr (.int c.toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c 4) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub4Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 c.toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 4096), .int c.toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc4 := chunks4hOut_has_ok hCvOk hBcast hStep hChain hOut key
      ((src.drop (1024 * c)).take 4096) (by simp; omega) c.toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_one key flags src c 4 (by omega)] at hc4
    have hc4' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 1 * j) 1).cv)) := by
      simpa using hc4
    dsimp only [sub4Def]
    simpa [E0] using reduce4_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunks key flags.toUInt32 src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hc4' (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub4_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kRed4 kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 4))
    (hStep : defs[kStep]? = some (stepTDef 4 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 4 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 4 false kBcast kStep kChain true))
    (hSub : defs[kSub]? = some (sub4Def kRed4 kOut))
    (key : Vector UInt32 8) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 4096 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 4096)))
    (hCtr : Has defs E eCtr (.int c.toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c 4) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub4Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 c.toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 4096), .int c.toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc4 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 4096) (by simp; omega) c.toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_one key flags src c 4 (by omega)] at hc4
    have hc4' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 1 * j) 1).cv)) := by
      simpa using hc4
    dsimp only [sub4Def]
    simpa [E0] using reduce4_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunks key flags.toUInt32 src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hc4' (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub8_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kP4 kRed4 kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 8))
    (hStep : defs[kStep]? = some (stepTDef 8 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 8 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 8 false kBcast kStep kChain true))
    (hSub : defs[kSub]? = some (sub8Def kRed4 kP4 kOut))
    (key : Vector UInt32 8) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 8192 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 8192)))
    (hCtr : Has defs E eCtr (.int c.toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c 8) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub8Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 c.toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 8192), .int c.toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc8 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 8192) (by simp; omega) c.toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_one key flags src c 8 (by omega)] at hc8
    have hc8' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 4) fun j => (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 1 * j) 1).cv)) := by
      simpa using hc8
    have hp4 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunks key flags.toUInt32 src) c flags (Has.param (E := E0) (k := 0) rfl) hc8' (Has.param (E := E0) (k := 3) rfl)
    dsimp only [sub8Def]
    simpa [E0] using reduce4_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunks key flags.toUInt32 src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hp4 (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub16_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kP4 kP8 kRed4 kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hP8 : defs[kP8]? = some (parentsDef 8 kParent))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 16))
    (hStep : defs[kStep]? = some (stepTDef 16 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 16 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 16 false kBcast kStep kChain false))
    (hSub : defs[kSub]? = some (sub16Def kRed4 kP4 kP8 kOut))
    (key : Vector UInt32 8) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 16384 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 16384)))
    (hCtr : Has defs E eCtr (.int c.toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c 16) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub16Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 c.toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 16384), .int c.toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc16 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 16384) (by simp; omega) c.toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_one key flags src c 16 (by omega)] at hc16
    have hc16' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 8) fun j => (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 1 * j) 1).cv)) := by
      simpa using hc16
    have hp8 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP8
      key (allChunks key flags.toUInt32 src) c flags (Has.param (E := E0) (k := 0) rfl) hc16' (Has.param (E := E0) (k := 3) rfl)
    have hp4 := parents_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunks key flags.toUInt32 src) c flags (Has.param (E := E0) (k := 0) rfl) hp8 (Has.param (E := E0) (k := 3) rfl)
    dsimp only [sub16Def]
    simpa [E0] using reduce4_treeGo (m := 4) ⟨2, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunks key flags.toUInt32 src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hp4 (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub32_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kP4 kP8 kP16 kRed4 kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hP8 : defs[kP8]? = some (parentsDef 8 kParent))
    (hP16 : defs[kP16]? = some (parentsDef 16 kParent))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 32))
    (hStep : defs[kStep]? = some (stepTDef 32 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 32 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 32 false kBcast kStep kChain false))
    (hSub : defs[kSub]? = some (sub32Def kRed4 kP4 kP8 kP16 kOut))
    (key : Vector UInt32 8) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 32768 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 32768)))
    (hCtr : Has defs E eCtr (.int c.toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c 32) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub32Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 c.toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 32768), .int c.toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc32 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 32768) (by simp; omega) c.toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_one key flags src c 32 (by omega)] at hc32
    have hc32' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 16) fun j => (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 1 * j) 1).cv)) := by
      simpa using hc32
    have hp16 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP16
      key (allChunks key flags.toUInt32 src) c flags (Has.param (E := E0) (k := 0) rfl) hc32' (Has.param (E := E0) (k := 3) rfl)
    have hp8 := parents_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hP8
      key (allChunks key flags.toUInt32 src) c flags (Has.param (E := E0) (k := 0) rfl) hp16 (Has.param (E := E0) (k := 3) rfl)
    have hp4 := parents_treeGo (m := 4) ⟨2, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunks key flags.toUInt32 src) c flags (Has.param (E := E0) (k := 0) rfl) hp8 (Has.param (E := E0) (k := 3) rfl)
    dsimp only [sub32Def]
    simpa [E0] using reduce4_treeGo (m := 8) ⟨3, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunks key flags.toUInt32 src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hp4 (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

/-! ## Recursive tree equivalence (`tree_at` = `Blake3.tree.go`) -/

/-- When `1024 * 2^k < n ≤ 1024 * 2^(k+1)`, the left subtree chunk count is exactly `2^k`. -/
theorem leftCount_between (k n : Nat) (hlo : 1024 * 2 ^ k < n) (hhi : n ≤ 1024 * 2 ^ (k + 1)) :
    Blake3.leftCount (max 1 ((n + 1023) / 1024)) = 2 ^ k := by
  have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm : max 1 ((n + 1023) / 1024) - 1 = (n - 1) / 1024 := by omega
  have h1 : 2 ^ k ≤ (n - 1) / 1024 := by omega
  have h2 : (n - 1) / 1024 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  unfold Blake3.leftCount
  rw [hm]
  have hle : k ≤ ((n - 1) / 1024).log2 := (Nat.le_log2 (by omega)).mpr h1
  have hlt : ((n - 1) / 1024).log2 < k + 1 := (Nat.log2_lt (by omega)).mpr h2
  have hlog : ((n - 1) / 1024).log2 = k := by omega
  rw [hlog]

private theorem has_ctr_div1024 {defs : List Definition} {E0 : Env} {c : Nat}
    (hP2 : Has defs E0 (.param 2) (.int (1024 * c : Nat))) :
    Has defs E0 (.op .mod (.op .div (.param 2) (.num 1024)) (.op .pow (.num 2) (.num 64)))
      (.int c.toUInt64.toNat) := by
  have hd : Has defs E0 (.op .div (.param 2) (.num 1024)) (.int c) := by
    refine hP2.op (Has.num 1024) ?_
    simp only [Op.apply, show (0 : Int) < (1024 : Nat) by decide, ite_true, fdiv_nat]
    rw [Nat.mul_div_cancel_left c (by decide)]
  have hpow : Has defs E0 (.op .pow (.num 2) (.num 64)) (.int (2 ^ 64 : Nat)) :=
    (Has.num 2).op (Has.num 64) (by simp [Op.apply])
  refine hd.op hpow ?_
  have hu : (UInt64.ofNat c).toNat = c % 2 ^ 64 := by simp
  simp only [Op.apply, show (0 : Int) < (2 ^ 64 : Nat) by decide, ite_true, fmod_nat, Nat.toUInt64, hu]

private theorem has_or {defs : List Definition} {E : Env} {a b : Expr} {ba bb : Bool}
    (ha : Has defs E a (.bool ba)) (hb : Has defs E b (.bool bb)) :
    Has defs E (.op .or a b) (.bool (ba || bb)) := by
  obtain ⟨fa, hfa⟩ := ha; obtain ⟨fb, hfb⟩ := hb
  refine ⟨max fa fb + 1, ?_⟩
  simp only [eval]
  rw [eval_mono (Nat.le_max_left _ _) hfa, eval_mono (Nat.le_max_right _ _) hfb]
  cases ba <;> cases bb <;> rfl

private theorem has_slice_fixed {defs : List Definition} {E0 : Env} {src : List UInt8} {pos w : Nat}
    (hfit : pos + w ≤ src.length)
    (hP1 : Has defs E0 (.param 1) (valBytes src))
    (hP2 : Has defs E0 (.param 2) (.int pos)) :
    Has defs E0 (.index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num w))))
      (valBytes ((src.drop pos).take w)) := by
  have hrng : Has defs E0 (.op .range (.param 2) (.op .add (.param 2) (.num w)))
      (.list ((List.range ((pos + w) - pos)).map fun (t : Nat) => .int ((pos : Nat) + t))) := by
    refine hP2.op (hP2.op (Has.num w) (by simp only [Op.apply]; norm_cast)) ?_
    simp only [Op.apply]
    have : ((pos + w : Nat) : Int) - ((pos : Nat) : Int) = ((pos + w - pos : Nat) : Int) := by omega
    rw [this, Int.toNat_natCast]
  have h := hP1.index hrng (slice_bytes (by omega) hfit)
  rwa [Nat.add_sub_cancel_left] at h

private theorem leaf_treeGo_eq (key : Vector UInt32 8) (mode : UInt32) (src : List UInt8)
    (c n : Nat) (hn : n ≤ 1024) (hfit : 1024 * c + n ≤ src.length)
    (hwhole : (n % 1024 = 0 ∧ 0 < n) ∨ 1024 * c + n = src.length)
    (hsome : 0 < n ∨ c = 0) :
    Blake3.chunkNode key mode ⟨((src.drop (1024 * c)).take n).toArray⟩ c =
      Blake3.tree.go key mode (allChunks key mode src) c (max 1 ((n + 1023) / 1024)) := by
  have h1 : max 1 ((n + 1023) / 1024) = 1 := by omega
  rw [h1, Blake3.tree.go, dite_eq_left (Nat.le_refl 1)]
  have hlt : c < (allChunks key mode src).size := by
    simp only [allChunks, Array.size_map, Array.size_range]; omega
  rw [getElem!_pos (allChunks key mode src) c hlt]
  simp only [allChunks, Array.getElem_map, Array.getElem_range]
  rw [extract_eq_drop_take, show 1024 * (c + 1) - 1024 * c = 1024 by omega]
  congr 2
  have hmin : (src.drop (1024 * c)).take n = (src.drop (1024 * c)).take 1024 := by
    rcases hwhole with ⟨hmod, hpos⟩ | hend
    · have : n = 1024 := by omega
      rw [this]
    · apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      simp [List.getElem_take, List.getElem_drop]
  rw [hmin]

/-- Shared `tree_at` induction helper for `blake3_hash_avx512` (`limit = 0` or `limit = 1024 * 2^k - 1`). -/
theorem treeAtAvx512_has {defs : List Definition}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kP8 kP16 kRed4 kB4 kS4 kC4 kO4 kSub4 kB16 kS16 kC16 kO16 kSub16
     kB32 kS32 kC32 kO32 kSub32 kTree : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hPadB : defs[kPadB]? = some pad64ByteDef) (hPadW : defs[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : defs[kPadWs]? = some (pad64WordsDef kPadW))
    (hChain : defs[kChain]? = some (chainBlocksDef kCv kChain))
    (hChunk : defs[kChunk]? = some (chunkCvDef kCw kCv kPadWs kChain))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hP8 : defs[kP8]? = some (parentsDef 8 kParent))
    (hP16 : defs[kP16]? = some (parentsDef 16 kParent))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hB4 : defs[kB4]? = some bcast4hDef) (hS4 : defs[kS4]? = some (step4hDef kCv))
    (hC4 : defs[kC4]? = some (chainMidDef 4 kS4 kC4 false))
    (hO4 : defs[kO4]? = some (chunks4hOutDef kB4 kS4 kC4 true))
    (hSub4 : defs[kSub4]? = some (sub4Def kRed4 kO4))
    (hB16 : defs[kB16]? = some (bcastListDef 16)) (hS16 : defs[kS16]? = some (stepTDef 16 kCv))
    (hC16 : defs[kC16]? = some (chainMidDef 16 kS16 kC16 false))
    (hO16 : defs[kO16]? = some (chunksOutDef 16 false kB16 kS16 kC16 false))
    (hSub16 : defs[kSub16]? = some (sub16Def kRed4 kP4 kP8 kO16))
    (hB32 : defs[kB32]? = some (bcastListDef 32)) (hS32 : defs[kS32]? = some (stepTDef 32 kCv))
    (hC32 : defs[kC32]? = some (chainMidDef 32 kS32 kC32 false))
    (hO32 : defs[kO32]? = some (chunksOutDef 32 false kB32 kS32 kC32 false))
    (hSub32 : defs[kSub32]? = some (sub32Def kRed4 kP4 kP8 kP16 kO32))
    (hTree : defs[kTree]? = some (treeAtAvx512Def kChunk kParent kSub4 kSub16 kSub32 kTree))
    (key : Vector UInt32 8) (src : List UInt8) (flags : UInt8) :
    ∀ (limit : Nat),
      (limit = 0 ∨ ∃ k, limit = 1024 * 2 ^ k - 1) →
      ∀ (c n : Nat) (root : UInt8),
        (limit = 0 → n ≤ 1024) →
        (limit ≠ 0 → n ≤ limit + 1) →
        1024 * c + n ≤ src.length →
        ((n % 1024 = 0 ∧ 0 < n) ∨ 1024 * c + n = src.length) →
        (0 < n ∨ c = 0) →
        ∀ {E : Env} {eKey eSrc ePos en eLim eFlg eRoot : Expr},
          Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
          Has defs E ePos (.int (1024 * c : Nat)) → Has defs E en (.int n) →
          Has defs E eLim (.int limit) → Has defs E eFlg (valU8 flags) →
          Has defs E eRoot (valU8 root) →
          Has defs E (.use kTree (exprCons [eKey, eSrc, ePos, en, eLim, eFlg, eRoot]))
            (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c
              (max 1 ((n + 1023) / 1024))) root)) := by
  intro limit
  induction limit using Nat.strongRecOn with
  | _ limit ih =>
    intro hlim c n root h0 hnz hfit hwhole hsome E eKey eSrc ePos en eLim eFlg eRoot hK hS hP hN hL hF hR
    have hargs := hK.cons (hS.cons (hP.cons (hN.cons (hL.cons (hF.cons (hR.cons Has.nil))))))
    refine Has.use hTree hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [treeAtAvx512Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u8 flags
      · exact has_u8 root
    · let E0 : Env := { params := [valVec key, valBytes src, .int (1024 * c : Nat), .int n, .int limit, valU8 flags, valU8 root], names := [] }
      dsimp only [treeAtAvx512Def]
      have hctr := has_ctr_div1024 (defs := defs) (Has.param (E := E0) (k := 2) rfl)
      by_cases hbase : n ≤ 1024 ∨ limit = 0
      · have hn1024 : n ≤ 1024 := by rcases hbase with h | h; exact h; exact h0 h
        have hc1 : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool (decide (n ≤ 1024))) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp only [Op.apply, Int.ofNat_le])
        have hc2 : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool (decide (limit = 0))) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 0)
            (by simp only [Op.apply]; by_cases hl : limit = 0 <;> simp [hl])
        have hor : Has defs E0 (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0))) (.bool true) := by
          have h := has_or hc1 hc2
          have ht : (decide (n ≤ 1024) || decide (limit = 0)) = true := by
            rcases hbase with h1 | h2
            · simp [h1]
            · simp [h2]
          rwa [ht] at h
        refine Has.ite hor ?_
        have hres := chunkCv_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk
          key src (1024 * c) n c hn1024 hfit flags root
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
          hctr (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
        rwa [leaf_treeGo_eq key flags.toUInt32 src c n hn1024 hfit hwhole hsome] at hres
      · have hgt1024 : 1024 < n := by omega
        have hlimNe0 : limit ≠ 0 := fun h => hbase (Or.inr h)
        have hleBound : n ≤ limit + 1 := hnz hlimNe0
        have hc1 : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool false) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
        have hc2 : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool false) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 0)
            (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
        refine Has.ite (has_or hc1 hc2) ?_
        by_cases h32 : n = 32768
        · subst h32
          have h32eq : Has defs E0 (.op .eq (.param 3) (.num 32768)) (.bool true) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 32768) (by decide)
          refine Has.ite h32eq ?_
          have hsl := has_slice_fixed (defs := defs) hfit (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
          simpa [E0] using sub32_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hP8 hP16 hRed4 hB32 hS32 hC32 hO32 hSub32
            key src c hfit flags root (Has.param (E := E0) (k := 0) rfl) hsl hctr
            (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
        · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op (Has.num 32768)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])) ?_
          by_cases h16 : n = 16384
          · subst h16
            have h16eq : Has defs E0 (.op .eq (.param 3) (.num 16384)) (.bool true) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 16384) (by decide)
            refine Has.ite h16eq ?_
            have hsl := has_slice_fixed (defs := defs) hfit (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
            simpa [E0] using sub16_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hP8 hRed4 hB16 hS16 hC16 hO16 hSub16
              key src c hfit flags root (Has.param (E := E0) (k := 0) rfl) hsl hctr
              (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
          · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op (Has.num 16384)
                (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])) ?_
            by_cases h4 : n = 4096
            · subst h4
              have h4eq : Has defs E0 (.op .eq (.param 3) (.num 4096)) (.bool true) :=
                (Has.param (E := E0) (k := 3) rfl).op (Has.num 4096) (by decide)
              refine Has.ite h4eq ?_
              have hsl := has_slice_fixed (defs := defs) hfit (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
              simpa [E0] using sub4h_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hRed4 hB4 hS4 hC4 hO4 hSub4
                key src c hfit flags root (Has.param (E := E0) (k := 0) rfl) hsl hctr
                (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
            · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op (Has.num 4096)
                  (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])) ?_
              rcases hlim with hcontra | ⟨k, hlimEq⟩
              · exact absurd hcontra hlimNe0
              have hkPos : 1 ≤ k := by
                cases k with
                | zero => simp at hlimEq; omega
                | succ _ => omega
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              have hhalfEq : limit / 2 = 1024 * 2 ^ k' - 1 := by
                have h2p : 0 < 2 ^ k' := Nat.two_pow_pos k'
                rw [hlimEq, Nat.pow_succ]; omega
              have hcutEq : limit / 2 + 1 = 1024 * 2 ^ k' := by
                have h2p : 0 < 2 ^ k' := Nat.two_pow_pos k'
                omega
              have hhalfLt : limit / 2 < limit := by omega
              have hhalfExpr : Has defs E0 (.op .div (.param 4) (.num 2)) (.int (limit / 2 : Nat)) :=
                (Has.param (E := E0) (k := 4) rfl).op (Has.num 2)
                  (by simp only [Op.apply, show (0 : Int) < (2 : Nat) by decide, ite_true, fdiv_nat])
              have hcutExpr : Has defs E0 (.op .add (.op .div (.param 4) (.num 2)) (.num 1)) (.int (limit / 2 + 1 : Nat)) :=
                hhalfExpr.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
              by_cases hleCut : n ≤ limit / 2 + 1
              · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op hcutExpr
                    (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) ?_
                exact ih (limit / 2) hhalfLt (Or.inr ⟨k', hhalfEq⟩) c n root
                  (by intro h; omega) (by intro _; omega) hfit hwhole hsome
                  (Has.param rfl) (Has.param rfl) (Has.param rfl) (Has.param rfl) hhalfExpr (Has.param rfl) (Has.param rfl)
              · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op hcutExpr
                    (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
                have h2p : 0 < 2 ^ k' := Nat.two_pow_pos k'
                have hL := ih (limit / 2) hhalfLt (Or.inr ⟨k', hhalfEq⟩) c (1024 * 2 ^ k') 0
                  (by intro h; omega) (by intro _; omega) (by omega) (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  (Has.param (E := E0) (k := 2) rfl) (by rwa [hcutEq] at hcutExpr) hhalfExpr
                  (Has.param (E := E0) (k := 5) rfl) (Has.num 0)
                have hrPosExpr : Has defs E0 (.op .add (.op .add (.param 2) (.op .div (.param 4) (.num 2))) (.num 1))
                    (.int (1024 * (c + 2 ^ k') : Nat)) := by
                  have h1 : Has defs E0 (.op .add (.param 2) (.op .div (.param 4) (.num 2)))
                      (.int (1024 * c + limit / 2 : Nat)) :=
                    (Has.param (E := E0) (k := 2) rfl).op hhalfExpr (by simp only [Op.apply]; norm_cast)
                  refine h1.op (Has.num 1) ?_
                  simp only [Op.apply]
                  have heq : 1024 * c + limit / 2 + 1 = 1024 * (c + 2 ^ k') := by rw [Nat.mul_add]; omega
                  norm_cast; rw [heq]
                have hrLenExpr : Has defs E0 (.op .sub (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1)))
                    (.int (n - 1024 * 2 ^ k' : Nat)) := by
                  refine (Has.param (E := E0) (k := 3) rfl).op hcutExpr ?_
                  simp only [Op.apply]; congr 2; omega
                have hR := ih (limit / 2) hhalfLt (Or.inr ⟨k', hhalfEq⟩) (c + 2 ^ k') (n - 1024 * 2 ^ k') 0
                  (by intro h; omega) (by intro _; omega) (by rw [Nat.mul_add]; omega)
                  (by rcases hwhole with ⟨hmod, _⟩ | hend
                      · exact Or.inl ⟨by omega, by omega⟩
                      · exact Or.inr (by rw [Nat.mul_add]; omega))
                  (Or.inl (by omega))
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  hrPosExpr hrLenExpr hhalfExpr (Has.param (E := E0) (k := 5) rfl) (Has.num 0)
                rw [nodeCv_zero] at hL hR
                have hpar := parentCv_has hRotr hG hRound hPerm hCw hParent key _ _ flags root
                  (Has.param (E := E0) (k := 0) rfl) hL hR (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
                have hgt1 : ¬ (max 1 ((n + 1023) / 1024) ≤ 1) := by omega
                have hlc := leftCount_between k' n (by omega) (by omega)
                have hmL : max 1 ((1024 * 2 ^ k' + 1023) / 1024) = 2 ^ k' := by omega
                have hmR : max 1 ((n - 1024 * 2 ^ k' + 1023) / 1024) = max 1 ((n + 1023) / 1024) - 2 ^ k' := by omega
                rw [hmL] at hpar; rw [hmR] at hpar
                have hgo : Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c (max 1 ((n + 1023) / 1024)) =
                    Blake3.parentNode key flags.toUInt32
                      (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c (2 ^ k')).cv
                      (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 2 ^ k')
                        (max 1 ((n + 1023) / 1024) - 2 ^ k')).cv := by
                  rw [Blake3.tree.go, dite_eq_right hgt1]; simp only [hlc]
                rwa [← hgo] at hpar

/-- Shared `tree_at` induction helper for `blake3_hash_sha3` and `blake3_hash_neon`. -/
theorem treeAtArm64_has {defs : List Definition}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kRed4 kB4 kS4 kC4 kO4 kSub4 kB8 kS8 kC8 kO8 kSub8 kTree : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hPadB : defs[kPadB]? = some pad64ByteDef) (hPadW : defs[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : defs[kPadWs]? = some (pad64WordsDef kPadW))
    (hChain : defs[kChain]? = some (chainBlocksDef kCv kChain))
    (hChunk : defs[kChunk]? = some (chunkCvDef kCw kCv kPadWs kChain))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hB4 : defs[kB4]? = some (bcastListDef 4)) (hS4 : defs[kS4]? = some (stepTDef 4 kCv))
    (hC4 : defs[kC4]? = some (chainMidDef 4 kS4 kC4 false))
    (hO4 : defs[kO4]? = some (chunksOutDef 4 false kB4 kS4 kC4 true))
    (hSub4 : defs[kSub4]? = some (sub4Def kRed4 kO4))
    (hB8 : defs[kB8]? = some (bcastListDef 8)) (hS8 : defs[kS8]? = some (stepTDef 8 kCv))
    (hC8 : defs[kC8]? = some (chainMidDef 8 kS8 kC8 false))
    (hO8 : defs[kO8]? = some (chunksOutDef 8 false kB8 kS8 kC8 true))
    (hSub8 : defs[kSub8]? = some (sub8Def kRed4 kP4 kO8))
    (hTree : defs[kTree]? = some (treeAtArm64Def kChunk kParent kSub4 kSub8 kTree))
    (key : Vector UInt32 8) (src : List UInt8) (flags : UInt8) :
    ∀ (limit : Nat),
      (limit = 0 ∨ ∃ k, limit = 1024 * 2 ^ k - 1) →
      ∀ (c n : Nat) (root : UInt8),
        (limit = 0 → n ≤ 1024) →
        (limit ≠ 0 → n ≤ limit + 1) →
        1024 * c + n ≤ src.length →
        ((n % 1024 = 0 ∧ 0 < n) ∨ 1024 * c + n = src.length) →
        (0 < n ∨ c = 0) →
        ∀ {E : Env} {eKey eSrc ePos en eLim eFlg eRoot : Expr},
          Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
          Has defs E ePos (.int (1024 * c : Nat)) → Has defs E en (.int n) →
          Has defs E eLim (.int limit) → Has defs E eFlg (valU8 flags) →
          Has defs E eRoot (valU8 root) →
          Has defs E (.use kTree (exprCons [eKey, eSrc, ePos, en, eLim, eFlg, eRoot]))
            (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c
              (max 1 ((n + 1023) / 1024))) root)) := by
  intro limit
  induction limit using Nat.strongRecOn with
  | _ limit ih =>
    intro hlim c n root h0 hnz hfit hwhole hsome E eKey eSrc ePos en eLim eFlg eRoot hK hS hP hN hL hF hR
    have hargs := hK.cons (hS.cons (hP.cons (hN.cons (hL.cons (hF.cons (hR.cons Has.nil))))))
    refine Has.use hTree hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [treeAtArm64Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u8 flags
      · exact has_u8 root
    · let E0 : Env := { params := [valVec key, valBytes src, .int (1024 * c : Nat), .int n, .int limit, valU8 flags, valU8 root], names := [] }
      dsimp only [treeAtArm64Def]
      have hctr := has_ctr_div1024 (defs := defs) (Has.param (E := E0) (k := 2) rfl)
      by_cases hbase : n ≤ 1024 ∨ limit = 0
      · have hn1024 : n ≤ 1024 := by rcases hbase with h | h; exact h; exact h0 h
        have hc1 : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool (decide (n ≤ 1024))) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp only [Op.apply, Int.ofNat_le])
        have hc2 : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool (decide (limit = 0))) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 0)
            (by simp only [Op.apply]; by_cases hl : limit = 0 <;> simp [hl])
        have hor : Has defs E0 (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0))) (.bool true) := by
          have h := has_or hc1 hc2
          have ht : (decide (n ≤ 1024) || decide (limit = 0)) = true := by
            rcases hbase with h1 | h2
            · simp [h1]
            · simp [h2]
          rwa [ht] at h
        refine Has.ite hor ?_
        have hres := chunkCv_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk
          key src (1024 * c) n c hn1024 hfit flags root
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
          hctr (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
        rwa [leaf_treeGo_eq key flags.toUInt32 src c n hn1024 hfit hwhole hsome] at hres
      · have hgt1024 : 1024 < n := by omega
        have hlimNe0 : limit ≠ 0 := fun h => hbase (Or.inr h)
        have hleBound : n ≤ limit + 1 := hnz hlimNe0
        have hc1 : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool false) :=
          (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
        have hc2 : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool false) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 0)
            (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
        refine Has.ite (has_or hc1 hc2) ?_
        by_cases h8 : n = 8192
        · subst h8
          have h8eq : Has defs E0 (.op .eq (.param 3) (.num 8192)) (.bool true) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 8192) (by decide)
          refine Has.ite h8eq ?_
          have hsl := has_slice_fixed (defs := defs) hfit (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
          simpa [E0] using sub8_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hRed4 hB8 hS8 hC8 hO8 hSub8
            key src c hfit flags root (Has.param (E := E0) (k := 0) rfl) hsl hctr
            (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
        · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op (Has.num 8192)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])) ?_
          by_cases h4 : n = 4096
          · subst h4
            have h4eq : Has defs E0 (.op .eq (.param 3) (.num 4096)) (.bool true) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 4096) (by decide)
            refine Has.ite h4eq ?_
            have hsl := has_slice_fixed (defs := defs) hfit (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
            simpa [E0] using sub4_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hRed4 hB4 hS4 hC4 hO4 hSub4
              key src c hfit flags root (Has.param (E := E0) (k := 0) rfl) hsl hctr
              (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
          · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op (Has.num 4096)
                (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])) ?_
            rcases hlim with hcontra | ⟨k, hlimEq⟩
            · exact absurd hcontra hlimNe0
            have hkPos : 1 ≤ k := by
              cases k with
              | zero => simp at hlimEq; omega
              | succ _ => omega
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hhalfEq : limit / 2 = 1024 * 2 ^ k' - 1 := by
              have h2p : 0 < 2 ^ k' := Nat.two_pow_pos k'
              rw [hlimEq, Nat.pow_succ]; omega
            have hcutEq : limit / 2 + 1 = 1024 * 2 ^ k' := by
              have h2p : 0 < 2 ^ k' := Nat.two_pow_pos k'
              omega
            have hhalfLt : limit / 2 < limit := by omega
            have hhalfExpr : Has defs E0 (.op .div (.param 4) (.num 2)) (.int (limit / 2 : Nat)) :=
              (Has.param (E := E0) (k := 4) rfl).op (Has.num 2)
                (by simp only [Op.apply, show (0 : Int) < (2 : Nat) by decide, ite_true, fdiv_nat])
            have hcutExpr : Has defs E0 (.op .add (.op .div (.param 4) (.num 2)) (.num 1)) (.int (limit / 2 + 1 : Nat)) :=
              hhalfExpr.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
            by_cases hleCut : n ≤ limit / 2 + 1
            · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op hcutExpr
                  (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) ?_
              exact ih (limit / 2) hhalfLt (Or.inr ⟨k', hhalfEq⟩) c n root
                (by intro h; omega) (by intro _; omega) hfit hwhole hsome
                (Has.param rfl) (Has.param rfl) (Has.param rfl) (Has.param rfl) hhalfExpr (Has.param rfl) (Has.param rfl)
            · refine Has.ite ((Has.param (E := E0) (k := 3) rfl).op hcutExpr
                  (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
              have h2p : 0 < 2 ^ k' := Nat.two_pow_pos k'
              have hL := ih (limit / 2) hhalfLt (Or.inr ⟨k', hhalfEq⟩) c (1024 * 2 ^ k') 0
                (by intro h; omega) (by intro _; omega) (by omega) (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                (Has.param (E := E0) (k := 2) rfl) (by rwa [hcutEq] at hcutExpr) hhalfExpr
                (Has.param (E := E0) (k := 5) rfl) (Has.num 0)
              have hrPosExpr : Has defs E0 (.op .add (.op .add (.param 2) (.op .div (.param 4) (.num 2))) (.num 1))
                  (.int (1024 * (c + 2 ^ k') : Nat)) := by
                have h1 : Has defs E0 (.op .add (.param 2) (.op .div (.param 4) (.num 2)))
                    (.int (1024 * c + limit / 2 : Nat)) :=
                  (Has.param (E := E0) (k := 2) rfl).op hhalfExpr (by simp only [Op.apply]; norm_cast)
                refine h1.op (Has.num 1) ?_
                simp only [Op.apply]
                have heq : 1024 * c + limit / 2 + 1 = 1024 * (c + 2 ^ k') := by rw [Nat.mul_add]; omega
                norm_cast; rw [heq]
              have hrLenExpr : Has defs E0 (.op .sub (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1)))
                  (.int (n - 1024 * 2 ^ k' : Nat)) := by
                refine (Has.param (E := E0) (k := 3) rfl).op hcutExpr ?_
                simp only [Op.apply]; congr 2; omega
              have hR := ih (limit / 2) hhalfLt (Or.inr ⟨k', hhalfEq⟩) (c + 2 ^ k') (n - 1024 * 2 ^ k') 0
                (by intro h; omega) (by intro _; omega) (by rw [Nat.mul_add]; omega)
                (by rcases hwhole with ⟨hmod, _⟩ | hend
                    · exact Or.inl ⟨by omega, by omega⟩
                    · exact Or.inr (by rw [Nat.mul_add]; omega))
                (Or.inl (by omega))
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                hrPosExpr hrLenExpr hhalfExpr (Has.param (E := E0) (k := 5) rfl) (Has.num 0)
              rw [nodeCv_zero] at hL hR
              have hpar := parentCv_has hRotr hG hRound hPerm hCw hParent key _ _ flags root
                (Has.param (E := E0) (k := 0) rfl) hL hR (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
              have hgt1 : ¬ (max 1 ((n + 1023) / 1024) ≤ 1) := by omega
              have hlc := leftCount_between k' n (by omega) (by omega)
              have hmL : max 1 ((1024 * 2 ^ k' + 1023) / 1024) = 2 ^ k' := by omega
              have hmR : max 1 ((n - 1024 * 2 ^ k' + 1023) / 1024) = max 1 ((n + 1023) / 1024) - 2 ^ k' := by omega
              rw [hmL] at hpar; rw [hmR] at hpar
              have hgo : Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c (max 1 ((n + 1023) / 1024)) =
                  Blake3.parentNode key flags.toUInt32
                    (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) c (2 ^ k')).cv
                    (Blake3.tree.go key flags.toUInt32 (allChunks key flags.toUInt32 src) (c + 2 ^ k')
                      (max 1 ((n + 1023) / 1024) - 2 ^ k')).cv := by
                rw [Blake3.tree.go, dite_eq_right hgt1]; simp only [hlc]
              rwa [← hgo] at hpar

theorem topLimitAvx512_has {defs : List Definition} {E : Env} {kTop : Nat}
    (hTop : defs[kTop]? = some topLimitAvx512Def)
    (n : Nat) (hn : n < 4611686018427387904) {en : Expr} (hN : Has defs E en (.int n)) :
    ∃ lim : Nat, Has defs E (.use kTop (exprCons [en])) (.int lim) ∧
      (lim = 0 ∨ ∃ k, lim = 1024 * 2 ^ k - 1) ∧ (lim = 0 → n ≤ 1024) ∧ (lim ≠ 0 → n ≤ lim + 1) := by
  let lim : Nat :=
    if n ≤ 1024 then 0 else if n ≤ 4096 then 4095 else if n ≤ 16384 then 16383
    else if n ≤ 65536 then 65535 else if n ≤ 1048576 then 1048575 else 4611686018427387903
  refine ⟨lim, ?_, ?_, ?_, ?_⟩
  · refine Has.use hTop (hN.cons Has.nil) rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [topLimitAvx512Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; simp [Kind.has]
    · let E0 : Env := { params := [.int n], names := [] }
      by_cases h1 : n ≤ 1024
      · simp only [lim, ite_eq_left h1]
        exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1024)
          (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 0)
      · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1024)
          (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
        by_cases h2 : n ≤ 4096
        · simp only [lim, ite_eq_right h1, ite_eq_left h2]
          exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 4096)
            (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 4095)
        · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 4096)
            (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
          by_cases h3 : n ≤ 16384
          · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 16384)
              (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 16383)
          · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 16384)
              (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
            by_cases h4 : n ≤ 65536
            · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
              exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 65536)
                (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 65535)
            · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 65536)
                (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
              by_cases h5 : n ≤ 1048576
              · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
                exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1048576)
                  (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 1048575)
              · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
                exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1048576)
                  (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) (Has.num 4611686018427387903)
  · dsimp only [lim]
    by_cases h1 : n ≤ 1024; · simp [h1]
    · by_cases h2 : n ≤ 4096; · simp [h1, h2]; exact ⟨2, by decide⟩
      · by_cases h3 : n ≤ 16384; · simp [h1, h2, h3]; exact ⟨4, by decide⟩
        · by_cases h4 : n ≤ 65536; · simp [h1, h2, h3, h4]; exact ⟨6, by decide⟩
          · by_cases h5 : n ≤ 1048576; · simp [h1, h2, h3, h4, h5]; exact ⟨10, by decide⟩
            · simp [h1, h2, h3, h4, h5]; exact ⟨52, by decide⟩
  · intro h; dsimp only [lim] at h
    by_cases h1 : n ≤ 1024; · exact h1
    · exfalso; simp only [ite_eq_right h1] at h
      by_cases h2 : n ≤ 4096; · simp [h2] at h
      · simp only [ite_eq_right h2] at h
        by_cases h3 : n ≤ 16384; · simp [h3] at h
        · simp only [ite_eq_right h3] at h
          by_cases h4 : n ≤ 65536; · simp [h4] at h
          · simp only [ite_eq_right h4] at h
            by_cases h5 : n ≤ 1048576 <;> simp [h5] at h
  · dsimp only [lim]
    by_cases h1 : n ≤ 1024; · simp [h1]
    · by_cases h2 : n ≤ 4096; · simp [h1, h2]
      · by_cases h3 : n ≤ 16384; · simp [h1, h2, h3]
        · by_cases h4 : n ≤ 65536; · simp [h1, h2, h3, h4]
          · by_cases h5 : n ≤ 1048576; · simp [h1, h2, h3, h4, h5]
            · simp [h1, h2, h3, h4, h5]; omega

theorem topLimitArm64_has {defs : List Definition} {E : Env} {kTop : Nat}
    (hTop : defs[kTop]? = some topLimitArm64Def)
    (n : Nat) (hn : n < 4611686018427387904) {en : Expr} (hN : Has defs E en (.int n)) :
    ∃ lim : Nat, Has defs E (.use kTop (exprCons [en])) (.int lim) ∧
      (lim = 0 ∨ ∃ k, lim = 1024 * 2 ^ k - 1) ∧ (lim = 0 → n ≤ 1024) ∧ (lim ≠ 0 → n ≤ lim + 1) := by
  let lim : Nat :=
    if n ≤ 1024 then 0 else if n ≤ 4096 then 4095 else if n ≤ 8192 then 8191
    else if n ≤ 65536 then 65535 else if n ≤ 1048576 then 1048575 else 4611686018427387903
  refine ⟨lim, ?_, ?_, ?_, ?_⟩
  · refine Has.use hTop (hN.cons Has.nil) rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [topLimitArm64Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; simp [Kind.has]
    · let E0 : Env := { params := [.int n], names := [] }
      by_cases h1 : n ≤ 1024
      · simp only [lim, ite_eq_left h1]
        exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1024)
          (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 0)
      · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1024)
          (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
        by_cases h2 : n ≤ 4096
        · simp only [lim, ite_eq_right h1, ite_eq_left h2]
          exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 4096)
            (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 4095)
        · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 4096)
            (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
          by_cases h3 : n ≤ 8192
          · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 8192)
              (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 8191)
          · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 8192)
              (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
            by_cases h4 : n ≤ 65536
            · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
              exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 65536)
                (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 65535)
            · refine Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 65536)
                (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) ?_
              by_cases h5 : n ≤ 1048576
              · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
                exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1048576)
                  (by simp only [Op.apply]; rw [decide_eq_true (by omega)])) (Has.num 1048575)
              · simp only [lim, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
                exact Has.ite ((Has.param (E := E0) (k := 0) rfl).op (Has.num 1048576)
                  (by simp only [Op.apply]; rw [decide_eq_false (by omega)])) (Has.num 4611686018427387903)
  · dsimp only [lim]
    by_cases h1 : n ≤ 1024; · simp [h1]
    · by_cases h2 : n ≤ 4096; · simp [h1, h2]; exact ⟨2, by decide⟩
      · by_cases h3 : n ≤ 8192; · simp [h1, h2, h3]; exact ⟨3, by decide⟩
        · by_cases h4 : n ≤ 65536; · simp [h1, h2, h3, h4]; exact ⟨6, by decide⟩
          · by_cases h5 : n ≤ 1048576; · simp [h1, h2, h3, h4, h5]; exact ⟨10, by decide⟩
            · simp [h1, h2, h3, h4, h5]; exact ⟨52, by decide⟩
  · intro h; dsimp only [lim] at h
    by_cases h1 : n ≤ 1024; · exact h1
    · exfalso; simp only [ite_eq_right h1] at h
      by_cases h2 : n ≤ 4096; · simp [h2] at h
      · simp only [ite_eq_right h2] at h
        by_cases h3 : n ≤ 8192; · simp [h3] at h
        · simp only [ite_eq_right h3] at h
          by_cases h4 : n ≤ 65536; · simp [h4] at h
          · simp only [ite_eq_right h4] at h
            by_cases h5 : n ≤ 1048576 <;> simp [h5] at h
  · dsimp only [lim]
    by_cases h1 : n ≤ 1024; · simp [h1]
    · by_cases h2 : n ≤ 4096; · simp [h1, h2]
      · by_cases h3 : n ≤ 8192; · simp [h1, h2, h3]
        · by_cases h4 : n ≤ 65536; · simp [h1, h2, h3, h4]
          · by_cases h5 : n ≤ 1048576; · simp [h1, h2, h3, h4, h5]
            · simp [h1, h2, h3, h4, h5]; omega

/-! ## Connecting `nodeCv (Blake3.tree ...)` to `Blake3.blake3` and `Accord.verify_sound` -/

theorem root_t_zero (key : Vector UInt32 8) (mode : UInt32) (src : List UInt8) :
    (Blake3.tree key mode (allChunks key mode src)).t = 0 := by
  unfold Blake3.tree
  have hsz : (allChunks key mode src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunks]
  rw [hsz]
  by_cases h1 : max 1 ((src.length + 1023) / 1024) ≤ 1
  · rw [Blake3.tree.go, dite_eq_left h1]
    have hpos : 0 < (allChunks key mode src).size := by rw [hsz]; omega
    rw [getElem!_pos (allChunks key mode src) 0 hpos]
    simp only [allChunks, Array.getElem_map, Array.getElem_range]
    unfold Blake3.chunkNode
    simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    rfl
  · rw [Blake3.tree.go, dite_eq_right h1]; rfl

theorem blake3_output_32 (key : Vector UInt32 8) (mode : UInt32) (src : List UInt8) :
    (Blake3.blake3 key mode ⟨src.toArray⟩ 32).data.toList =
      (Blake3.bytesLE (nodeCv (Blake3.tree key mode (allChunks key mode src)) 8).toList).data.toList := by
  unfold Blake3.blake3 Blake3.output nodeCv
  dsimp only
  have hchunks : (Array.range (max 1 (((ByteArray.mk src.toArray).size + 1023) / 1024))).map
      (fun i => Blake3.chunkNode key mode ((ByteArray.mk src.toArray).extract (1024 * i) (1024 * (i + 1))) i) =
      allChunks key mode src := by
    rfl
  rw [hchunks]
  have ht0 := root_t_zero key mode src
  have h8r : (8 : UInt8).toUInt32 = Blake3.ROOT := rfl
  rw [h8r, show (32 + 63) / 64 = 1 by decide]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  have h0u : (0 : Nat).toUInt64 = 0 := rfl
  rw [h0u, ← ht0]
  let v := Blake3.BLAKE3_COMPRESS
    (Blake3.tree key mode (allChunks key mode src)).h
    (Blake3.tree key mode (allChunks key mode src)).m
    (Blake3.tree key mode (allChunks key mode src)).t
    (Blake3.tree key mode (allChunks key mode src)).len
    ((Blake3.tree key mode (allChunks key mode src)).flags ||| Blake3.ROOT)
  show ((Blake3.bytesLE v.toList).extract 0 32).data.toList = (Blake3.bytesLE (Blake3.first8 v).toList).data.toList
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15], _ =>
    simp [Blake3.bytesLE, Blake3.first8, Blake3.lo, ByteArray.data_extract,
      List.extract_toArray, List.extract_eq_take_drop, Vector.toList_ofFn, List.ofFn_succ]

theorem memBytes_eq_bytesLE_of_memWords (mem : Nat → Ode.Byte) (at_ : Nat) (v : Vector UInt32 8)
    (hw : memWords mem at_ 8 = v.toList) :
    memBytes mem at_ 32 = (Blake3.bytesLE v.toList).data.toList := by
  have hword : ∀ i : Fin 8, UInt32.ofNat (Ode.load mem (at_ + i.val * 4) 4) = v[i] := by
    intro i
    have h1 := congrArg (fun l => l[i.val]?) hw
    simp only [memWords, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some] at h1
    have h2 : v.toList[i.val]? = some v[i] := by
      rw [List.getElem?_eq_getElem (by simp [i.isLt])]; rfl
    rw [h2] at h1; exact Option.some.inj h1
  have hbytes4 : ∀ (i : Fin 8),
      [UInt8.ofNat (mem (at_ + i.val * 4)).val,
       UInt8.ofNat (mem (at_ + i.val * 4 + 1)).val,
       UInt8.ofNat (mem (at_ + i.val * 4 + 2)).val,
       UInt8.ofNat (mem (at_ + i.val * 4 + 3)).val] =
      [v[i].toUInt8, (v[i] >>> 8).toUInt8, (v[i] >>> 16).toUInt8, (v[i] >>> 24).toUInt8] := by
    intro i
    have hwi := hword i
    rw [← hwi]
    have hld : Ode.load mem (at_ + i.val * 4) 4 =
        (mem (at_ + i.val * 4)).val +
        256 * ((mem (at_ + i.val * 4 + 1)).val +
        256 * ((mem (at_ + i.val * 4 + 2)).val +
        256 * (mem (at_ + i.val * 4 + 3)).val)) := by
      simp [Ode.load, Nat.add_assoc]
    have hb0 := (mem (at_ + i.val * 4)).isLt
    have hb1 := (mem (at_ + i.val * 4 + 1)).isLt
    have hb2 := (mem (at_ + i.val * 4 + 2)).isLt
    have hb3 := (mem (at_ + i.val * 4 + 3)).isLt
    have hlt : Ode.load mem (at_ + i.val * 4) 4 < 2 ^ 32 := by rw [hld]; omega
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply UInt8.toNat_inj.mp; simp [UInt32.toUInt8, hld]; omega
    · apply UInt8.toNat_inj.mp; simp [UInt32.toUInt8, Nat.shiftRight_eq_div_pow, hld]; omega
    · apply UInt8.toNat_inj.mp; simp [UInt32.toUInt8, Nat.shiftRight_eq_div_pow, hld]; omega
    · apply UInt8.toNat_inj.mp; simp [UInt32.toUInt8, Nat.shiftRight_eq_div_pow, hld]; omega
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    have b0 := hbytes4 ⟨0, by decide⟩; have b1 := hbytes4 ⟨1, by decide⟩
    have b2 := hbytes4 ⟨2, by decide⟩; have b3 := hbytes4 ⟨3, by decide⟩
    have b4 := hbytes4 ⟨4, by decide⟩; have b5 := hbytes4 ⟨5, by decide⟩
    have b6 := hbytes4 ⟨6, by decide⟩; have b7 := hbytes4 ⟨7, by decide⟩
    simp [Nat.add_assoc] at b0 b1 b2 b3 b4 b5 b6 b7
    simp [Blake3.bytesLE, memBytes, List.range, List.range.loop,
      b0, b1, b2, b3, b4, b5, b6, b7]
    repeat (first | constructor | rfl)

/-- Generic machine-code soundness harness shared by `blake3_hash_avx512`, `blake3_hash_sha3`, and `blake3_hash_neon`. -/
private theorem blake3_hash_verified_of {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String} {kTree kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3HashProc needs kTree kTop)
    (hEval : ∀ {E : Env} (key : Vector UInt32 8) (src : List UInt8) (flags : UInt8),
      src.length < 4611686018427387904 →
      Has a.definitions E (.param 0) (valBytes src) →
      Has a.definitions E (.param 1) (valVec key) →
      Has a.definitions E (.param 2) (valU8 flags) →
      Has a.definitions E (.use kTree (exprCons [
        .param 1, .param 0, .num 0, .len (.param 0),
        .use kTop (exprCons [.len (.param 0)]), .param 2, .num 8]))
        (valVec (nodeCv (Blake3.tree key flags.toUInt32 (allChunks key flags.toUInt32 src)) 8))) :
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
              let src := memBytes s.mem (s.reg (r[0]!)) (s.reg (r[1]!))
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[2]!)) 8).toArray, by simp [memWords]⟩
              let flags := UInt8.ofNat (s.reg (r[3]!))
              memBytes s'.mem (s.reg (r[4]!)) 32 =
                (Blake3.blake3 key flags.toUInt32 ⟨src.toArray⟩ 32).data.toList) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem : (.op .eq (.param 3) (.use kTree (exprCons [
      .param 1, .param 0, .num 0, .len (.param 0),
      .use kTop (exprCons [.len (.param 0)]), .param 2, .num 8]))) ∈ (blake3HashProc needs kTree kTop).ensures :=
    List.mem_cons_self
  have htrue := heall _ hmem
  have hsrcSame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memBytes s'.mem (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) =
      memBytes s.mem (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) := by
    intro armB harmB
    have hcalledB : (blake3HashProc needs kTree kTop).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    simp only [memBytes]
    apply List.map_congr_left
    intro i hi
    have hiLen : i < s.reg ((argRegs armB)[1]!) := List.mem_range.mp hi
    have hnotW : ¬ (blake3HashProc needs kTree kTop).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i) := by
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 none (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) rfl (by
          cases armB <;> simp [Procedure.array, blake3HashProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi
        · omega
        · simp only [inStack] at hstk; omega
        · simp only [inStack] at hstk; omega
      · simp only [blake3HashProc, List.mem_singleton] at hk; subst hk
        have h0 : (blake3HashProc needs kTree kTop).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), s.reg ((argRegs armB)[1]!), by
            cases armB <;> simp [Procedure.array, blake3HashProc, places, argRegs, span, Kind.bytes],
            by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [blake3HashProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, blake3HashProc] at hap
    rw [hret.2.2.2.2 (s.reg ((argRegs armB)[0]!) + i) (harmB ▸ hnotW)]
  have hkeySame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memWords s'.mem (s.reg ((argRegs armB)[2]!)) 8 =
      memWords s.mem (s.reg ((argRegs armB)[2]!)) 8 := by
    intro armB harmB
    have hcalledB : (blake3HashProc needs kTree kTop).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hbyte : ∀ j < 32, s'.mem (s.reg ((argRegs armB)[2]!) + j) = s.mem (s.reg ((argRegs armB)[2]!) + j) := by
      intro j hj
      have hnotW : ¬ (blake3HashProc needs kTree kTop).mayWrite armB n s (s.reg ((argRegs armB)[2]!) + j) := by
        rintro (hstk | ⟨k, hk, hhold⟩)
        · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[2]!)) 32 rfl (by
            cases armB <;> simp [Procedure.array, blake3HashProc, places, argRegs, span, Kind.bytes])
          rcases harr.2.2.2 with h0 | hlo | hhi
          · omega
          · simp only [inStack] at hstk; omega
          · simp only [inStack] at hstk; omega
        · simp only [blake3HashProc, List.mem_singleton] at hk; subst hk
          have h1 : (blake3HashProc needs kTree kTop).holds armB s 1 (s.reg ((argRegs armB)[2]!) + j) :=
            ⟨s.reg ((argRegs armB)[2]!), 32, by
              cases armB <;> simp [Procedure.array, blake3HashProc, places, argRegs, span, Kind.bytes],
              by omega, by omega⟩
          have hap := hcalledB.apart 3 (by simp [blake3HashProc]) 1 (by decide) _ hhold h1
          simp [Procedure.mayShare, blake3HashProc] at hap
      exact hret.2.2.2.2 (s.reg ((argRegs armB)[2]!) + j) (harmB ▸ hnotW)
    simp only [memWords]
    apply List.map_congr_left
    intro i hi
    have hi8 : i < 8 := List.mem_range.mp hi
    congr 1
    simp only [Ode.load, Nat.add_assoc]
    rw [hbyte (i * 4) (by omega), hbyte (i * 4 + 1) (by omega),
        hbyte (i * 4 + 2) (by omega), hbyte (i * 4 + 3) (by omega)]
  have hstep : ∀ (r0 r1 r2 r3 r4 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 →
      E = { params := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                       (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                       Val.int (s.reg r3 % 256 : Nat),
                       (Kind.unsigned 4).inMemory s.mem (s.reg r4) 8],
            old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                    (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                    Val.int (s.reg r3 % 256 : Nat),
                    (Kind.unsigned 4).inMemory s.mem (s.reg r4) 8] } →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8,
                        Val.int (s.reg r3 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r4) 8],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                     Val.int (s.reg r3 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r4) 8] } →
      memBytes s'.mem (s.reg r4) 32 =
        (Blake3.blake3 ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
          (UInt8.ofNat (s.reg r3)).toUInt32 ⟨(memBytes s.mem (s.reg r0) (s.reg r1)).toArray⟩ 32).data.toList := by
    intro r0 r1 r2 r3 r4 armB harmB hr0 hr1 hr2 hr3 hr4 hE hEa
    have hsrcS : memBytes s'.mem (s.reg r0) (s.reg r1) = memBytes s.mem (s.reg r0) (s.reg r1) := by
      rw [← hr0, ← hr1]; exact hsrcSame armB harmB
    have hkeyS : memWords s'.mem (s.reg r2) 8 = memWords s.mem (s.reg r2) 8 := by
      rw [← hr2]; exact hkeySame armB harmB
    let srcL : List UInt8 := memBytes s.mem (s.reg r0) (s.reg r1)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
    let flg : UInt8 := UInt8.ofNat (s.reg r3)
    have hsrcLen : srcL.length < 4611686018427387904 := by
      have hreq := hcalled.requires (.op .lt (.len (.param 0)) (.num 4611686018427387904)) List.mem_cons_self
      have hsrcE : Has a.definitions E (.param 0) (valBytes srcL) :=
        Has.param (E := E) (k := 0) (by rw [hE]; simp only [List.getElem?_cons_zero, inMemory_u8]; rfl)
      have hlenE : Has a.definitions E (.len (.param 0)) (.int srcL.length) := by
        simpa [valBytes] using hsrcE.len
      have hltE : Has a.definitions E (.op .lt (.len (.param 0)) (.num 4611686018427387904))
          (.bool (decide ((srcL.length : Int) < 4611686018427387904))) :=
        hlenE.op (Has.num 4611686018427387904) (by simp [Op.apply])
      have heq := Has.unique hreq hltE
      injection heq with hb
      have hd : decide ((srcL.length : Int) < 4611686018427387904) = true := hb.symm
      rw [decide_eq_true_eq] at hd
      omega
    have hsrcP : Has a.definitions Ea (.param 0) (valBytes srcL) :=
      Has.param (E := Ea) (k := 0) (by rw [hEa]; simp only [List.getElem?_cons_zero, inMemory_u8, hsrcS]; rfl)
    have hkeyP : Has a.definitions Ea (.param 1) (valVec keyVec) :=
      Has.param (E := Ea) (k := 1) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, inMemory_u32, hkeyS]; rfl)
    have hflgP : Has a.definitions Ea (.param 2) (valU8 flg) :=
      Has.param (E := Ea) (k := 2) (by rw [hEa]; simp [valU8, flg])
    have hdstP : Has a.definitions Ea (.param 3) (valWords (memWords s'.mem (s.reg r4) 8)) :=
      Has.param (E := Ea) (k := 3) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, inMemory_u32])
    have hrhs := hEval keyVec srcL flg hsrcLen hsrcP hkeyP hflgP
    have hcmp : Has a.definitions Ea
        (.op .eq (.param 3) (.use kTree (exprCons [
          .param 1, .param 0, .num 0, .len (.param 0),
          .use kTop (exprCons [.len (.param 0)]), .param 2, .num 8])))
        (.bool (decide (valWords (memWords s'.mem (s.reg r4) 8) =
          valVec (nodeCv (Blake3.tree keyVec flg.toUInt32 (allChunks keyVec flg.toUInt32 srcL)) 8)))) :=
      hdstP.op hrhs (by simp [Op.apply])
    have hbool := Has.unique htrue hcmp
    injection hbool with hb
    have hvalEq : valWords (memWords s'.mem (s.reg r4) 8) =
        valVec (nodeCv (Blake3.tree keyVec flg.toUInt32 (allChunks keyVec flg.toUInt32 srcL)) 8) :=
      of_decide_eq_true hb.symm
    have hwords : memWords s'.mem (s.reg r4) 8 =
        (nodeCv (Blake3.tree keyVec flg.toUInt32 (allChunks keyVec flg.toUInt32 srcL)) 8).toList := by
      unfold valVec valWords at hvalEq; injection hvalEq with hl; exact valWords_inj hl
    rw [memBytes_eq_bytesLE_of_memWords s'.mem (s.reg r4) _ hwords, ← blake3_output_32]
  have hvalBefore := hcalled.values
  dsimp only [arm] at hvalBefore ⊢
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter hvalBefore
    simp [Procedure.after, Procedure.before, blake3HashProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter hvalBefore
    exact hstep 7 6 2 1 8 false harmB rfl rfl rfl rfl rfl hvalBefore.symm hafter.symm
  · rw [harmB] at hafter hvalBefore
    simp [Procedure.after, Procedure.before, blake3HashProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter hvalBefore
    exact hstep 0 1 2 3 31 true harmB rfl rfl rfl rfl rfl hvalBefore.symm hafter.symm

/-- **End-to-end machine-code soundness for whole-message `blake3_hash_avx512`**:
    any x86-64 AVX-512 object file accepted by `Accord.verify` for `blake3_hash_avx512`
    computes the exact 32-byte `Blake3.blake3 key flags.toUInt32 ⟨src.toArray⟩ 32` digest
    from `Blake3Spec.lean` for every message of length `< 2^62`, every key, and every mode flag
    (`hash`, `keyed_hash`, `derive_key`), while keeping message bytes and key out of the trace. -/
theorem blake3_hash_avx512_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kP8 kP16 kRed4 kB4 kS4 kC4 kO4 kSub4 kB16 kS16 kC16 kO16 kSub16
     kB32 kS32 kC32 kO32 kSub32 kTree kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3HashProc needs kTree kTop)
    (hRotr : a.definitions[kRotr]? = some rotr32Def) (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr)) (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef) (hCw : a.definitions[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : a.definitions[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hPadB : a.definitions[kPadB]? = some pad64ByteDef) (hPadW : a.definitions[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : a.definitions[kPadWs]? = some (pad64WordsDef kPadW))
    (hChain : a.definitions[kChain]? = some (chainBlocksDef kCv kChain))
    (hChunk : a.definitions[kChunk]? = some (chunkCvDef kCw kCv kPadWs kChain))
    (hParent : a.definitions[kParent]? = some (parentCvDef kCw))
    (hP4 : a.definitions[kP4]? = some (parentsDef 4 kParent))
    (hP8 : a.definitions[kP8]? = some (parentsDef 8 kParent))
    (hP16 : a.definitions[kP16]? = some (parentsDef 16 kParent))
    (hRed4 : a.definitions[kRed4]? = some (reduce4Def kParent))
    (hB4 : a.definitions[kB4]? = some bcast4hDef) (hS4 : a.definitions[kS4]? = some (step4hDef kCv))
    (hC4 : a.definitions[kC4]? = some (chainMidDef 4 kS4 kC4 false))
    (hO4 : a.definitions[kO4]? = some (chunks4hOutDef kB4 kS4 kC4 true))
    (hSub4 : a.definitions[kSub4]? = some (sub4Def kRed4 kO4))
    (hB16 : a.definitions[kB16]? = some (bcastListDef 16)) (hS16 : a.definitions[kS16]? = some (stepTDef 16 kCv))
    (hC16 : a.definitions[kC16]? = some (chainMidDef 16 kS16 kC16 false))
    (hO16 : a.definitions[kO16]? = some (chunksOutDef 16 false kB16 kS16 kC16 false))
    (hSub16 : a.definitions[kSub16]? = some (sub16Def kRed4 kP4 kP8 kO16))
    (hB32 : a.definitions[kB32]? = some (bcastListDef 32)) (hS32 : a.definitions[kS32]? = some (stepTDef 32 kCv))
    (hC32 : a.definitions[kC32]? = some (chainMidDef 32 kS32 kC32 false))
    (hO32 : a.definitions[kO32]? = some (chunksOutDef 32 false kB32 kS32 kC32 false))
    (hSub32 : a.definitions[kSub32]? = some (sub32Def kRed4 kP4 kP8 kP16 kO32))
    (hTree : a.definitions[kTree]? = some (treeAtAvx512Def kChunk kParent kSub4 kSub16 kSub32 kTree))
    (hTop : a.definitions[kTop]? = some topLimitAvx512Def) :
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
              let src := memBytes s.mem (s.reg (r[0]!)) (s.reg (r[1]!))
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[2]!)) 8).toArray, by simp [memWords]⟩
              let flags := UInt8.ofNat (s.reg (r[3]!))
              memBytes s'.mem (s.reg (r[4]!)) 32 =
                (Blake3.blake3 key flags.toUInt32 ⟨src.toArray⟩ 32).data.toList) s := by
  refine blake3_hash_verified_of accepted hproc fun {E} key src flags hlen hSrc hKey hFlg => ?_
  have hlenP : Has a.definitions E (.len (.param 0)) (.int src.length) := by simpa [valBytes] using hSrc.len
  obtain ⟨lim, hLim, hPow, h0, hnz⟩ := topLimitAvx512_has hTop src.length hlen hlenP
  have ht := treeAtAvx512_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk hParent
    hP4 hP8 hP16 hRed4 hB4 hS4 hC4 hO4 hSub4 hB16 hS16 hC16 hO16 hSub16 hB32 hS32 hC32 hO32 hSub32 hTree
    key src flags lim hPow 0 src.length 8 h0 hnz (by omega) (Or.inr (by omega)) (Or.inr rfl)
    hKey hSrc (Has.num 0) hlenP hLim hFlg (Has.num 8)
  have hsz : (allChunks key flags.toUInt32 src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunks]
  simpa [Blake3.tree, hsz] using ht

/-- **End-to-end machine-code soundness for whole-message AArch64 `blake3_hash_sha3` and `blake3_hash_neon`**:
    any AArch64 object file accepted by `Accord.verify` for `blake3_hash_sha3` or `blake3_hash_neon`
    computes the exact 32-byte `Blake3.blake3 key flags.toUInt32 ⟨src.toArray⟩ 32` digest
    from `Blake3Spec.lean` for every message of length `< 2^62`, every key, and every mode flag,
    while keeping message bytes and key out of the trace. -/
theorem blake3_hash_arm64_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kRed4 kB4 kS4 kC4 kO4 kSub4 kB8 kS8 kC8 kO8 kSub8 kTree kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3HashProc needs kTree kTop)
    (hRotr : a.definitions[kRotr]? = some rotr32Def) (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr)) (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef) (hCw : a.definitions[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : a.definitions[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hPadB : a.definitions[kPadB]? = some pad64ByteDef) (hPadW : a.definitions[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : a.definitions[kPadWs]? = some (pad64WordsDef kPadW))
    (hChain : a.definitions[kChain]? = some (chainBlocksDef kCv kChain))
    (hChunk : a.definitions[kChunk]? = some (chunkCvDef kCw kCv kPadWs kChain))
    (hParent : a.definitions[kParent]? = some (parentCvDef kCw))
    (hP4 : a.definitions[kP4]? = some (parentsDef 4 kParent))
    (hRed4 : a.definitions[kRed4]? = some (reduce4Def kParent))
    (hB4 : a.definitions[kB4]? = some (bcastListDef 4)) (hS4 : a.definitions[kS4]? = some (stepTDef 4 kCv))
    (hC4 : a.definitions[kC4]? = some (chainMidDef 4 kS4 kC4 false))
    (hO4 : a.definitions[kO4]? = some (chunksOutDef 4 false kB4 kS4 kC4 true))
    (hSub4 : a.definitions[kSub4]? = some (sub4Def kRed4 kO4))
    (hB8 : a.definitions[kB8]? = some (bcastListDef 8)) (hS8 : a.definitions[kS8]? = some (stepTDef 8 kCv))
    (hC8 : a.definitions[kC8]? = some (chainMidDef 8 kS8 kC8 false))
    (hO8 : a.definitions[kO8]? = some (chunksOutDef 8 false kB8 kS8 kC8 true))
    (hSub8 : a.definitions[kSub8]? = some (sub8Def kRed4 kP4 kO8))
    (hTree : a.definitions[kTree]? = some (treeAtArm64Def kChunk kParent kSub4 kSub8 kTree))
    (hTop : a.definitions[kTop]? = some topLimitArm64Def) :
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
              let src := memBytes s.mem (s.reg (r[0]!)) (s.reg (r[1]!))
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[2]!)) 8).toArray, by simp [memWords]⟩
              let flags := UInt8.ofNat (s.reg (r[3]!))
              memBytes s'.mem (s.reg (r[4]!)) 32 =
                (Blake3.blake3 key flags.toUInt32 ⟨src.toArray⟩ 32).data.toList) s := by
  refine blake3_hash_verified_of accepted hproc fun {E} key src flags hlen hSrc hKey hFlg => ?_
  have hlenP : Has a.definitions E (.len (.param 0)) (.int src.length) := by simpa [valBytes] using hSrc.len
  obtain ⟨lim, hLim, hPow, h0, hnz⟩ := topLimitArm64_has hTop src.length hlen hlenP
  have ht := treeAtArm64_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk hParent
    hP4 hRed4 hB4 hS4 hC4 hO4 hSub4 hB8 hS8 hC8 hO8 hSub8 hTree
    key src flags lim hPow 0 src.length 8 h0 hnz (by omega) (Or.inr (by omega)) (Or.inr rfl)
    hKey hSrc (Has.num 0) hlenP hLim hFlg (Has.num 8)
  have hsz : (allChunks key flags.toUInt32 src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunks]
  simpa [Blake3.tree, hsz] using ht

end AccordBlake3
