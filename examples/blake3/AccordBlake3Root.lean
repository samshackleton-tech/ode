import AccordBlake3Tree

namespace AccordBlake3

open Accord

/-! ## Arbitrary-counter subtrees (`blake3_subtree_*`) and `Blake3.Node` roots (`blake3_root_*`) -/

/-- Chunk nodes of `src` starting at arbitrary chunk counter `baseCtr`. At `baseCtr = 0`, this is `allChunks`. -/
def allChunksAt (key : Vector UInt32 8) (mode : UInt32) (baseCtr : Nat) (src : List UInt8) : Array Blake3.Node :=
  let count := max 1 ((src.length + 1023) / 1024)
  (Array.range count).map fun i =>
    Blake3.chunkNode key mode (ByteArray.extract ⟨src.toArray⟩ (1024 * i) (1024 * (i + 1))) (baseCtr + i)

theorem allChunksAt_zero (key : Vector UInt32 8) (mode : UInt32) (src : List UInt8) :
    allChunksAt key mode 0 src = allChunks key mode src := by
  simp [allChunksAt, allChunks]

/-- The 26 `UInt32` words encoding a `Blake3.Node` (`[h[0..8], m[0..16], len, flags]`). -/
def nodeWords (nd : Blake3.Node) : List UInt32 :=
  nd.h.toList ++ nd.m.toList ++ [nd.len, nd.flags]

theorem nodeWords_length (nd : Blake3.Node) : (nodeWords nd).length = 26 := by
  simp [nodeWords]

/-- Reconstruct a `Blake3.Node` from a 26-word list equal to `nodeWords nd` and obtain exact
    equality with `nd.output outLen` for any output byte length `outLen`. -/
theorem blake3_output_of_nodeWords (nd : Blake3.Node) (w : List UInt32) (hw : w = nodeWords nd)
    (outLen : Nat) :
    let h : Vector UInt32 8 := ⟨(w.take 8).toArray, by rw [hw]; simp [nodeWords]⟩
    let m : Vector UInt32 16 := ⟨((w.drop 8).take 16).toArray, by rw [hw]; simp [nodeWords]⟩
    Blake3.output ⟨h, m, 0, w[24]!, w[25]!⟩ outLen = Blake3.output nd outLen := by
  subst hw
  have hh : (⟨((nodeWords nd).take 8).toArray, by simp [nodeWords]⟩ : Vector UInt32 8) = nd.h := by
    ext i hi
    simp only [nodeWords, List.append_assoc, List.take_left' (show nd.h.toList.length = 8 by simp)]
    simp [Vector.getElem_toList]
  have hm : (⟨(((nodeWords nd).drop 8).take 16).toArray, by simp [nodeWords]⟩ : Vector UInt32 16) = nd.m := by
    ext i hi
    simp only [nodeWords, List.append_assoc, List.drop_left' (show nd.h.toList.length = 8 by simp),
      List.take_left' (show nd.m.toList.length = 16 by simp)]
    simp [Vector.getElem_toList]
  have h24 : (nodeWords nd)[24]! = nd.len := by
    have h1 : (nd.h.toList ++ nd.m.toList).length = 24 := by simp
    rw [getElem!_pos _ _ (by simp [nodeWords])]
    unfold nodeWords
    rw [List.getElem_append_right (by omega)]
    simp [h1]
  have h25 : (nodeWords nd)[25]! = nd.flags := by
    have h1 : (nd.h.toList ++ nd.m.toList).length = 24 := by simp
    rw [getElem!_pos _ _ (by simp [nodeWords])]
    unfold nodeWords
    rw [List.getElem_append_right (by omega)]
    simp [h1]
  dsimp only
  rw [hh, hm, h24, h25]
  rfl

theorem treeGo_one_at (key : Vector UInt32 8) (mode : UInt32) (baseCtr : Nat) (src : List UInt8) (c : Nat)
    (hc : 1024 * c + 1024 ≤ src.length) :
    Blake3.tree.go key mode (allChunksAt key mode baseCtr src) c 1 =
      Blake3.chunkNode key mode ⟨((src.drop (1024 * c)).take 1024).toArray⟩ (baseCtr + c) := by
  rw [Blake3.tree.go, dite_eq_left (Nat.le_refl 1)]
  have hlt : c < (allChunksAt key mode baseCtr src).size := by
    simp only [allChunksAt, Array.size_map, Array.size_range]; omega
  rw [getElem!_pos (allChunksAt key mode baseCtr src) c hlt]
  simp only [allChunksAt, Array.getElem_map, Array.getElem_range]
  rw [extract_eq_drop_take, show 1024 * (c + 1) - 1024 * c = 1024 by omega]

theorem leaf_treeGo_at (key : Vector UInt32 8) (mode : UInt32) (baseCtr : Nat) (src : List UInt8)
    (c n : Nat) (hn : n ≤ 1024) (hfit : 1024 * c + n ≤ src.length)
    (hwhole : (n % 1024 = 0 ∧ 0 < n) ∨ 1024 * c + n = src.length) (hpos : 0 < n ∨ c = 0) :
    Blake3.chunkNode key mode ⟨((src.drop (1024 * c)).take n).toArray⟩ (baseCtr + c) =
      Blake3.tree.go key mode (allChunksAt key mode baseCtr src) c (max 1 ((n + 1023) / 1024)) := by
  have hm1 : max 1 ((n + 1023) / 1024) = 1 := by omega
  rw [hm1, Blake3.tree.go, dite_eq_left (Nat.le_refl 1)]
  have hlt : c < (allChunksAt key mode baseCtr src).size := by
    simp only [allChunksAt, Array.size_map, Array.size_range]
    rcases hpos with hp | rfl <;> omega
  rw [getElem!_pos (allChunksAt key mode baseCtr src) c hlt]
  simp only [allChunksAt, Array.getElem_map, Array.getElem_range]
  rw [extract_eq_drop_take, show 1024 * (c + 1) - 1024 * c = 1024 by omega]
  have htake : (src.drop (1024 * c)).take n = (src.drop (1024 * c)).take 1024 := by
    rcases hwhole with ⟨hmod, hgt⟩ | hend
    · have : n = 1024 := by omega
      rw [this]
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  rw [htake]

theorem chunksW_eq_treeGo_at (key : Vector UInt32 8) (flags : UInt8) (baseCtr : Nat) (src : List UInt8)
    (c w : Nat) (hfit : 1024 * c + 1024 * w ≤ src.length) :
    ((List.range (8 * w)).map fun k =>
      (chunkSpec key ((((src.drop (1024 * c)).take (1024 * w)).drop (1024 * (k / 8))).take 1024)
        ((baseCtr + c).toUInt64 + UInt64.ofNat (k / 8)) flags)[k % 8]!) =
    flatCVs w fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) (c + j) 1).cv := by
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
  have hctr : (baseCtr + c).toUInt64 + UInt64.ofNat (k / 8) = (baseCtr + (c + k / 8)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, Nat.toUInt64, Nat.add_assoc]
  dsimp only
  rw [hslice, hctr, chunkSpec_eq_chunkNode_cv key _ (by simp; omega),
      treeGo_one_at key flags.toUInt32 baseCtr src (c + k / 8) (by omega)]

private theorem has_ctr_add_div1024 {defs : List Definition} {E0 : Env} {baseCtr c : Nat}
    (hP2 : Has defs E0 (.param 2) (.int (1024 * c : Nat)))
    (hP5 : Has defs E0 (.param 5) (.int baseCtr)) :
    Has defs E0 (.op .mod (.op .add (.param 5) (.op .div (.param 2) (.num 1024))) (.op .pow (.num 2) (.num 64)))
      (.int (baseCtr + c).toUInt64.toNat) := by
  have hd : Has defs E0 (.op .div (.param 2) (.num 1024)) (.int c) := by
    refine hP2.op (Has.num 1024) ?_
    simp only [Op.apply, show (0 : Int) < (1024 : Nat) by decide, ite_true, fdiv_nat]
    rw [Nat.mul_div_cancel_left c (by decide)]
  have hsum : Has defs E0 (.op .add (.param 5) (.op .div (.param 2) (.num 1024))) (.int (baseCtr + c : Nat)) :=
    hP5.op hd (by simp only [Op.apply]; norm_cast)
  have hpow : Has defs E0 (.op .pow (.num 2) (.num 64)) (.int (2 ^ 64 : Nat)) :=
    (Has.num 2).op (Has.num 64) (by simp [Op.apply])
  refine hsum.op hpow ?_
  have hu : (UInt64.ofNat (baseCtr + c)).toNat = (baseCtr + c) % 2 ^ 64 := by simp
  simp only [Op.apply, show (0 : Int) < (2 ^ 64 : Nat) by decide, ite_true, fmod_nat, Nat.toUInt64, hu]

def treeAtCtrAvx512Def (kChunk kParent kSub4 kSub16 kSub32 kTree : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .int, .unsigned 8, .unsigned 1]
  requires := []
  body :=
    let ctr := Expr.op .mod (.op .add (.param 5) (.op .div (.param 2) (.num 1024))) (.op .pow (.num 2) (.num 64))
    let half := Expr.op .div (.param 4) (.num 2)
    let cut := Expr.op .add half (.num 1)
    .ite (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0)))
      (.use kChunk (exprCons [.param 0, .param 1, .param 2, .param 3, ctr, .param 6, .num 0]))
      (.ite (.op .eq (.param 3) (.num 32768))
        (.use kSub32 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 32768))), ctr, .param 6, .num 0]))
        (.ite (.op .eq (.param 3) (.num 16384))
          (.use kSub16 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 16384))), ctr, .param 6, .num 0]))
          (.ite (.op .eq (.param 3) (.num 4096))
            (.use kSub4 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 4096))), ctr, .param 6, .num 0]))
            (.ite (.op .le (.param 3) cut)
              (.use kTree (exprCons [.param 0, .param 1, .param 2, .param 3, half, .param 5, .param 6]))
              (.use kParent (exprCons [
                .param 0,
                .use kTree (exprCons [.param 0, .param 1, .param 2, cut, half, .param 5, .param 6]),
                .use kTree (exprCons [.param 0, .param 1, .op .add (.op .add (.param 2) half) (.num 1), .op .sub (.param 3) cut, half, .param 5, .param 6]),
                .param 6, .num 0]))))))

def treeAtCtrArm64Def (kChunk kParent kSub4 kSub8 kTree : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .int, .unsigned 8, .unsigned 1]
  requires := []
  body :=
    let ctr := Expr.op .mod (.op .add (.param 5) (.op .div (.param 2) (.num 1024))) (.op .pow (.num 2) (.num 64))
    let half := Expr.op .div (.param 4) (.num 2)
    let cut := Expr.op .add half (.num 1)
    .ite (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0)))
      (.use kChunk (exprCons [.param 0, .param 1, .param 2, .param 3, ctr, .param 6, .num 0]))
      (.ite (.op .eq (.param 3) (.num 8192))
        (.use kSub8 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 8192))), ctr, .param 6, .num 0]))
        (.ite (.op .eq (.param 3) (.num 4096))
          (.use kSub4 (exprCons [.param 0, .index (.param 1) (.op .range (.param 2) (.op .add (.param 2) (.num 4096))), ctr, .param 6, .num 0]))
          (.ite (.op .le (.param 3) cut)
            (.use kTree (exprCons [.param 0, .param 1, .param 2, .param 3, half, .param 5, .param 6]))
            (.use kParent (exprCons [
              .param 0,
              .use kTree (exprCons [.param 0, .param 1, .param 2, cut, half, .param 5, .param 6]),
              .use kTree (exprCons [.param 0, .param 1, .op .add (.op .add (.param 2) half) (.num 1), .op .sub (.param 3) cut, half, .param 5, .param 6]),
              .param 6, .num 0])))))

def rootParentDef : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 8) (.unsigned 4),
             .list (some 8) (.unsigned 4), .unsigned 1]
  requires := []
  body := exprList (
    ((List.range 8).map fun i => .index (.param 0) (.num i)) ++
    ((List.range 8).map fun i => .index (.param 1) (.num i)) ++
    ((List.range 8).map fun i => .index (.param 2) (.num i)) ++
    [.op .mod (.num 64) (.op .pow (.num 2) (.num 32)),
     .op .mod (.op .bitor (.param 3) (.num 4)) (.op .pow (.num 2) (.num 32))])

def rootChunkWordsDef : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 16) (.unsigned 4),
             .unsigned 1, .unsigned 1]
  requires := []
  body := exprList (
    ((List.range 8).map fun i => .index (.param 0) (.num i)) ++
    ((List.range 16).map fun i => .index (.param 1) (.num i)) ++
    [.op .mod (.param 2) (.op .pow (.num 2) (.num 32)),
     .op .mod (.param 3) (.op .pow (.num 2) (.num 32))])

def rootChunkBlkDef (kRcw kLe32 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 64) (.unsigned 1),
             .unsigned 1, .unsigned 1]
  requires := []
  body := .use kRcw (exprCons [
    .param 0,
    exprList ((List.range 16).map fun i => .use kLe32 (exprCons [.param 1, .num i])),
    .param 2, .param 3])

def rootChunkCtrDef (kRcw kRcb kPadWs kChain : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .unsigned 8, .unsigned 1]
  requires := []
  body :=
    let k := Expr.op .div (.op .sub (.param 2) (.num 1)) (.num 64)
    let k64 := Expr.op .mul (.num 64) k
    let rem := Expr.op .sub (.param 2) k64
    let ch := Expr.use kChain (exprCons [
      .param 0, .param 1, .num 0, k, .param 3, .op .bitor (.param 4) (.num 1), .param 4])
    .ite (.op .eq (.param 2) (.num 64))
      (.use kRcb (exprCons [
        .param 0,
        .index (.param 1) (.op .range (.num 0) (.num 64)),
        .num 64, .op .bitor (.param 4) (.num 3)]))
      (.ite (.op .lt (.param 2) (.num 64))
        (.use kRcw (exprCons [
          .param 0,
          .use kPadWs (exprCons [.param 1, .num 0, .param 2]),
          .op .mod (.param 2) (.num 256),
          .op .bitor (.param 4) (.num 3)]))
        (.ite (.op .eq (.op .mod (.param 2) (.num 64)) (.num 0))
          (.use kRcb (exprCons [
            ch,
            .index (.param 1) (.op .range k64 (.op .add k64 (.num 64))),
            .num 64, .op .bitor (.param 4) (.num 2)]))
          (.use kRcw (exprCons [
            ch,
            .use kPadWs (exprCons [.param 1, k64, rem]),
            .op .mod rem (.num 256),
            .op .bitor (.param 4) (.num 2)]))))

def reduce4RootDef (kRp kParent : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 32) (.unsigned 4), .unsigned 1]
  requires := []
  body :=
    let sl (off : Nat) : Expr := exprList ((List.range 8).map fun i => .index (.param 1) (.num (off + i)))
    .use kRp (exprCons [
      .param 0,
      .use kParent (exprCons [.param 0, sl 0, sl 8, .param 2, .num 0]),
      .use kParent (exprCons [.param 0, sl 16, sl 24, .param 2, .num 0]),
      .param 2])

def sub4RootCtrDef (kRed4R kO4 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 4096) (.unsigned 1), .unsigned 8, .unsigned 1]
  requires := []
  body := .use kRed4R (exprCons [.param 0, .use kO4 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3])

def sub8RootCtrDef (kRed4R kP4 kO8 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 8192) (.unsigned 1), .unsigned 8, .unsigned 1]
  requires := []
  body := .use kRed4R (exprCons [
    .param 0,
    .use kP4 (exprCons [.param 0, .use kO8 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3]),
    .param 3])

def sub16RootCtrDef (kRed4R kP4 kP8 kO16 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 16384) (.unsigned 1), .unsigned 8, .unsigned 1]
  requires := []
  body := .use kRed4R (exprCons [
    .param 0,
    .use kP4 (exprCons [
      .param 0,
      .use kP8 (exprCons [.param 0, .use kO16 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3]),
      .param 3]),
    .param 3])

def sub32RootCtrDef (kRed4R kP4 kP8 kP16 kO32 : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 32768) (.unsigned 1), .unsigned 8, .unsigned 1]
  requires := []
  body := .use kRed4R (exprCons [
    .param 0,
    .use kP4 (exprCons [
      .param 0,
      .use kP8 (exprCons [
        .param 0,
        .use kP16 (exprCons [.param 0, .use kO32 (exprCons [.param 0, .param 1, .param 2, .param 3]), .param 3]),
        .param 3]),
      .param 3]),
    .param 3])

def rootAtCtrAvx512Def (kRChunk kRp kSub4R kSub16R kSub32R kTree kRoot : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .unsigned 8, .unsigned 1]
  requires := []
  body :=
    let half := Expr.op .div (.param 3) (.num 2)
    let cut := Expr.op .add half (.num 1)
    .ite (.op .or (.op .le (.param 2) (.num 1024)) (.op .eq (.param 3) (.num 0)))
      (.use kRChunk (exprCons [.param 0, .param 1, .param 2, .param 4, .param 5]))
      (.ite (.op .eq (.param 2) (.num 32768))
        (.use kSub32R (exprCons [.param 0, .index (.param 1) (.op .range (.num 0) (.num 32768)), .param 4, .param 5]))
        (.ite (.op .eq (.param 2) (.num 16384))
          (.use kSub16R (exprCons [.param 0, .index (.param 1) (.op .range (.num 0) (.num 16384)), .param 4, .param 5]))
          (.ite (.op .eq (.param 2) (.num 4096))
            (.use kSub4R (exprCons [.param 0, .index (.param 1) (.op .range (.num 0) (.num 4096)), .param 4, .param 5]))
            (.ite (.op .le (.param 2) cut)
              (.use kRoot (exprCons [.param 0, .param 1, .param 2, half, .param 4, .param 5]))
              (.use kRp (exprCons [
                .param 0,
                .use kTree (exprCons [.param 0, .param 1, .num 0, cut, half, .param 4, .param 5]),
                .use kTree (exprCons [.param 0, .param 1, cut, .op .sub (.param 2) cut, half, .param 4, .param 5]),
                .param 5]))))))

def rootAtCtrArm64Def (kRChunk kRp kSub4R kSub8R kTree kRoot : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list none (.unsigned 1), .int, .int, .unsigned 8, .unsigned 1]
  requires := []
  body :=
    let half := Expr.op .div (.param 3) (.num 2)
    let cut := Expr.op .add half (.num 1)
    .ite (.op .or (.op .le (.param 2) (.num 1024)) (.op .eq (.param 3) (.num 0)))
      (.use kRChunk (exprCons [.param 0, .param 1, .param 2, .param 4, .param 5]))
      (.ite (.op .eq (.param 2) (.num 8192))
        (.use kSub8R (exprCons [.param 0, .index (.param 1) (.op .range (.num 0) (.num 8192)), .param 4, .param 5]))
        (.ite (.op .eq (.param 2) (.num 4096))
          (.use kSub4R (exprCons [.param 0, .index (.param 1) (.op .range (.num 0) (.num 4096)), .param 4, .param 5]))
          (.ite (.op .le (.param 2) cut)
            (.use kRoot (exprCons [.param 0, .param 1, .param 2, half, .param 4, .param 5]))
            (.use kRp (exprCons [
              .param 0,
              .use kTree (exprCons [.param 0, .param 1, .num 0, cut, half, .param 4, .param 5]),
              .use kTree (exprCons [.param 0, .param 1, cut, .op .sub (.param 2) cut, half, .param 4, .param 5]),
              .param 5])))))

def blake3SubtreeProc (needs : List String) (kTree kTop : Nat) : Procedure where
  takes := [.list none (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 8, .unsigned 1, .list (some 8) (.unsigned 4)]
  requires := [.op .lt (.len (.param 0)) (.num 4611686018427387904),
               .op .lt (.param 2) (.num 13835058055282163712)]
  mayChange := [4]
  mayReveal := [Expr.len (.param 0), Expr.param 2, Expr.param 3]
  stack := stackExpr 24576
  needs := needs
  ensures := [.op .eq (.param 4) (.use kTree (exprCons [
    .param 1, .param 0, .num 0, .len (.param 0),
    .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3]))]

def blake3RootCtrProc (needs : List String) (kRoot kTop : Nat) : Procedure where
  takes := [.list none (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 8, .unsigned 1, .list (some 26) (.unsigned 4)]
  requires := [.op .lt (.len (.param 0)) (.num 4611686018427387904),
               .op .lt (.param 2) (.num 13835058055282163712)]
  mayChange := [4]
  mayReveal := [Expr.len (.param 0), Expr.param 2, Expr.param 3]
  stack := stackExpr 24576
  needs := needs
  ensures := [.op .eq (.param 4) (.use kRoot (exprCons [
    .param 1, .param 0, .len (.param 0),
    .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3]))]

theorem sub4At_has {defs : List Definition} {E : Env}
    {kRotr kG kRound kPerm kCw kParent kRed4 kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRed4 : defs[kRed4]? = some (reduce4Def kParent))
    (hSub : defs[kSub]? = some (sub4Def kRed4 kOut))
    (hOutOk : ∀ {E0 : Env} (key : Vector UInt32 8) (src4 : List UInt8), src4.length = 4096 →
      ∀ (ctr : UInt64) (flags : UInt8) {eK eS eC eF : Expr},
      Has defs E0 eK (valVec key) → Has defs E0 eS (valBytes src4) →
      Has defs E0 eC (.int ctr.toNat) → Has defs E0 eF (valU8 flags) →
      Has defs E0 (.use kOut (exprCons [eK, eS, eC, eF]))
        (valWords ((List.range 32).map fun k =>
          (chunkSpec key ((src4.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flags)[k % 8]!)))
    (key : Vector UInt32 8) (baseCtr : Nat) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 4096 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 4096)))
    (hCtr : Has defs E eCtr (.int (baseCtr + c).toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) c 4) root)) := by
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub4Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 (baseCtr + c).toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 4096), .int (baseCtr + c).toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc4 := hOutOk key ((src.drop (1024 * c)).take 4096) (by simp; omega) (baseCtr + c).toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_at key flags baseCtr src c 4 (by omega)] at hc4
    have hc4' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) (c + 1 * j) 1).cv)) := by
      simpa using hc4
    dsimp only [sub4Def]
    simpa [E0] using reduce4_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hc4' (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub8At_has {defs : List Definition} {E : Env}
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
    (key : Vector UInt32 8) (baseCtr : Nat) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 8192 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 8192)))
    (hCtr : Has defs E eCtr (.int (baseCtr + c).toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) c 8) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub8Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 (baseCtr + c).toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 8192), .int (baseCtr + c).toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc8 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 8192) (by simp; omega) (baseCtr + c).toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_at key flags baseCtr src c 8 (by omega)] at hc8
    have hc8' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 4) fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) (c + 1 * j) 1).cv)) := by
      simpa using hc8
    have hp4 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags (Has.param (E := E0) (k := 0) rfl) hc8' (Has.param (E := E0) (k := 3) rfl)
    dsimp only [sub8Def]
    simpa [E0] using reduce4_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hp4 (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub16At_has {defs : List Definition} {E : Env}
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
    (key : Vector UInt32 8) (baseCtr : Nat) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 16384 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 16384)))
    (hCtr : Has defs E eCtr (.int (baseCtr + c).toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) c 16) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub16Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 (baseCtr + c).toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 16384), .int (baseCtr + c).toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc16 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 16384) (by simp; omega) (baseCtr + c).toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_at key flags baseCtr src c 16 (by omega)] at hc16
    have hc16' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 8) fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) (c + 1 * j) 1).cv)) := by
      simpa using hc16
    have hp8 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP8
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags (Has.param (E := E0) (k := 0) rfl) hc16' (Has.param (E := E0) (k := 3) rfl)
    have hp4 := parents_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags (Has.param (E := E0) (k := 0) rfl) hp8 (Has.param (E := E0) (k := 3) rfl)
    dsimp only [sub16Def]
    simpa [E0] using reduce4_treeGo (m := 4) ⟨2, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hp4 (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem sub32At_has {defs : List Definition} {E : Env}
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
    (key : Vector UInt32 8) (baseCtr : Nat) (src : List UInt8) (c : Nat) (hfit : 1024 * c + 32768 ≤ src.length)
    (flags root : UInt8) {eKey eSrc eCtr eFlg eRoot : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hSrc : Has defs E eSrc (valBytes ((src.drop (1024 * c)).take 32768)))
    (hCtr : Has defs E eCtr (.int (baseCtr + c).toUInt64.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) (hRoot : Has defs E eRoot (valU8 root)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg, eRoot]))
      (valVec (nodeCv (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) c 32) root)) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons (hRoot.cons Has.nil))))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub32Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 (baseCtr + c).toUInt64
    · exact has_u8 flags
    · exact has_u8 root
  · let E0 : Env := { params := [valVec key, valBytes ((src.drop (1024 * c)).take 32768), .int (baseCtr + c).toUInt64.toNat, valU8 flags, valU8 root], names := [] }
    have hc32 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      ((src.drop (1024 * c)).take 32768) (by simp; omega) (baseCtr + c).toUInt64 flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    rw [chunksW_eq_treeGo_at key flags baseCtr src c 32 (by omega)] at hc32
    have hc32' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 16) fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr src) (c + 1 * j) 1).cv)) := by
      simpa using hc32
    have hp16 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP16
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags (Has.param (E := E0) (k := 0) rfl) hc32' (Has.param (E := E0) (k := 3) rfl)
    have hp8 := parents_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hP8
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags (Has.param (E := E0) (k := 0) rfl) hp16 (Has.param (E := E0) (k := 3) rfl)
    have hp4 := parents_treeGo (m := 4) ⟨2, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags (Has.param (E := E0) (k := 0) rfl) hp8 (Has.param (E := E0) (k := 3) rfl)
    dsimp only [sub32Def]
    simpa [E0] using reduce4_treeGo (m := 8) ⟨3, rfl⟩ hRotr hG hRound hPerm hCw hParent hRed4
      key (allChunksAt key flags.toUInt32 baseCtr src) c flags root
      (Has.param (E := E0) (k := 0) rfl) hp4 (Has.param (E := E0) (k := 3) rfl) (Has.param (E := E0) (k := 4) rfl)

theorem treeAtCtrAvx512_has {defs : List Definition}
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
    (hTree : defs[kTree]? = some (treeAtCtrAvx512Def kChunk kParent kSub4 kSub16 kSub32 kTree))
    (key : Vector UInt32 8) (src : List UInt8) (baseCtr : UInt64) (flags : UInt8) :
    ∀ (limit : Nat), (limit = 0 ∨ ∃ k, limit = 1024 * 2 ^ k - 1) →
      ∀ c n,
        (limit = 0 → n ≤ 1024) → (limit ≠ 0 → n ≤ limit + 1) →
        1024 * c + n ≤ src.length →
        ((n % 1024 = 0 ∧ 0 < n) ∨ 1024 * c + n = src.length) →
        (0 < n ∨ c = 0) →
        ∀ {E : Env} {eKey eSrc ePos en eLim eCtr eFlg : Expr},
          Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
          Has defs E ePos (.int (1024 * c : Nat)) → Has defs E en (.int n) →
          Has defs E eLim (.int limit) → Has defs E eCtr (.int baseCtr.toNat) →
          Has defs E eFlg (valU8 flags) →
          Has defs E (.use kTree (exprCons [eKey, eSrc, ePos, en, eLim, eCtr, eFlg]))
            (valVec (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) c
              (max 1 ((n + 1023) / 1024))).cv) := by
  intro limit
  induction limit using Nat.strongRecOn with
  | ind limit ih =>
    intro hPow c n h0 hnz hfit hwhole hpos E eKey eSrc ePos en eLim eCtr eFlg hKey hSrc hPos hN hLim hCtr hFlg
    have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
    have hargs := hKey.cons (hSrc.cons (hPos.cons (hN.cons (hLim.cons (hCtr.cons (hFlg.cons Has.nil))))))
    refine Has.use hTree hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [treeAtCtrAvx512Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u64 baseCtr
      · exact has_u8 flags
    · let E0 : Env := { params := [valVec key, valBytes src, .int (1024 * c : Nat), .int n, .int limit, .int baseCtr.toNat, valU8 flags], names := [] }
      dsimp only [treeAtCtrAvx512Def]
      have hctrE := has_ctr_add_div1024 (defs := defs) (E0 := E0) (baseCtr := baseCtr.toNat) (c := c)
        (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 5) rfl)
      by_cases hbase : n ≤ 1024 ∨ limit = 0
      · have hle1024 : n ≤ 1024 := by rcases hbase with h | h; exact h; exact h0 h
        have hcond : Has defs E0 (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0))) (.bool true) := by
          have ha : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool (decide ((n : Int) ≤ 1024))) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp [Op.apply])
          have hb : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool (decide ((limit : Int) = 0))) :=
            (Has.param (E := E0) (k := 4) rfl).op (Has.num 0) (by simp [Op.apply])
          have htr : (decide ((n : Int) ≤ 1024) || decide ((limit : Int) = 0)) = true := by
            rcases hbase with h | h
            · simp [show (n : Int) ≤ 1024 by omega]
            · simp [h]
          rw [← htr]; exact has_or ha hb
        refine Has.ite hcond ?_
        have hch := chunkCv_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk
          key src (1024 * c) n (baseCtr.toNat + c) hle1024 hfit flags 0
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
          hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
        rw [nodeCv_zero, leaf_treeGo_at key flags.toUInt32 baseCtr.toNat src c n hle1024 hfit hwhole hpos] at hch
        simpa [E0] using hch
      · have hgt1024 : 1024 < n := by omega
        have hlimNz : limit ≠ 0 := by intro h; exact hbase (Or.inr h)
        have hle : n ≤ limit + 1 := hnz hlimNz
        have hcond : Has defs E0 (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0))) (.bool false) := by
          have ha : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
          have hb : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool false) :=
            (Has.param (E := E0) (k := 4) rfl).op (Has.num 0)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          exact has_or ha hb
        refine Has.ite hcond ?_
        by_cases h32 : n = 32768
        · have hc32 : Has defs E0 (.op .eq (.param 3) (.num 32768)) (.bool true) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 32768) (by simp only [Op.apply, h32]; rfl)
          refine Has.ite hc32 ?_
          have hsl := has_slice_fixed (defs := defs) (w := 32768) (by omega)
            (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
          have hs := sub32At_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hP8 hP16 hRed4
            hB32 hS32 hC32 hO32 hSub32 key baseCtr.toNat src c (by omega) flags 0
            (Has.param (E := E0) (k := 0) rfl) hsl hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
          have hcnt : max 1 ((n + 1023) / 1024) = 32 := by omega
          rw [nodeCv_zero] at hs; rw [hcnt]; simpa [E0] using hs
        · have hc32 : Has defs E0 (.op .eq (.param 3) (.num 32768)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 32768)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          refine Has.ite hc32 ?_
          by_cases h16 : n = 16384
          · have hc16 : Has defs E0 (.op .eq (.param 3) (.num 16384)) (.bool true) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 16384) (by simp only [Op.apply, h16]; rfl)
            refine Has.ite hc16 ?_
            have hsl := has_slice_fixed (defs := defs) (w := 16384) (by omega)
              (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
            have hs := sub16At_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hP8 hRed4
              hB16 hS16 hC16 hO16 hSub16 key baseCtr.toNat src c (by omega) flags 0
              (Has.param (E := E0) (k := 0) rfl) hsl hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
            have hcnt : max 1 ((n + 1023) / 1024) = 16 := by omega
            rw [nodeCv_zero] at hs; rw [hcnt]; simpa [E0] using hs
          · have hc16 : Has defs E0 (.op .eq (.param 3) (.num 16384)) (.bool false) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 16384)
                (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
            refine Has.ite hc16 ?_
            by_cases h4 : n = 4096
            · have hc4 : Has defs E0 (.op .eq (.param 3) (.num 4096)) (.bool true) :=
                (Has.param (E := E0) (k := 3) rfl).op (Has.num 4096) (by simp only [Op.apply, h4]; rfl)
              refine Has.ite hc4 ?_
              have hsl := has_slice_fixed (defs := defs) (w := 4096) (by omega)
                (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
              have hs := sub4At_has hRotr hG hRound hPerm hCw hParent hRed4 hSub4
                (fun k s4 hs4 ctr fl eK eS eC eF hK hS hC hF =>
                  chunks4hOut_has_ok hCvOk hB4 hS4 hC4 hO4 k s4 hs4 ctr fl hK hS hC hF)
                key baseCtr.toNat src c (by omega) flags 0
                (Has.param (E := E0) (k := 0) rfl) hsl hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
              have hcnt : max 1 ((n + 1023) / 1024) = 4 := by omega
              rw [nodeCv_zero] at hs; rw [hcnt]; simpa [E0] using hs
            · have hc4 : Has defs E0 (.op .eq (.param 3) (.num 4096)) (.bool false) :=
                (Has.param (E := E0) (k := 3) rfl).op (Has.num 4096)
                  (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
              refine Has.ite hc4 ?_
              rcases hPow with hlim0 | ⟨k, hk⟩
              · exact absurd hlim0 hlimNz
              have hkPos : 1 ≤ k := by
                cases k with
                | zero => simp at hk; omega
                | succ k' => omega
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              have hhalf : limit / 2 = 1024 * 2 ^ k' - 1 := by rw [Nat.pow_succ] at hk; have := Nat.two_pow_pos k'; omega
              have hcut : limit / 2 + 1 = 1024 * 2 ^ k' := by have := Nat.two_pow_pos k'; omega
              have hhalfLt : limit / 2 < limit := by have := Nat.two_pow_pos k'; omega
              have hhalfPow : limit / 2 = 0 ∨ ∃ j, limit / 2 = 1024 * 2 ^ j - 1 := Or.inr ⟨k', hhalf⟩
              have hhalfE : Has defs E0 (.op .div (.param 4) (.num 2)) (.int (limit / 2 : Nat)) :=
                (Has.param (E := E0) (k := 4) rfl).op (Has.num 2)
                  (by simp only [Op.apply, show (0 : Int) < (2 : Nat) by decide, ite_true, fdiv_nat])
              have hcutE : Has defs E0 (.op .add (.op .div (.param 4) (.num 2)) (.num 1)) (.int (limit / 2 + 1 : Nat)) :=
                hhalfE.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
              by_cases hleCut : n ≤ limit / 2 + 1
              · have hc5 : Has defs E0 (.op .le (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1))) (.bool true) :=
                  (Has.param (E := E0) (k := 3) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
                refine Has.ite hc5 ?_
                exact ih (limit / 2) hhalfLt hhalfPow c n (by have := Nat.two_pow_pos k'; omega) (fun _ => hleCut)
                  hfit hwhole hpos
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
                  hhalfE (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
              · have hc5 : Has defs E0 (.op .le (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1))) (.bool false) :=
                  (Has.param (E := E0) (k := 3) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
                refine Has.ite hc5 ?_
                have hgtCut : 1024 * 2 ^ k' < n := by omega
                have hleHi : n ≤ 1024 * 2 ^ (k' + 1) := by have := Nat.two_pow_pos (k' + 1); omega
                have hlc := leftCount_between k' n hgtCut hleHi
                have hgt1 : ¬ (max 1 ((n + 1023) / 1024) ≤ 1) := by omega
                have hposR : Has defs E0 (.op .add (.op .add (.param 2) (.op .div (.param 4) (.num 2))) (.num 1))
                    (.int (1024 * (c + 2 ^ k') : Nat)) := by
                  have h1 : Has defs E0 (.op .add (.param 2) (.op .div (.param 4) (.num 2))) (.int (1024 * c + limit / 2 : Nat)) :=
                    (Has.param (E := E0) (k := 2) rfl).op hhalfE (by simp only [Op.apply]; norm_cast)
                  refine h1.op (Has.num 1) ?_
                  simp only [Op.apply]; congr 2; omega
                have hsubE : Has defs E0 (.op .sub (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1)))
                    (.int (n - (limit / 2 + 1) : Nat)) :=
                  (Has.param (E := E0) (k := 3) rfl).op hcutE (by simp only [Op.apply]; congr 2; omega)
                have hL := ih (limit / 2) hhalfLt hhalfPow c (limit / 2 + 1)
                  (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                  (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  (Has.param (E := E0) (k := 2) rfl) hcutE hhalfE
                  (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
                have hRwhole : ((n - (limit / 2 + 1)) % 1024 = 0 ∧ 0 < n - (limit / 2 + 1)) ∨
                    1024 * (c + 2 ^ k') + (n - (limit / 2 + 1)) = src.length := by
                  rcases hwhole with ⟨hmod, _⟩ | hend
                  · exact Or.inl ⟨by omega, by omega⟩
                  · exact Or.inr (by omega)
                have hR := ih (limit / 2) hhalfLt hhalfPow (c + 2 ^ k') (n - (limit / 2 + 1))
                  (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                  hRwhole (Or.inl (by omega))
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  hposR hsubE hhalfE (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
                have hLcnt : max 1 ((limit / 2 + 1 + 1023) / 1024) = 2 ^ k' := by
                  have := Nat.two_pow_pos k'; omega
                have hRcnt : max 1 ((n - (limit / 2 + 1) + 1023) / 1024) =
                    max 1 ((n + 1023) / 1024) - 2 ^ k' := by
                  have := Nat.two_pow_pos k'; omega
                rw [hLcnt] at hL; rw [hRcnt] at hR
                have hp := parentCv_has hRotr hG hRound hPerm hCw hParent key _ _ flags 0
                  (Has.param (E := E0) (k := 0) rfl) hL hR (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
                rw [nodeCv_zero] at hp
                have hgoEq : Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) c
                    (max 1 ((n + 1023) / 1024)) =
                    Blake3.parentNode key flags.toUInt32
                      (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) c (2 ^ k')).cv
                      (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (c + 2 ^ k')
                        (max 1 ((n + 1023) / 1024) - 2 ^ k')).cv := by
                  rw [Blake3.tree.go, dite_eq_right hgt1]; simp only [hlc]
                rw [hgoEq]; simpa [E0] using hp

theorem treeAtCtrArm64_has {defs : List Definition}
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
    (hTree : defs[kTree]? = some (treeAtCtrArm64Def kChunk kParent kSub4 kSub8 kTree))
    (key : Vector UInt32 8) (src : List UInt8) (baseCtr : UInt64) (flags : UInt8) :
    ∀ (limit : Nat), (limit = 0 ∨ ∃ k, limit = 1024 * 2 ^ k - 1) →
      ∀ c n,
        (limit = 0 → n ≤ 1024) → (limit ≠ 0 → n ≤ limit + 1) →
        1024 * c + n ≤ src.length →
        ((n % 1024 = 0 ∧ 0 < n) ∨ 1024 * c + n = src.length) →
        (0 < n ∨ c = 0) →
        ∀ {E : Env} {eKey eSrc ePos en eLim eCtr eFlg : Expr},
          Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
          Has defs E ePos (.int (1024 * c : Nat)) → Has defs E en (.int n) →
          Has defs E eLim (.int limit) → Has defs E eCtr (.int baseCtr.toNat) →
          Has defs E eFlg (valU8 flags) →
          Has defs E (.use kTree (exprCons [eKey, eSrc, ePos, en, eLim, eCtr, eFlg]))
            (valVec (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) c
              (max 1 ((n + 1023) / 1024))).cv) := by
  intro limit
  induction limit using Nat.strongRecOn with
  | ind limit ih =>
    intro hPow c n h0 hnz hfit hwhole hpos E eKey eSrc ePos en eLim eCtr eFlg hKey hSrc hPos hN hLim hCtr hFlg
    have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
    have hargs := hKey.cons (hSrc.cons (hPos.cons (hN.cons (hLim.cons (hCtr.cons (hFlg.cons Has.nil))))))
    refine Has.use hTree hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [treeAtCtrArm64Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u64 baseCtr
      · exact has_u8 flags
    · let E0 : Env := { params := [valVec key, valBytes src, .int (1024 * c : Nat), .int n, .int limit, .int baseCtr.toNat, valU8 flags], names := [] }
      dsimp only [treeAtCtrArm64Def]
      have hctrE := has_ctr_add_div1024 (defs := defs) (E0 := E0) (baseCtr := baseCtr.toNat) (c := c)
        (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 5) rfl)
      by_cases hbase : n ≤ 1024 ∨ limit = 0
      · have hle1024 : n ≤ 1024 := by rcases hbase with h | h; exact h; exact h0 h
        have hcond : Has defs E0 (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0))) (.bool true) := by
          have ha : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool (decide ((n : Int) ≤ 1024))) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp [Op.apply])
          have hb : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool (decide ((limit : Int) = 0))) :=
            (Has.param (E := E0) (k := 4) rfl).op (Has.num 0) (by simp [Op.apply])
          have htr : (decide ((n : Int) ≤ 1024) || decide ((limit : Int) = 0)) = true := by
            rcases hbase with h | h
            · simp [show (n : Int) ≤ 1024 by omega]
            · simp [h]
          rw [← htr]; exact has_or ha hb
        refine Has.ite hcond ?_
        have hch := chunkCv_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk
          key src (1024 * c) n (baseCtr.toNat + c) hle1024 hfit flags 0
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
          hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
        rw [nodeCv_zero, leaf_treeGo_at key flags.toUInt32 baseCtr.toNat src c n hle1024 hfit hwhole hpos] at hch
        simpa [E0] using hch
      · have hgt1024 : 1024 < n := by omega
        have hlimNz : limit ≠ 0 := by intro h; exact hbase (Or.inr h)
        have hle : n ≤ limit + 1 := hnz hlimNz
        have hcond : Has defs E0 (.op .or (.op .le (.param 3) (.num 1024)) (.op .eq (.param 4) (.num 0))) (.bool false) := by
          have ha : Has defs E0 (.op .le (.param 3) (.num 1024)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 1024) (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
          have hb : Has defs E0 (.op .eq (.param 4) (.num 0)) (.bool false) :=
            (Has.param (E := E0) (k := 4) rfl).op (Has.num 0)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          exact has_or ha hb
        refine Has.ite hcond ?_
        by_cases h8 : n = 8192
        · have hc8 : Has defs E0 (.op .eq (.param 3) (.num 8192)) (.bool true) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 8192) (by simp only [Op.apply, h8]; rfl)
          refine Has.ite hc8 ?_
          have hsl := has_slice_fixed (defs := defs) (w := 8192) (by omega)
            (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
          have hs := sub8At_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hRed4
            hB8 hS8 hC8 hO8 hSub8 key baseCtr.toNat src c (by omega) flags 0
            (Has.param (E := E0) (k := 0) rfl) hsl hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
          have hcnt : max 1 ((n + 1023) / 1024) = 8 := by omega
          rw [nodeCv_zero] at hs; rw [hcnt]; simpa [E0] using hs
        · have hc8 : Has defs E0 (.op .eq (.param 3) (.num 8192)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 8192)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          refine Has.ite hc8 ?_
          by_cases h4 : n = 4096
          · have hc4 : Has defs E0 (.op .eq (.param 3) (.num 4096)) (.bool true) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 4096) (by simp only [Op.apply, h4]; rfl)
            refine Has.ite hc4 ?_
            have hsl := has_slice_fixed (defs := defs) (w := 4096) (by omega)
              (Has.param (E := E0) (k := 1) rfl) (Has.param (E := E0) (k := 2) rfl)
            have hs := sub4At_has hRotr hG hRound hPerm hCw hParent hRed4 hSub4
              (fun k s4 hs4 ctr fl eK eS eC eF hK hS hC hF =>
                chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hB4) hS4 hC4 hO4 k s4 hs4 ctr fl hK hS hC hF)
              key baseCtr.toNat src c (by omega) flags 0
              (Has.param (E := E0) (k := 0) rfl) hsl hctrE (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
            have hcnt : max 1 ((n + 1023) / 1024) = 4 := by omega
            rw [nodeCv_zero] at hs; rw [hcnt]; simpa [E0] using hs
          · have hc4 : Has defs E0 (.op .eq (.param 3) (.num 4096)) (.bool false) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 4096)
                (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
            refine Has.ite hc4 ?_
            rcases hPow with hlim0 | ⟨k, hk⟩
            · exact absurd hlim0 hlimNz
            have hkPos : 1 ≤ k := by
              cases k with
              | zero => simp at hk; omega
              | succ k' => omega
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hhalf : limit / 2 = 1024 * 2 ^ k' - 1 := by rw [Nat.pow_succ] at hk; have := Nat.two_pow_pos k'; omega
            have hcut : limit / 2 + 1 = 1024 * 2 ^ k' := by have := Nat.two_pow_pos k'; omega
            have hhalfLt : limit / 2 < limit := by have := Nat.two_pow_pos k'; omega
            have hhalfPow : limit / 2 = 0 ∨ ∃ j, limit / 2 = 1024 * 2 ^ j - 1 := Or.inr ⟨k', hhalf⟩
            have hhalfE : Has defs E0 (.op .div (.param 4) (.num 2)) (.int (limit / 2 : Nat)) :=
              (Has.param (E := E0) (k := 4) rfl).op (Has.num 2)
                (by simp only [Op.apply, show (0 : Int) < (2 : Nat) by decide, ite_true, fdiv_nat])
            have hcutE : Has defs E0 (.op .add (.op .div (.param 4) (.num 2)) (.num 1)) (.int (limit / 2 + 1 : Nat)) :=
              hhalfE.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
            by_cases hleCut : n ≤ limit / 2 + 1
            · have hc5 : Has defs E0 (.op .le (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1))) (.bool true) :=
                (Has.param (E := E0) (k := 3) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
              refine Has.ite hc5 ?_
              exact ih (limit / 2) hhalfLt hhalfPow c n (by have := Nat.two_pow_pos k'; omega) (fun _ => hleCut)
                hfit hwhole hpos
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
                hhalfE (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
            · have hc5 : Has defs E0 (.op .le (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1))) (.bool false) :=
                (Has.param (E := E0) (k := 3) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
              refine Has.ite hc5 ?_
              have hgtCut : 1024 * 2 ^ k' < n := by omega
              have hleHi : n ≤ 1024 * 2 ^ (k' + 1) := by have := Nat.two_pow_pos (k' + 1); omega
              have hlc := leftCount_between k' n hgtCut hleHi
              have hgt1 : ¬ (max 1 ((n + 1023) / 1024) ≤ 1) := by omega
              have hposR : Has defs E0 (.op .add (.op .add (.param 2) (.op .div (.param 4) (.num 2))) (.num 1))
                  (.int (1024 * (c + 2 ^ k') : Nat)) := by
                have h1 : Has defs E0 (.op .add (.param 2) (.op .div (.param 4) (.num 2))) (.int (1024 * c + limit / 2 : Nat)) :=
                  (Has.param (E := E0) (k := 2) rfl).op hhalfE (by simp only [Op.apply]; norm_cast)
                refine h1.op (Has.num 1) ?_
                simp only [Op.apply]; congr 2; omega
              have hsubE : Has defs E0 (.op .sub (.param 3) (.op .add (.op .div (.param 4) (.num 2)) (.num 1)))
                  (.int (n - (limit / 2 + 1) : Nat)) :=
                (Has.param (E := E0) (k := 3) rfl).op hcutE (by simp only [Op.apply]; congr 2; omega)
              have hL := ih (limit / 2) hhalfLt hhalfPow c (limit / 2 + 1)
                (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                (Has.param (E := E0) (k := 2) rfl) hcutE hhalfE
                (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
              have hRwhole : ((n - (limit / 2 + 1)) % 1024 = 0 ∧ 0 < n - (limit / 2 + 1)) ∨
                  1024 * (c + 2 ^ k') + (n - (limit / 2 + 1)) = src.length := by
                rcases hwhole with ⟨hmod, _⟩ | hend
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr (by omega)
              have hR := ih (limit / 2) hhalfLt hhalfPow (c + 2 ^ k') (n - (limit / 2 + 1))
                (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                hRwhole (Or.inl (by omega))
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                hposR hsubE hhalfE (Has.param (E := E0) (k := 5) rfl) (Has.param (E := E0) (k := 6) rfl)
              have hLcnt : max 1 ((limit / 2 + 1 + 1023) / 1024) = 2 ^ k' := by
                have := Nat.two_pow_pos k'; omega
              have hRcnt : max 1 ((n - (limit / 2 + 1) + 1023) / 1024) =
                  max 1 ((n + 1023) / 1024) - 2 ^ k' := by
                have := Nat.two_pow_pos k'; omega
              rw [hLcnt] at hL; rw [hRcnt] at hR
              have hp := parentCv_has hRotr hG hRound hPerm hCw hParent key _ _ flags 0
                (Has.param (E := E0) (k := 0) rfl) hL hR (Has.param (E := E0) (k := 6) rfl) (Has.num 0)
              rw [nodeCv_zero] at hp
              have hgoEq : Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) c
                  (max 1 ((n + 1023) / 1024)) =
                  Blake3.parentNode key flags.toUInt32
                    (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) c (2 ^ k')).cv
                    (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (c + 2 ^ k')
                      (max 1 ((n + 1023) / 1024) - 2 ^ k')).cv := by
                rw [Blake3.tree.go, dite_eq_right hgt1]; simp only [hlc]
              rw [hgoEq]; simpa [E0] using hp

private theorem has_u32_mod (defs : List Definition) (E : Env) {e : Expr} {n : Nat}
    (he : Has defs E e (.int n)) (hn : n < 2 ^ 32) :
    Has defs E (.op .mod e (.op .pow (.num 2) (.num 32))) (.int (UInt32.ofNat n).toNat) := by
  have hpow : Has defs E (.op .pow (.num 2) (.num 32)) (.int (2 ^ 32 : Nat)) :=
    (Has.num 2).op (Has.num 32) (by simp [Op.apply])
  refine he.op hpow ?_
  simp only [Op.apply, show (0 : Int) < (2 ^ 32 : Nat) by decide, ite_true, fmod_nat]
  have h1 : (UInt32.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt hn]
  rw [Nat.mod_eq_of_lt hn, h1]

private theorem has_vec_idx {defs : List Definition} {E : Env} {n : Nat} {v : Vector UInt32 n}
    {e : Expr} (hv : Has defs E e (valVec v)) (i : Nat) (hi : i < n) :
    Has defs E (.index e (.num i)) (.int v[i].toNat) := by
  refine hv.index (Has.num i) ?_
  simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [valWords_getElem? v.toList i (by simp; omega)]
  simp [Vector.getElem_toList, valU32]

private theorem has_cons_append {defs : List Definition} {E : Env}
    {es1 es2 : List Expr} {vs1 vs2 : List Val}
    (h1 : Has defs E (exprCons es1) (.list vs1)) (h2 : Has defs E (exprCons es2) (.list vs2)) :
    Has defs E (exprCons (es1 ++ es2)) (.list (vs1 ++ vs2)) := by
  induction es1 generalizing vs1 with
  | nil =>
    have hv : vs1 = [] := by
      have := Has.unique h1 Has.nil; injection this
    subst hv; simpa [exprCons] using h2
  | cons a as ih =>
    obtain ⟨f, hf⟩ := h1
    cases f with
    | zero => simp [eval] at hf
    | succ f' =>
      simp only [exprCons, eval] at hf
      cases ha : eval defs f' E a with
      | none => simp [ha] at hf
      | some va =>
        cases hr : eval defs f' E (exprCons as) with
        | none => simp [ha, hr] at hf
        | some vr =>
          cases vr with
          | list vrest =>
            simp only [ha, hr] at hf
            injection hf with hEq; injection hEq with hEq
            subst hEq
            exact Has.cons ⟨f', ha⟩ (ih ⟨f', hr⟩)
          | int _ => simp [ha, hr] at hf
          | bool _ => simp [ha, hr] at hf
          | record _ => simp [ha, hr] at hf

private theorem has_vec_elems {defs : List Definition} {E : Env} {n : Nat} (v : Vector UInt32 n)
    {e : Expr} (hv : Has defs E e (valVec v)) :
    Has defs E (exprCons ((List.range n).map fun i => .index e (.num i)))
      (.list (v.toList.map fun w => .int w.toNat)) := by
  have hgo : ∀ k, k ≤ n →
      Has defs E (exprCons ((List.range k).map fun i => .index e (.num i)))
        (.list ((v.toList.take k).map fun w => .int w.toNat)) := by
    intro k
    induction k with
    | zero => intro _; exact Has.nil
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton]
      have htake : v.toList.take (k + 1) = v.toList.take k ++ [v[k]] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [Vector.getElem_toList]
      rw [htake, List.map_append, List.map_singleton]
      exact has_cons_append (ih (by omega)) ((has_vec_idx hv k (by omega)).cons Has.nil)
  simpa [List.take_of_length_le (show v.toList.length ≤ n by simp)] using hgo n (Nat.le_refl n)

theorem rootParent_has {defs : List Definition} {E : Env} {kRp : Nat}
    (hRp : defs[kRp]? = some rootParentDef)
    (key left right : Vector UInt32 8) (flags : UInt8)
    {eKey eL eR eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hL : Has defs E eL (valVec left))
    (hR : Has defs E eR (valVec right)) (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kRp (exprCons [eKey, eL, eR, eFlg]))
      (valWords (nodeWords (Blake3.parentNode key flags.toUInt32 left right))) := by
  have hargs := hKey.cons (hL.cons (hR.cons (hFlg.cons Has.nil)))
  refine Has.use hRp hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [rootParentDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_vec left
    · exact has_vec right
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valVec left, valVec right, valU8 flags], names := [] }
    dsimp only [rootParentDef]
    have h0 := has_vec_elems (defs := defs) key (Has.param (E := E0) (k := 0) rfl)
    have h1 := has_vec_elems (defs := defs) left (Has.param (E := E0) (k := 1) rfl)
    have h2 := has_vec_elems (defs := defs) right (Has.param (E := E0) (k := 2) rfl)
    have h64 : Has defs E0 (.op .mod (.num 64) (.op .pow (.num 2) (.num 32))) (.int (64 : UInt32).toNat) :=
      has_u32_mod defs E0 (Has.num 64) (by decide)
    have hf4 : Has defs E0 (.op .bitor (.param 3) (.num 4)) (.int (flags ||| 4).toNat) :=
      (Has.param (E := E0) (k := 3) rfl).op (Has.num 4)
        (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
    have hfl : Has defs E0 (.op .mod (.op .bitor (.param 3) (.num 4)) (.op .pow (.num 2) (.num 32)))
        (.int (flags.toUInt32 ||| Blake3.PARENT).toNat) := by
      have hm := has_u32_mod defs E0 hf4 (by have := (flags ||| 4).toNat_lt; omega)
      have heq : UInt32.ofNat (flags ||| 4).toNat = flags.toUInt32 ||| Blake3.PARENT := by
        apply UInt32.toNat_inj.mp; simp [Blake3.PARENT]
      rwa [heq] at hm
    have htail : Has defs E0 (exprCons
        [.op .mod (.num 64) (.op .pow (.num 2) (.num 32)),
         .op .mod (.op .bitor (.param 3) (.num 4)) (.op .pow (.num 2) (.num 32))])
        (.list [.int (64 : UInt32).toNat, .int (flags.toUInt32 ||| Blake3.PARENT).toNat]) :=
      h64.cons (hfl.cons Has.nil)
    have hall := has_cons_append (has_cons_append (has_cons_append h0 h1) h2) htail
    have hnd : valWords (nodeWords (Blake3.parentNode key flags.toUInt32 left right)) =
        .list ((key.toList.map fun w => .int w.toNat) ++ (left.toList.map fun w => .int w.toNat) ++
               (right.toList.map fun w => .int w.toNat) ++
               [.int (64 : UInt32).toNat, .int (flags.toUInt32 ||| Blake3.PARENT).toNat]) := by
      have hlr : (left ++ right).toList = left.toList ++ right.toList := by
        show (left.toArray ++ right.toArray).toList = left.toArray.toList ++ right.toArray.toList
        exact Array.toList_append
      simp only [valWords, nodeWords, Blake3.parentNode, hlr, List.map_append, List.append_assoc]; rfl
    rw [hnd]
    exact hall.list

theorem rootChunkWords_has {defs : List Definition} {E : Env} {kRcw : Nat}
    (hRcw : defs[kRcw]? = some rootChunkWordsDef)
    (cv : Vector UInt32 8) (m : Vector UInt32 16) (ctr : UInt64) (blen flg : UInt8)
    {eCv eM eLen eFlg : Expr}
    (hCv : Has defs E eCv (valVec cv)) (hM : Has defs E eM (valVec m))
    (hLen : Has defs E eLen (valU8 blen)) (hFlg : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kRcw (exprCons [eCv, eM, eLen, eFlg]))
      (valWords (nodeWords ⟨cv, m, ctr, blen.toUInt32, flg.toUInt32⟩)) := by
  have hargs := hCv.cons (hM.cons (hLen.cons (hFlg.cons Has.nil)))
  refine Has.use hRcw hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [rootChunkWordsDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec cv
    · exact has_vec m
    · exact has_u8 blen
    · exact has_u8 flg
  · let E0 : Env := { params := [valVec cv, valVec m, valU8 blen, valU8 flg], names := [] }
    dsimp only [rootChunkWordsDef]
    have h0 := has_vec_elems (defs := defs) cv (Has.param (E := E0) (k := 0) rfl)
    have h1 := has_vec_elems (defs := defs) m (Has.param (E := E0) (k := 1) rfl)
    have h2 : Has defs E0 (.op .mod (.param 2) (.op .pow (.num 2) (.num 32))) (.int blen.toUInt32.toNat) := by
      have hm := has_u32_mod defs E0 (Has.param (E := E0) (k := 2) rfl) (by have := blen.toNat_lt; omega)
      have heq : UInt32.ofNat blen.toNat = blen.toUInt32 := by apply UInt32.toNat_inj.mp; simp
      rwa [heq] at hm
    have h3 : Has defs E0 (.op .mod (.param 3) (.op .pow (.num 2) (.num 32))) (.int flg.toUInt32.toNat) := by
      have hm := has_u32_mod defs E0 (Has.param (E := E0) (k := 3) rfl) (by have := flg.toNat_lt; omega)
      have heq : UInt32.ofNat flg.toNat = flg.toUInt32 := by apply UInt32.toNat_inj.mp; simp
      rwa [heq] at hm
    have htail : Has defs E0 (exprCons
        [.op .mod (.param 2) (.op .pow (.num 2) (.num 32)),
         .op .mod (.param 3) (.op .pow (.num 2) (.num 32))])
        (.list [.int blen.toUInt32.toNat, .int flg.toUInt32.toNat]) :=
      h2.cons (h3.cons Has.nil)
    have hall := has_cons_append (has_cons_append h0 h1) htail
    have hnd : valWords (nodeWords ⟨cv, m, ctr, blen.toUInt32, flg.toUInt32⟩) =
        .list ((cv.toList.map fun w => .int w.toNat) ++ (m.toList.map fun w => .int w.toNat) ++
               [.int blen.toUInt32.toNat, .int flg.toUInt32.toNat]) := by
      simp only [valWords, nodeWords, List.map_append, List.append_assoc]; rfl
    rw [hnd]
    exact hall.list

theorem rootChunkBlk_has {defs : List Definition} {E : Env} {kLe32 kRcw kRcb : Nat}
    (hLe32 : defs[kLe32]? = some le32Def)
    (hRcw : defs[kRcw]? = some rootChunkWordsDef)
    (hRcb : defs[kRcb]? = some (rootChunkBlkDef kRcw kLe32))
    (cv : Vector UInt32 8) {blk : List UInt8} (hblk : blk.length = 64) (ctr : UInt64) (blen flg : UInt8)
    {eCv eBlk eLen eFlg : Expr}
    (hCv : Has defs E eCv (valVec cv)) (hB : Has defs E eBlk (valBytes blk))
    (hLen : Has defs E eLen (valU8 blen)) (hFlg : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kRcb (exprCons [eCv, eBlk, eLen, eFlg]))
      (valWords (nodeWords ⟨cv, Blake3.wordsLE ⟨blk.toArray⟩ 0 16, ctr, blen.toUInt32, flg.toUInt32⟩)) := by
  have hargs := hCv.cons (hB.cons (hLen.cons (hFlg.cons Has.nil)))
  refine Has.use hRcb hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [rootChunkBlkDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec cv
    · exact has_bytes_fixed hblk
    · exact has_u8 blen
    · exact has_u8 flg
  · let E0 : Env := { params := [valVec cv, valBytes blk, valU8 blen, valU8 flg], names := [] }
    dsimp only [rootChunkBlkDef]
    have hms : Has defs E0 (exprList ((List.range 16).map fun i => .use kLe32 (exprCons [.param 1, .num i])))
        (valVec (Blake3.wordsLE ⟨blk.toArray⟩ 0 16)) := by
      have hgo : ∀ k, k ≤ 16 →
          Has defs E0 (exprCons ((List.range k).map fun i => .use kLe32 (exprCons [.param 1, .num i])))
            (.list (((Blake3.wordsLE ⟨blk.toArray⟩ 0 16).toList.take k).map fun w => .int w.toNat)) := by
        intro k
        induction k with
        | zero => intro _; exact Has.nil
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.map_singleton]
          have htake : (Blake3.wordsLE ⟨blk.toArray⟩ 0 16).toList.take (k + 1) =
              (Blake3.wordsLE ⟨blk.toArray⟩ 0 16).toList.take k ++ [(Blake3.wordsLE ⟨blk.toArray⟩ 0 16)[k]] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [Vector.getElem_toList]
          rw [htake, List.map_append, List.map_singleton]
          have hl := le32_has hLe32 hblk ⟨k, by omega⟩ (Has.param (E := E0) (k := 1) rfl) (Has.num k)
          exact has_cons_append (ih (by omega)) (hl.cons Has.nil)
      have h16 := hgo 16 (Nat.le_refl 16)
      rw [List.take_of_length_le (by simp)] at h16
      exact h16.list
    exact rootChunkWords_has hRcw cv (Blake3.wordsLE ⟨blk.toArray⟩ 0 16) ctr blen flg
      (Has.param (E := E0) (k := 0) rfl) hms (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)

theorem rootChunkCtr_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kRcw kRcb kRChunk : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hPadB : defs[kPadB]? = some pad64ByteDef) (hPadW : defs[kPadW]? = some (pad64WordDef kPadB))
    (hPadWs : defs[kPadWs]? = some (pad64WordsDef kPadW))
    (hChain : defs[kChain]? = some (chainBlocksDef kCv kChain))
    (hRcw : defs[kRcw]? = some rootChunkWordsDef)
    (hRcb : defs[kRcb]? = some (rootChunkBlkDef kRcw kLe32))
    (hRChunk : defs[kRChunk]? = some (rootChunkCtrDef kRcw kRcb kPadWs kChain))
    (key : Vector UInt32 8) (src : List UInt8) (n : Nat) (ctr : UInt64)
    (hn : n ≤ 1024) (hfit : n ≤ src.length) (flags : UInt8)
    {eKey eSrc en eCtr eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hSrc : Has defs E eSrc (valBytes src))
    (hN : Has defs E en (.int n)) (hCtr : Has defs E eCtr (.int ctr.toNat))
    (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kRChunk (exprCons [eKey, eSrc, en, eCtr, eFlg]))
      (valWords (nodeWords (Blake3.chunkNode key flags.toUInt32 ⟨(src.take n).toArray⟩ ctr.toNat))) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hN.cons (hCtr.cons (hFlg.cons Has.nil))))
  refine Has.use hRChunk hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [rootChunkCtrDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_dyn src
    · simp [Kind.has]
    · exact has_u64 ctr
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valBytes src, .int n, .int ctr.toNat, valU8 flags], names := [] }
    dsimp only [rootChunkCtrDef]
    have hsz : (ByteArray.mk (src.take n).toArray).size = n := by simp [ByteArray.size]; omega
    rw [chunkNode_eq key flags.toUInt32 _ ctr.toNat n hsz]
    have hcu : ctr.toNat.toUInt64 = ctr := by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]
    by_cases h64 : n = 64
    · subst h64
      have hc : Has defs E0 (.op .eq (.param 2) (.num 64)) (.bool true) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 64) (by decide)
      refine Has.ite hc ?_
      have hblk : Has defs E0 (.index (.param 1) (.op .range (.num 0) (.num 64))) (valBytes (src.take 64)) := by
        have hrng : Has defs E0 (.op .range (.num 0) (.num 64))
            (.list ((List.range 64).map fun (t : Nat) => .int ((0 : Nat) + t))) :=
          (Has.num 0).op (Has.num 64) (by decide)
        simpa [List.drop_zero] using (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) (by omega))
      have hfl3 : Has defs E0 (.op .bitor (.param 4) (.num 3)) (valU8 (flags ||| 3)) :=
        (Has.param (E := E0) (k := 4) rfl).op (Has.num 3)
          (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
      have hres := rootChunkBlk_has hLe32 hRcw hRcb key (by simp; omega) ctr 64 (flags ||| 3)
        (Has.param (E := E0) (k := 0) rfl) hblk (Has.num 64) hfl3
      have hfeq : (flags ||| 3).toUInt32 =
          flags.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END := by
        apply UInt32.toNat_inj.mp; simp [Blake3.CHUNK_START, Blake3.CHUNK_END, Nat.or_assoc]
      simpa [Blake3.blockCount, hfeq, hcu, E0] using hres
    · have hc1 : Has defs E0 (.op .eq (.param 2) (.num 64)) (.bool false) :=
        (Has.param (E := E0) (k := 2) rfl).op (Has.num 64)
          (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
      refine Has.ite hc1 ?_
      by_cases hlt64 : n < 64
      · have hc2 : Has defs E0 (.op .lt (.param 2) (.num 64)) (.bool true) :=
          (Has.param (E := E0) (k := 2) rfl).op (Has.num 64)
            (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
        refine Has.ite hc2 ?_
        have hpad := pad64Words_has hPadB hPadW hPadWs src 0 n (by omega)
          (Has.param (E := E0) (k := 1) rfl) (Has.num 0) (Has.param (E := E0) (k := 2) rfl)
        rw [List.drop_zero] at hpad
        have hlen : Has defs E0 (.op .mod (.param 2) (.num 256)) (valU8 (UInt8.ofNat n)) :=
          (Has.param (E := E0) (k := 2) rfl).op (Has.num 256)
            (by simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]; rfl)
        have hfl3 : Has defs E0 (.op .bitor (.param 4) (.num 3)) (valU8 (flags ||| 3)) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 3)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
        have hres := rootChunkWords_has hRcw key (Blake3.wordsLE ⟨(src.take n).toArray⟩ 0 16)
          ctr (UInt8.ofNat n) (flags ||| 3) (Has.param (E := E0) (k := 0) rfl) hpad hlen hfl3
        have hk0 : (n - 1) / 64 = 0 := by omega
        have hbc1 : Blake3.blockCount n = 1 := by unfold Blake3.blockCount; omega
        have hleq : (UInt8.ofNat n).toUInt32 = n.toUInt32 := by
          apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]; omega
        have hfeq : (flags ||| 3).toUInt32 =
            flags.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END := by
          apply UInt32.toNat_inj.mp; simp [Blake3.CHUNK_START, Blake3.CHUNK_END, Nat.or_assoc]
        simpa [hk0, hbc1, hleq, hfeq, hcu, E0] using hres
      · have hc2 : Has defs E0 (.op .lt (.param 2) (.num 64)) (.bool false) :=
          (Has.param (E := E0) (k := 2) rfl).op (Has.num 64)
            (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
        refine Has.ite hc2 ?_
        have hgt64 : 64 < n := by omega
        let k := (n - 1) / 64
        have hkPos : 0 < k := by simp only [k]; omega
        have hkExpr : Has defs E0 (.op .div (.op .sub (.param 2) (.num 1)) (.num 64)) (.int k) := by
          have hs : Has defs E0 (.op .sub (.param 2) (.num 1)) (.int (n - 1 : Nat)) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
          exact hs.op (Has.num 64) (by simp only [Op.apply, show (0 : Int) < (64 : Nat) by decide, ite_true, fdiv_nat]; rfl)
        have hf1 : Has defs E0 (.op .bitor (.param 4) (.num 1)) (valU8 (flags ||| 1)) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 1)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
        have hch := chainBlocks_has hCvOk hChain key src 0 ctr (flags ||| 1) flags k (by omega)
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.num 0) hkExpr (Has.param (E := E0) (k := 3) rfl) hf1 (Has.param (E := E0) (k := 4) rfl)
        have hfold := chainSpec_eq_foldl key flags src 0 n ctr.toNat (by omega) k (by omega) (by omega)
        rw [List.drop_zero, hcu] at hfold; rw [List.drop_zero] at hch
        rw [hfold] at hch
        have h64k : Has defs E0 (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64))) (.int (64 * k : Nat)) :=
          (Has.num 64).op hkExpr (by simp only [Op.apply]; norm_cast)
        have hf2 : Has defs E0 (.op .bitor (.param 4) (.num 2)) (valU8 (flags ||| 2)) :=
          (Has.param (E := E0) (k := 4) rfl).op (Has.num 2)
            (by simp only [Op.apply, valU8, show (0 : Int) ≤ flags.toNat by omega, Int.toNat_natCast]; rfl)
        have hbc : Blake3.blockCount n = k + 1 := by unfold Blake3.blockCount; simp only [k]; omega
        have hfeq : (flags ||| 2).toUInt32 =
            flags.toUInt32 ||| (if k = 0 then Blake3.CHUNK_START else 0) |||
              (if k + 1 = Blake3.blockCount n then Blake3.CHUNK_END else 0) := by
          rw [hbc, ite_eq_right (by omega), ite_eq_left rfl]
          apply UInt32.toNat_inj.mp; simp [Blake3.CHUNK_END]
        have hmod : Has defs E0 (.op .mod (.param 2) (.num 64)) (.int (n % 64 : Nat)) :=
          (Has.param (E := E0) (k := 2) rfl).op (Has.num 64)
            (by simp only [Op.apply, show (0 : Int) < (64 : Nat) by decide, ite_true, fmod_nat])
        by_cases hdiv : n % 64 = 0
        · have hc3 : Has defs E0 (.op .eq (.op .mod (.param 2) (.num 64)) (.num 0)) (.bool true) :=
            hmod.op (Has.num 0) (by simp only [Op.apply, hdiv]; rfl)
          refine Has.ite hc3 ?_
          have hrem64 : n - 64 * k = 64 := by simp only [k]; omega
          have hfit64 : 64 * k + 64 ≤ src.length := by omega
          have hrng : Has defs E0 (.op .range (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64)))
              (.op .add (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64))) (.num 64)))
              (.list ((List.range ((64 * k + 64) - 64 * k)).map fun (t : Nat) => .int ((64 * k : Nat) + t))) := by
            refine h64k.op (h64k.op (Has.num 64) (by simp only [Op.apply]; norm_cast)) ?_
            simp only [Op.apply]
            have : ((64 * k + 64 : Nat) : Int) - ((64 * k : Nat) : Int) = ((64 * k + 64 - 64 * k : Nat) : Int) := by omega
            rw [this, Int.toNat_natCast]
          have hblk : Has defs E0 (.index (.param 1) (.op .range
              (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64)))
              (.op .add (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64))) (.num 64))))
              (valBytes ((src.drop (64 * k)).take 64)) := by
            have h := (Has.param (E := E0) (k := 1) rfl).index hrng (slice_bytes (by omega) hfit64)
            rwa [Nat.add_sub_cancel_left] at h
          have hres := rootChunkBlk_has hLe32 hRcw hRcb _ (by simp; omega) ctr 64 (flags ||| 2)
            hch hblk (Has.num 64) hf2
          have hwords : Blake3.wordsLE ⟨((src.drop (64 * k)).take 64).toArray⟩ 0 16 =
              Blake3.wordsLE ⟨(src.take n).toArray⟩ (64 * k) 16 := by
            ext j hj
            simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
            have hb : ∀ r < 4,
                ByteArray.get! ⟨((src.drop (64 * k)).take 64).toArray⟩ (4 * j + r) =
                ByteArray.get! ⟨(src.take n).toArray⟩ (64 * k + 4 * j + r) := by
              intro r hr
              show (((src.drop (64 * k)).take 64).toArray)[4 * j + r]! = (src.take n).toArray[64 * k + 4 * j + r]!
              rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
              simp [List.getElem_take, List.getElem_drop, Nat.add_assoc]
            rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
          have hlen64 : (64 : UInt8).toUInt32 = 64 := rfl
          simpa [hwords, hrem64, hlen64, hfeq, hcu, E0, k] using hres
        · have hc3 : Has defs E0 (.op .eq (.op .mod (.param 2) (.num 64)) (.num 0)) (.bool false) :=
            hmod.op (Has.num 0) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          refine Has.ite hc3 ?_
          have hremLt : n - 64 * k ≤ 64 := by simp only [k]; omega
          have hremExpr : Has defs E0 (.op .sub (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64))))
              (.int (n - 64 * k : Nat)) :=
            (Has.param (E := E0) (k := 2) rfl).op h64k (by simp only [Op.apply]; congr 2; omega)
          have hpad := pad64Words_has hPadB hPadW hPadWs src (64 * k) (n - 64 * k) (by omega)
            (Has.param (E := E0) (k := 1) rfl) h64k hremExpr
          have hlenExpr : Has defs E0 (.op .mod (.op .sub (.param 2) (.op .mul (.num 64) (.op .div (.op .sub (.param 2) (.num 1)) (.num 64)))) (.num 256))
              (valU8 (UInt8.ofNat (n - 64 * k))) :=
            hremExpr.op (Has.num 256)
              (by simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]; rfl)
          have hres := rootChunkWords_has hRcw _ _ ctr (UInt8.ofNat (n - 64 * k)) (flags ||| 2)
            hch hpad hlenExpr hf2
          have hwords : Blake3.wordsLE ⟨((src.drop (64 * k)).take (n - 64 * k)).toArray⟩ 0 16 =
              Blake3.wordsLE ⟨(src.take n).toArray⟩ (64 * k) 16 := by
            ext j hj
            simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
            have hb : ∀ r < 4,
                ByteArray.get! ⟨((src.drop (64 * k)).take (n - 64 * k)).toArray⟩ (4 * j + r) =
                ByteArray.get! ⟨(src.take n).toArray⟩ (64 * k + 4 * j + r) := by
              intro r hr
              show (((src.drop (64 * k)).take (n - 64 * k)).toArray)[4 * j + r]! = (src.take n).toArray[64 * k + 4 * j + r]!
              by_cases hlt : 4 * j + r < n - 64 * k
              · rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
                simp [List.getElem_take, List.getElem_drop, Nat.add_assoc]
              · rw [getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by simp; omega)]
            rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
          have hleq : (UInt8.ofNat (n - 64 * k)).toUInt32 = (n - 64 * k).toUInt32 := by
            apply UInt32.toNat_inj.mp; simp [Nat.toUInt32]; omega
          simpa [hwords, hleq, hfeq, hcu, E0, k] using hres

theorem reduce4Root_treeGo {defs : List Definition} {E : Env}
    {m kRotr kG kRound kPerm kCw kParent kRp kRed4R : Nat}
    (hm : ∃ k, m = 2 ^ k)
    (hRotr : defs[kRotr]? = some rotr32Def) (hG : defs[kG]? = some (gDef kRotr))
    (hRound : defs[kRound]? = some (roundDef kG)) (hPerm : defs[kPerm]? = some permuteDef)
    (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (key : Vector UInt32 8) (chunks : Array Blake3.Node) (flags : UInt8)
    {eKey eC eFlg : Expr}
    (hKey : Has defs E eKey (valVec key))
    (hC : Has defs E eC (valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 chunks (m * j) m).cv)))
    (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kRed4R (exprCons [eKey, eC, eFlg]))
      (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 chunks 0 (4 * m)))) := by
  have hargs := hKey.cons (hC.cons (hFlg.cons Has.nil))
  refine Has.use hRed4R hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [reduce4RootDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_vec key
    · exact has_words_fixed (by simp [flatCVs])
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 chunks (m * j) m).cv), valU8 flags], names := [] }
    dsimp only [reduce4RootDef]
    let f : Nat → Vector UInt32 8 := fun j => (Blake3.tree.go key flags.toUInt32 chunks (m * j) m).cv
    have hsl (q : Nat) (hq : q < 4) :
        Has defs E0 (exprList ((List.range 8).map fun i => .index (.param 1) (.num (8 * q + i)))) (valVec (f q)) := by
      have hAt (i : Nat) (hi : i < 8) : Has defs E0 (.index (.param 1) (.num (8 * q + i))) (.int (f q)[i].toNat) := by
        refine (Has.param (E := E0) (k := 1) rfl).index (Has.num (8 * q + i)) ?_
        have hlt : 8 * q + i < (flatCVs 4 f).length := by rw [flatCVs_len]; omega
        simp only [element, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        rw [valWords_getElem? _ _ hlt]
        simp only [flatCVs, List.getElem_map, List.getElem_range]
        have h1 : (8 * q + i) / 8 = q := by omega
        have h2 : (8 * q + i) % 8 = i := by omega
        rw [h1, h2, getElem!_pos (f q) i hi]; rfl
      have hgo : ∀ k, k ≤ 8 →
          Has defs E0 (exprCons ((List.range k).map fun i => .index (.param 1) (.num (8 * q + i))))
            (.list (((f q).toList.take k).map fun w => .int w.toNat)) := by
        intro k
        induction k with
        | zero => intro _; exact Has.nil
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.map_singleton]
          have htake : (f q).toList.take (k + 1) = (f q).toList.take k ++ [(f q)[k]] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [Vector.getElem_toList]
          rw [htake, List.map_append, List.map_singleton]
          exact has_cons_append (ih (by omega)) ((hAt k (by omega)).cons Has.nil)
      have h8 := hgo 8 (Nat.le_refl 8)
      rw [List.take_of_length_le (by simp)] at h8
      exact h8.list
    have hp0 := parentCv_has hRotr hG hRound hPerm hCw hParent key
      (f 0) (f 1) flags 0
      (Has.param (E := E0) (k := 0) rfl) (hsl 0 (by decide)) (hsl 1 (by decide))
      (Has.param (E := E0) (k := 2) rfl) (Has.num 0)
    have hp1 := parentCv_has hRotr hG hRound hPerm hCw hParent key
      (f 2) (f 3) flags 0
      (Has.param (E := E0) (k := 0) rfl) (hsl 2 (by decide)) (hsl 3 (by decide))
      (Has.param (E := E0) (k := 2) rfl) (Has.num 0)
    have h2m : ∃ k, 2 * m = 2 ^ k := by rcases hm with ⟨k, rfl⟩; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
    have hL : nodeCv (Blake3.parentNode key flags.toUInt32
        (Blake3.tree.go key flags.toUInt32 chunks (m * 0) m).cv
        (Blake3.tree.go key flags.toUInt32 chunks (m * 1) m).cv) 0 =
        (Blake3.tree.go key flags.toUInt32 chunks 0 (2 * m)).cv := by
      rw [nodeCv_zero, treeGo_step_pow2 key flags.toUInt32 chunks 0 m hm]; simp
    have hR : nodeCv (Blake3.parentNode key flags.toUInt32
        (Blake3.tree.go key flags.toUInt32 chunks (m * 2) m).cv
        (Blake3.tree.go key flags.toUInt32 chunks (m * 3) m).cv) 0 =
        (Blake3.tree.go key flags.toUInt32 chunks (2 * m) (2 * m)).cv := by
      rw [nodeCv_zero, treeGo_step_pow2 key flags.toUInt32 chunks (2 * m) m hm]
      have h1 : m * 2 = 2 * m := by omega
      have h2 : m * 3 = 2 * m + m := by omega
      rw [h1, h2]
    rw [hL] at hp0; rw [hR] at hp1
    have htop := rootParent_has hRp key
      (Blake3.tree.go key flags.toUInt32 chunks 0 (2 * m)).cv
      (Blake3.tree.go key flags.toUInt32 chunks (2 * m) (2 * m)).cv flags
      (Has.param (E := E0) (k := 0) rfl) hp0 hp1 (Has.param (E := E0) (k := 2) rfl)
    have h4m : Blake3.tree.go key flags.toUInt32 chunks 0 (4 * m) =
        Blake3.parentNode key flags.toUInt32
          (Blake3.tree.go key flags.toUInt32 chunks 0 (2 * m)).cv
          (Blake3.tree.go key flags.toUInt32 chunks (2 * m) (2 * m)).cv := by
      simpa [show 2 * (2 * m) = 4 * m by omega] using
        treeGo_step_pow2 key flags.toUInt32 chunks 0 (2 * m) h2m
    rw [← h4m] at htop
    simpa [E0] using htop

theorem sub4RootCtr_has {defs : List Definition} {E : Env}
    {kRotr kG kRound kPerm kCw kParent kRp kRed4R kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hSub : defs[kSub]? = some (sub4RootCtrDef kRed4R kOut))
    (hOutOk : ∀ {E0 : Env} (key : Vector UInt32 8) (src4 : List UInt8), src4.length = 4096 →
      ∀ (ctr : UInt64) (flags : UInt8) {eK eS eC eF : Expr},
      Has defs E0 eK (valVec key) → Has defs E0 eS (valBytes src4) →
      Has defs E0 eC (.int ctr.toNat) → Has defs E0 eF (valU8 flags) →
      Has defs E0 (.use kOut (exprCons [eK, eS, eC, eF]))
        (valWords ((List.range 32).map fun k =>
          (chunkSpec key ((src4.drop (1024 * (k / 8))).take 1024) (ctr + UInt64.ofNat (k / 8)) flags)[k % 8]!)))
    (key : Vector UInt32 8) (baseCtr : UInt64) (src : List UInt8) (hfit : 4096 ≤ src.length) (flags : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hSrc : Has defs E eSrc (valBytes (src.take 4096)))
    (hCtr : Has defs E eCtr (.int baseCtr.toNat)) (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 4))) := by
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons Has.nil)))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub4RootCtrDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 baseCtr
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valBytes (src.take 4096), .int baseCtr.toNat, valU8 flags], names := [] }
    dsimp only [sub4RootCtrDef]
    have hc4 := hOutOk key (src.take 4096) (by simp; omega) baseCtr flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    have hcw := chunksW_eq_treeGo_at key flags baseCtr.toNat src 0 4 (by omega)
    have hcu : baseCtr.toNat.toUInt64 = baseCtr := by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]
    simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, Nat.zero_add, hcu] at hcw
    rw [hcw] at hc4
    have hc4' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs 4 fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (1 * j) 1).cv)) := by
      simpa using hc4
    simpa [E0] using reduce4Root_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hRp hRed4R
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) flags (Has.param (E := E0) (k := 0) rfl) hc4' (Has.param (E := E0) (k := 3) rfl)

theorem sub8RootCtr_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kP4 kRp kRed4R kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 8))
    (hStep : defs[kStep]? = some (stepTDef 8 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 8 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 8 false kBcast kStep kChain true))
    (hSub : defs[kSub]? = some (sub8RootCtrDef kRed4R kP4 kOut))
    (key : Vector UInt32 8) (baseCtr : UInt64) (src : List UInt8) (hfit : 8192 ≤ src.length) (flags : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hSrc : Has defs E eSrc (valBytes (src.take 8192)))
    (hCtr : Has defs E eCtr (.int baseCtr.toNat)) (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 8))) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons Has.nil)))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub8RootCtrDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 baseCtr
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valBytes (src.take 8192), .int baseCtr.toNat, valU8 flags], names := [] }
    dsimp only [sub8RootCtrDef]
    have hc8 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      (src.take 8192) (by simp; omega) baseCtr flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    have hcw := chunksW_eq_treeGo_at key flags baseCtr.toNat src 0 8 (by omega)
    have hcu : baseCtr.toNat.toUInt64 = baseCtr := by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]
    simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, Nat.zero_add, hcu] at hcw
    rw [hcw] at hc8
    have hc8' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 4) fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (0 + 1 * j) 1).cv)) := by
      simpa using hc8
    have hp4 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 flags (Has.param (E := E0) (k := 0) rfl) hc8' (Has.param (E := E0) (k := 3) rfl)
    simpa [E0] using reduce4Root_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hRp hRed4R
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) flags (Has.param (E := E0) (k := 0) rfl) (by simpa using hp4) (Has.param (E := E0) (k := 3) rfl)

theorem sub16RootCtr_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kP4 kP8 kRp kRed4R kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hP8 : defs[kP8]? = some (parentsDef 8 kParent))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 16))
    (hStep : defs[kStep]? = some (stepTDef 16 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 16 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 16 false kBcast kStep kChain false))
    (hSub : defs[kSub]? = some (sub16RootCtrDef kRed4R kP4 kP8 kOut))
    (key : Vector UInt32 8) (baseCtr : UInt64) (src : List UInt8) (hfit : 16384 ≤ src.length) (flags : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hSrc : Has defs E eSrc (valBytes (src.take 16384)))
    (hCtr : Has defs E eCtr (.int baseCtr.toNat)) (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 16))) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons Has.nil)))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub16RootCtrDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 baseCtr
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valBytes (src.take 16384), .int baseCtr.toNat, valU8 flags], names := [] }
    dsimp only [sub16RootCtrDef]
    have hc16 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      (src.take 16384) (by simp; omega) baseCtr flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    have hcw := chunksW_eq_treeGo_at key flags baseCtr.toNat src 0 16 (by omega)
    have hcu : baseCtr.toNat.toUInt64 = baseCtr := by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]
    simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, Nat.zero_add, hcu] at hcw
    rw [hcw] at hc16
    have hc16' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 8) fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (0 + 1 * j) 1).cv)) := by
      simpa using hc16
    have hp8 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP8
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 flags (Has.param (E := E0) (k := 0) rfl) hc16' (Has.param (E := E0) (k := 3) rfl)
    have hp4 := parents_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 flags (Has.param (E := E0) (k := 0) rfl) hp8 (Has.param (E := E0) (k := 3) rfl)
    simpa [E0] using reduce4Root_treeGo (m := 4) ⟨2, rfl⟩ hRotr hG hRound hPerm hCw hParent hRp hRed4R
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) flags (Has.param (E := E0) (k := 0) rfl) (by simpa using hp4) (Has.param (E := E0) (k := 3) rfl)

theorem sub32RootCtr_has {defs : List Definition} {E : Env}
    {kRotr kLe32 kG kRound kPerm kCw kCv kParent kP4 kP8 kP16 kRp kRed4R kBcast kStep kChain kOut kSub : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCw : defs[kCw]? = some (compressWordsDef kRound kPerm))
    (hCv : defs[kCv]? = some (compressCvWrapDef kCw kLe32))
    (hParent : defs[kParent]? = some (parentCvDef kCw))
    (hP4 : defs[kP4]? = some (parentsDef 4 kParent))
    (hP8 : defs[kP8]? = some (parentsDef 8 kParent))
    (hP16 : defs[kP16]? = some (parentsDef 16 kParent))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hBcast : defs[kBcast]? = some (bcastListDef 32))
    (hStep : defs[kStep]? = some (stepTDef 32 kCv))
    (hChain : defs[kChain]? = some (chainMidDef 32 kStep kChain false))
    (hOut : defs[kOut]? = some (chunksOutDef 32 false kBcast kStep kChain false))
    (hSub : defs[kSub]? = some (sub32RootCtrDef kRed4R kP4 kP8 kP16 kOut))
    (key : Vector UInt32 8) (baseCtr : UInt64) (src : List UInt8) (hfit : 32768 ≤ src.length) (flags : UInt8)
    {eKey eSrc eCtr eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hSrc : Has defs E eSrc (valBytes (src.take 32768)))
    (hCtr : Has defs E eCtr (.int baseCtr.toNat)) (hFlg : Has defs E eFlg (valU8 flags)) :
    Has defs E (.use kSub (exprCons [eKey, eSrc, eCtr, eFlg]))
      (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 32))) := by
  have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
  have hargs := hKey.cons (hSrc.cons (hCtr.cons (hFlg.cons Has.nil)))
  refine Has.use hSub hargs rfl ?_ (fun _ h => nomatch h) ?_
  · intro p hp
    simp only [sub32RootCtrDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed (by simp; omega)
    · exact has_u64 baseCtr
    · exact has_u8 flags
  · let E0 : Env := { params := [valVec key, valBytes (src.take 32768), .int baseCtr.toNat, valU8 flags], names := [] }
    dsimp only [sub32RootCtrDef]
    have hc32 := chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hBcast) hStep hChain hOut key
      (src.take 32768) (by simp; omega) baseCtr flags
      (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
      (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 3) rfl)
    have hcw := chunksW_eq_treeGo_at key flags baseCtr.toNat src 0 32 (by omega)
    have hcu : baseCtr.toNat.toUInt64 = baseCtr := by apply UInt64.toNat_inj.mp; simp [Nat.toUInt64]
    simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, Nat.zero_add, hcu] at hcw
    rw [hcw] at hc32
    have hc32' : Has defs E0 (.use kOut (exprCons [.param 0, .param 1, .param 2, .param 3]))
        (valWords (flatCVs (2 * 16) fun j => (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (0 + 1 * j) 1).cv)) := by
      simpa using hc32
    have hp16 := parents_treeGo (m := 1) ⟨0, rfl⟩ hRotr hG hRound hPerm hCw hParent hP16
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 flags (Has.param (E := E0) (k := 0) rfl) hc32' (Has.param (E := E0) (k := 3) rfl)
    have hp8 := parents_treeGo (m := 2) ⟨1, rfl⟩ hRotr hG hRound hPerm hCw hParent hP8
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 flags (Has.param (E := E0) (k := 0) rfl) hp16 (Has.param (E := E0) (k := 3) rfl)
    have hp4 := parents_treeGo (m := 4) ⟨2, rfl⟩ hRotr hG hRound hPerm hCw hParent hP4
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 flags (Has.param (E := E0) (k := 0) rfl) hp8 (Has.param (E := E0) (k := 3) rfl)
    simpa [E0] using reduce4Root_treeGo (m := 8) ⟨3, rfl⟩ hRotr hG hRound hPerm hCw hParent hRp hRed4R
      key (allChunksAt key flags.toUInt32 baseCtr.toNat src) flags (Has.param (E := E0) (k := 0) rfl) (by simpa using hp4) (Has.param (E := E0) (k := 3) rfl)

private theorem has_slice0_fixed {defs : List Definition} {E0 : Env} {src : List UInt8} {w : Nat}
    (hfit : w ≤ src.length) (hP1 : Has defs E0 (.param 1) (valBytes src)) :
    Has defs E0 (.index (.param 1) (.op .range (.num 0) (.num w))) (valBytes (src.take w)) := by
  have hrng : Has defs E0 (.op .range (.num 0) (.num w))
      (.list ((List.range w).map fun (t : Nat) => .int ((0 : Nat) + t))) := by
    refine (Has.num 0).op (Has.num w) ?_
    simp only [Op.apply]
    congr 1
  simpa [List.drop_zero] using hP1.index hrng (slice_bytes (by omega) (by omega))

theorem rootAtCtrAvx512_has {defs : List Definition}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kP8 kP16 kRed4 kB4 kS4 kC4 kO4 kSub4 kB16 kS16 kC16 kO16 kSub16
     kB32 kS32 kC32 kO32 kSub32 kTree
     kRp kRcw kRcb kRChunk kRed4R kSub4R kSub16R kSub32R kRoot : Nat}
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
    (hTree : defs[kTree]? = some (treeAtCtrAvx512Def kChunk kParent kSub4 kSub16 kSub32 kTree))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRcw : defs[kRcw]? = some rootChunkWordsDef)
    (hRcb : defs[kRcb]? = some (rootChunkBlkDef kRcw kLe32))
    (hRChunk : defs[kRChunk]? = some (rootChunkCtrDef kRcw kRcb kPadWs kChain))
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hSub4R : defs[kSub4R]? = some (sub4RootCtrDef kRed4R kO4))
    (hSub16R : defs[kSub16R]? = some (sub16RootCtrDef kRed4R kP4 kP8 kO16))
    (hSub32R : defs[kSub32R]? = some (sub32RootCtrDef kRed4R kP4 kP8 kP16 kO32))
    (hRoot : defs[kRoot]? = some (rootAtCtrAvx512Def kRChunk kRp kSub4R kSub16R kSub32R kTree kRoot))
    (key : Vector UInt32 8) (src : List UInt8) (baseCtr : UInt64) (flags : UInt8) :
    ∀ lim, (lim = 0 ∨ ∃ k, lim = 1024 * 2 ^ k - 1) →
    ∀ {E : Env} {eKey eSrc en eLim eCtr eFlg : Expr},
      (lim = 0 → src.length ≤ 1024) → (lim ≠ 0 → src.length ≤ lim + 1) →
      Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
      Has defs E en (.int src.length) → Has defs E eLim (.int lim) →
      Has defs E eCtr (.int baseCtr.toNat) → Has defs E eFlg (valU8 flags) →
      Has defs E (.use kRoot (exprCons [eKey, eSrc, en, eLim, eCtr, eFlg]))
        (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0
          (max 1 ((src.length + 1023) / 1024))))) := by
  intro lim
  induction lim using Nat.strongRecOn with
  | ind lim ih =>
    intro hPow E eKey eSrc en eLim eCtr eFlg h0 hnz hKey hSrc hN hLim hCtr hFlg
    have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
    have hargs := hKey.cons (hSrc.cons (hN.cons (hLim.cons (hCtr.cons (hFlg.cons Has.nil)))))
    refine Has.use hRoot hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [rootAtCtrAvx512Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u64 baseCtr
      · exact has_u8 flags
    · let E0 : Env := { params := [valVec key, valBytes src, .int src.length, .int lim, .int baseCtr.toNat, valU8 flags], names := [] }
      dsimp only [rootAtCtrAvx512Def]
      by_cases hbase : src.length ≤ 1024 ∨ lim = 0
      · have hle1024 : src.length ≤ 1024 := by rcases hbase with h | h; exact h; exact h0 h
        have hcond : Has defs E0 (.op .or (.op .le (.param 2) (.num 1024)) (.op .eq (.param 3) (.num 0))) (.bool true) := by
          have ha : Has defs E0 (.op .le (.param 2) (.num 1024)) (.bool (decide ((src.length : Int) ≤ 1024))) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1024) (by simp [Op.apply])
          have hb : Has defs E0 (.op .eq (.param 3) (.num 0)) (.bool (decide ((lim : Int) = 0))) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 0) (by simp [Op.apply])
          have htr : (decide ((src.length : Int) ≤ 1024) || decide ((lim : Int) = 0)) = true := by
            rcases hbase with h | h
            · simp [show (src.length : Int) ≤ 1024 by omega]
            · simp [h]
          rw [← htr]; exact has_or ha hb
        refine Has.ite hcond ?_
        have hrc := rootChunkCtr_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hRcw hRcb hRChunk
          key src src.length baseCtr hle1024 (Nat.le_refl _) flags
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 4) rfl)
          (Has.param (E := E0) (k := 5) rfl)
        have hleaf : Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0
            (max 1 ((src.length + 1023) / 1024)) =
            Blake3.chunkNode key flags.toUInt32 ⟨(src.take src.length).toArray⟩ baseCtr.toNat := by
          have h1 := leaf_treeGo_at key flags.toUInt32 baseCtr.toNat src 0 src.length hle1024 (by omega) (Or.inr (by omega)) (Or.inr rfl)
          simpa using h1.symm
        rw [hleaf]; simpa [E0] using hrc
      · have hgt1024 : 1024 < src.length := by omega
        have hlimNz : lim ≠ 0 := by intro h; exact hbase (Or.inr h)
        have hle : src.length ≤ lim + 1 := hnz hlimNz
        have hcond : Has defs E0 (.op .or (.op .le (.param 2) (.num 1024)) (.op .eq (.param 3) (.num 0))) (.bool false) := by
          have ha : Has defs E0 (.op .le (.param 2) (.num 1024)) (.bool false) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1024) (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
          have hb : Has defs E0 (.op .eq (.param 3) (.num 0)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 0)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          exact has_or ha hb
        refine Has.ite hcond ?_
        by_cases h32 : src.length = 32768
        · have hc32 : Has defs E0 (.op .eq (.param 2) (.num 32768)) (.bool true) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 32768) (by simp only [Op.apply, h32]; rfl)
          refine Has.ite hc32 ?_
          have hsl := has_slice0_fixed (defs := defs) (w := 32768) (by omega) (Has.param (E := E0) (k := 1) rfl)
          have hs := sub32RootCtr_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hP8 hP16 hRp hRed4R
            hB32 hS32 hC32 hO32 hSub32R key baseCtr src (by omega) flags
            (Has.param (E := E0) (k := 0) rfl) hsl (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
          have hcnt : max 1 ((src.length + 1023) / 1024) = 32 := by omega
          rw [hcnt]; simpa [E0] using hs
        · have hc32 : Has defs E0 (.op .eq (.param 2) (.num 32768)) (.bool false) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 32768)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          refine Has.ite hc32 ?_
          by_cases h16 : src.length = 16384
          · have hc16 : Has defs E0 (.op .eq (.param 2) (.num 16384)) (.bool true) :=
              (Has.param (E := E0) (k := 2) rfl).op (Has.num 16384) (by simp only [Op.apply, h16]; rfl)
            refine Has.ite hc16 ?_
            have hsl := has_slice0_fixed (defs := defs) (w := 16384) (by omega) (Has.param (E := E0) (k := 1) rfl)
            have hs := sub16RootCtr_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hP8 hRp hRed4R
              hB16 hS16 hC16 hO16 hSub16R key baseCtr src (by omega) flags
              (Has.param (E := E0) (k := 0) rfl) hsl (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
            have hcnt : max 1 ((src.length + 1023) / 1024) = 16 := by omega
            rw [hcnt]; simpa [E0] using hs
          · have hc16 : Has defs E0 (.op .eq (.param 2) (.num 16384)) (.bool false) :=
              (Has.param (E := E0) (k := 2) rfl).op (Has.num 16384)
                (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
            refine Has.ite hc16 ?_
            by_cases h4 : src.length = 4096
            · have hc4 : Has defs E0 (.op .eq (.param 2) (.num 4096)) (.bool true) :=
                (Has.param (E := E0) (k := 2) rfl).op (Has.num 4096) (by simp only [Op.apply, h4]; rfl)
              refine Has.ite hc4 ?_
              have hsl := has_slice0_fixed (defs := defs) (w := 4096) (by omega) (Has.param (E := E0) (k := 1) rfl)
              have hs := sub4RootCtr_has hRotr hG hRound hPerm hCw hParent hRp hRed4R hSub4R
                (fun k s4 hs4 ctr fl eK eS eC eF hK hS hC hF =>
                  chunks4hOut_has_ok hCvOk hB4 hS4 hC4 hO4 k s4 hs4 ctr fl hK hS hC hF)
                key baseCtr src (by omega) flags
                (Has.param (E := E0) (k := 0) rfl) hsl (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
              have hcnt : max 1 ((src.length + 1023) / 1024) = 4 := by omega
              rw [hcnt]; simpa [E0] using hs
            · have hc4 : Has defs E0 (.op .eq (.param 2) (.num 4096)) (.bool false) :=
                (Has.param (E := E0) (k := 2) rfl).op (Has.num 4096)
                  (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
              refine Has.ite hc4 ?_
              rcases hPow with hlim0 | ⟨k, hk⟩
              · exact absurd hlim0 hlimNz
              have hkPos : 1 ≤ k := by
                cases k with
                | zero => simp at hk; omega
                | succ k' => omega
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              have hhalf : lim / 2 = 1024 * 2 ^ k' - 1 := by rw [Nat.pow_succ] at hk; have := Nat.two_pow_pos k'; omega
              have hcut : lim / 2 + 1 = 1024 * 2 ^ k' := by have := Nat.two_pow_pos k'; omega
              have hhalfLt : lim / 2 < lim := by have := Nat.two_pow_pos k'; omega
              have hhalfPow : lim / 2 = 0 ∨ ∃ j, lim / 2 = 1024 * 2 ^ j - 1 := Or.inr ⟨k', hhalf⟩
              have hhalfE : Has defs E0 (.op .div (.param 3) (.num 2)) (.int (lim / 2 : Nat)) :=
                (Has.param (E := E0) (k := 3) rfl).op (Has.num 2)
                  (by simp only [Op.apply, show (0 : Int) < (2 : Nat) by decide, ite_true, fdiv_nat])
              have hcutE : Has defs E0 (.op .add (.op .div (.param 3) (.num 2)) (.num 1)) (.int (lim / 2 + 1 : Nat)) :=
                hhalfE.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
              by_cases hleCut : src.length ≤ lim / 2 + 1
              · have hc5 : Has defs E0 (.op .le (.param 2) (.op .add (.op .div (.param 3) (.num 2)) (.num 1))) (.bool true) :=
                  (Has.param (E := E0) (k := 2) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
                refine Has.ite hc5 ?_
                exact ih (lim / 2) hhalfLt hhalfPow (by have := Nat.two_pow_pos k'; omega) (fun _ => hleCut)
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  (Has.param (E := E0) (k := 2) rfl) hhalfE
                  (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
              · have hc5 : Has defs E0 (.op .le (.param 2) (.op .add (.op .div (.param 3) (.num 2)) (.num 1))) (.bool false) :=
                  (Has.param (E := E0) (k := 2) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
                refine Has.ite hc5 ?_
                have hgtCut : 1024 * 2 ^ k' < src.length := by omega
                have hleHi : src.length ≤ 1024 * 2 ^ (k' + 1) := by have := Nat.two_pow_pos (k' + 1); omega
                have hlc := leftCount_between k' src.length hgtCut hleHi
                have hgt1 : ¬ (max 1 ((src.length + 1023) / 1024) ≤ 1) := by omega
                have hsubE : Has defs E0 (.op .sub (.param 2) (.op .add (.op .div (.param 3) (.num 2)) (.num 1)))
                    (.int (src.length - (lim / 2 + 1) : Nat)) :=
                  (Has.param (E := E0) (k := 2) rfl).op hcutE (by simp only [Op.apply]; congr 2; omega)
                have hL := treeAtCtrAvx512_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs
                  hChain hChunk hParent hP4 hP8 hP16 hRed4 hB4 hS4 hC4 hO4 hSub4
                  hB16 hS16 hC16 hO16 hSub16 hB32 hS32 hC32 hO32 hSub32 hTree
                  key src baseCtr flags (lim / 2) hhalfPow 0 (lim / 2 + 1) (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                  (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  (Has.num 0) hcutE hhalfE (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
                have hcutE' : Has defs E0 (.op .add (.op .div (.param 3) (.num 2)) (.num 1)) (.int (1024 * 2 ^ k' : Nat)) := by
                  rwa [hcut] at hcutE
                have hR := treeAtCtrAvx512_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs
                  hChain hChunk hParent hP4 hP8 hP16 hRed4 hB4 hS4 hC4 hO4 hSub4
                  hB16 hS16 hC16 hO16 hSub16 hB32 hS32 hC32 hO32 hSub32 hTree
                  key src baseCtr flags (lim / 2) hhalfPow (2 ^ k') (src.length - (lim / 2 + 1)) (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                  (Or.inr (by omega)) (Or.inl (by omega))
                  (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                  hcutE' hsubE hhalfE (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
                have hLcnt : max 1 ((lim / 2 + 1 + 1023) / 1024) = 2 ^ k' := by
                  have := Nat.two_pow_pos k'; omega
                have hRcnt : max 1 ((src.length - (lim / 2 + 1) + 1023) / 1024) =
                    max 1 ((src.length + 1023) / 1024) - 2 ^ k' := by
                  have := Nat.two_pow_pos k'; omega
                rw [hLcnt] at hL; rw [hRcnt] at hR
                have hp := rootParent_has hRp key _ _ flags
                  (Has.param (E := E0) (k := 0) rfl) hL hR (Has.param (E := E0) (k := 5) rfl)
                have hgoEq : Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0
                    (max 1 ((src.length + 1023) / 1024)) =
                    Blake3.parentNode key flags.toUInt32
                      (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 (2 ^ k')).cv
                      (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (0 + 2 ^ k')
                        (max 1 ((src.length + 1023) / 1024) - 2 ^ k')).cv := by
                  rw [Blake3.tree.go, dite_eq_right hgt1]; simp only [hlc]
                rw [hgoEq]; simpa [E0] using hp

theorem rootAtCtrArm64_has {defs : List Definition}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kRed4 kB4 kS4 kC4 kO4 kSub4 kB8 kS8 kC8 kO8 kSub8 kTree
     kRp kRcw kRcb kRChunk kRed4R kSub4R kSub8R kRoot : Nat}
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
    (hTree : defs[kTree]? = some (treeAtCtrArm64Def kChunk kParent kSub4 kSub8 kTree))
    (hRp : defs[kRp]? = some rootParentDef)
    (hRcw : defs[kRcw]? = some rootChunkWordsDef)
    (hRcb : defs[kRcb]? = some (rootChunkBlkDef kRcw kLe32))
    (hRChunk : defs[kRChunk]? = some (rootChunkCtrDef kRcw kRcb kPadWs kChain))
    (hRed4R : defs[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hSub4R : defs[kSub4R]? = some (sub4RootCtrDef kRed4R kO4))
    (hSub8R : defs[kSub8R]? = some (sub8RootCtrDef kRed4R kP4 kO8))
    (hRoot : defs[kRoot]? = some (rootAtCtrArm64Def kRChunk kRp kSub4R kSub8R kTree kRoot))
    (key : Vector UInt32 8) (src : List UInt8) (baseCtr : UInt64) (flags : UInt8) :
    ∀ lim, (lim = 0 ∨ ∃ k, lim = 1024 * 2 ^ k - 1) →
    ∀ {E : Env} {eKey eSrc en eLim eCtr eFlg : Expr},
      (lim = 0 → src.length ≤ 1024) → (lim ≠ 0 → src.length ≤ lim + 1) →
      Has defs E eKey (valVec key) → Has defs E eSrc (valBytes src) →
      Has defs E en (.int src.length) → Has defs E eLim (.int lim) →
      Has defs E eCtr (.int baseCtr.toNat) → Has defs E eFlg (valU8 flags) →
      Has defs E (.use kRoot (exprCons [eKey, eSrc, en, eLim, eCtr, eFlg]))
        (valWords (nodeWords (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0
          (max 1 ((src.length + 1023) / 1024))))) := by
  intro lim
  induction lim using Nat.strongRecOn with
  | ind lim ih =>
    intro hPow E eKey eSrc en eLim eCtr eFlg h0 hnz hKey hSrc hN hLim hCtr hFlg
    have hCvOk : CompressCvOk defs kCv := compress_cv_wrap_ok hRotr hLe32 hG hRound hPerm hCw hCv
    have hargs := hKey.cons (hSrc.cons (hN.cons (hLim.cons (hCtr.cons (hFlg.cons Has.nil)))))
    refine Has.use hRoot hargs rfl ?_ (fun _ h => nomatch h) ?_
    · intro p hp
      simp only [rootAtCtrArm64Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec key
      · exact has_bytes_dyn src
      · simp [Kind.has]
      · simp [Kind.has]
      · exact has_u64 baseCtr
      · exact has_u8 flags
    · let E0 : Env := { params := [valVec key, valBytes src, .int src.length, .int lim, .int baseCtr.toNat, valU8 flags], names := [] }
      dsimp only [rootAtCtrArm64Def]
      by_cases hbase : src.length ≤ 1024 ∨ lim = 0
      · have hle1024 : src.length ≤ 1024 := by rcases hbase with h | h; exact h; exact h0 h
        have hcond : Has defs E0 (.op .or (.op .le (.param 2) (.num 1024)) (.op .eq (.param 3) (.num 0))) (.bool true) := by
          have ha : Has defs E0 (.op .le (.param 2) (.num 1024)) (.bool (decide ((src.length : Int) ≤ 1024))) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1024) (by simp [Op.apply])
          have hb : Has defs E0 (.op .eq (.param 3) (.num 0)) (.bool (decide ((lim : Int) = 0))) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 0) (by simp [Op.apply])
          have htr : (decide ((src.length : Int) ≤ 1024) || decide ((lim : Int) = 0)) = true := by
            rcases hbase with h | h
            · simp [show (src.length : Int) ≤ 1024 by omega]
            · simp [h]
          rw [← htr]; exact has_or ha hb
        refine Has.ite hcond ?_
        have hrc := rootChunkCtr_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hRcw hRcb hRChunk
          key src src.length baseCtr hle1024 (Nat.le_refl _) flags
          (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
          (Has.param (E := E0) (k := 2) rfl) (Has.param (E := E0) (k := 4) rfl)
          (Has.param (E := E0) (k := 5) rfl)
        have hleaf : Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0
            (max 1 ((src.length + 1023) / 1024)) =
            Blake3.chunkNode key flags.toUInt32 ⟨(src.take src.length).toArray⟩ baseCtr.toNat := by
          have h1 := leaf_treeGo_at key flags.toUInt32 baseCtr.toNat src 0 src.length hle1024 (by omega) (Or.inr (by omega)) (Or.inr rfl)
          simpa using h1.symm
        rw [hleaf]; simpa [E0] using hrc
      · have hgt1024 : 1024 < src.length := by omega
        have hlimNz : lim ≠ 0 := by intro h; exact hbase (Or.inr h)
        have hle : src.length ≤ lim + 1 := hnz hlimNz
        have hcond : Has defs E0 (.op .or (.op .le (.param 2) (.num 1024)) (.op .eq (.param 3) (.num 0))) (.bool false) := by
          have ha : Has defs E0 (.op .le (.param 2) (.num 1024)) (.bool false) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 1024) (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
          have hb : Has defs E0 (.op .eq (.param 3) (.num 0)) (.bool false) :=
            (Has.param (E := E0) (k := 3) rfl).op (Has.num 0)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          exact has_or ha hb
        refine Has.ite hcond ?_
        by_cases h8 : src.length = 8192
        · have hc8 : Has defs E0 (.op .eq (.param 2) (.num 8192)) (.bool true) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 8192) (by simp only [Op.apply, h8]; rfl)
          refine Has.ite hc8 ?_
          have hsl := has_slice0_fixed (defs := defs) (w := 8192) (by omega) (Has.param (E := E0) (k := 1) rfl)
          have hs := sub8RootCtr_has hRotr hLe32 hG hRound hPerm hCw hCv hParent hP4 hRp hRed4R
            hB8 hS8 hC8 hO8 hSub8R key baseCtr src (by omega) flags
            (Has.param (E := E0) (k := 0) rfl) hsl (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
          have hcnt : max 1 ((src.length + 1023) / 1024) = 8 := by omega
          rw [hcnt]; simpa [E0] using hs
        · have hc8 : Has defs E0 (.op .eq (.param 2) (.num 8192)) (.bool false) :=
            (Has.param (E := E0) (k := 2) rfl).op (Has.num 8192)
              (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
          refine Has.ite hc8 ?_
          by_cases h4 : src.length = 4096
          · have hc4 : Has defs E0 (.op .eq (.param 2) (.num 4096)) (.bool true) :=
              (Has.param (E := E0) (k := 2) rfl).op (Has.num 4096) (by simp only [Op.apply, h4]; rfl)
            refine Has.ite hc4 ?_
            have hsl := has_slice0_fixed (defs := defs) (w := 4096) (by omega) (Has.param (E := E0) (k := 1) rfl)
            have hs := sub4RootCtr_has hRotr hG hRound hPerm hCw hParent hRp hRed4R hSub4R
              (fun k s4 hs4 ctr fl eK eS eC eF hK hS hC hF =>
                chunksOut_has_ok (by decide) hCvOk (bcastList_ok (by decide) hB4) hS4 hC4 hO4 k s4 hs4 ctr fl hK hS hC hF)
              key baseCtr src (by omega) flags
              (Has.param (E := E0) (k := 0) rfl) hsl (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
            have hcnt : max 1 ((src.length + 1023) / 1024) = 4 := by omega
            rw [hcnt]; simpa [E0] using hs
          · have hc4 : Has defs E0 (.op .eq (.param 2) (.num 4096)) (.bool false) :=
              (Has.param (E := E0) (k := 2) rfl).op (Has.num 4096)
                (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h with hi; omega)])
            refine Has.ite hc4 ?_
            rcases hPow with hlim0 | ⟨k, hk⟩
            · exact absurd hlim0 hlimNz
            have hkPos : 1 ≤ k := by
              cases k with
              | zero => simp at hk; omega
              | succ k' => omega
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hhalf : lim / 2 = 1024 * 2 ^ k' - 1 := by rw [Nat.pow_succ] at hk; have := Nat.two_pow_pos k'; omega
            have hcut : lim / 2 + 1 = 1024 * 2 ^ k' := by have := Nat.two_pow_pos k'; omega
            have hhalfLt : lim / 2 < lim := by have := Nat.two_pow_pos k'; omega
            have hhalfPow : lim / 2 = 0 ∨ ∃ j, lim / 2 = 1024 * 2 ^ j - 1 := Or.inr ⟨k', hhalf⟩
            have hhalfE : Has defs E0 (.op .div (.param 3) (.num 2)) (.int (lim / 2 : Nat)) :=
              (Has.param (E := E0) (k := 3) rfl).op (Has.num 2)
                (by simp only [Op.apply, show (0 : Int) < (2 : Nat) by decide, ite_true, fdiv_nat])
            have hcutE : Has defs E0 (.op .add (.op .div (.param 3) (.num 2)) (.num 1)) (.int (lim / 2 + 1 : Nat)) :=
              hhalfE.op (Has.num 1) (by simp only [Op.apply]; norm_cast)
            by_cases hleCut : src.length ≤ lim / 2 + 1
            · have hc5 : Has defs E0 (.op .le (.param 2) (.op .add (.op .div (.param 3) (.num 2)) (.num 1))) (.bool true) :=
                (Has.param (E := E0) (k := 2) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_true (by omega)])
              refine Has.ite hc5 ?_
              exact ih (lim / 2) hhalfLt hhalfPow (by have := Nat.two_pow_pos k'; omega) (fun _ => hleCut)
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                (Has.param (E := E0) (k := 2) rfl) hhalfE
                (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
            · have hc5 : Has defs E0 (.op .le (.param 2) (.op .add (.op .div (.param 3) (.num 2)) (.num 1))) (.bool false) :=
                (Has.param (E := E0) (k := 2) rfl).op hcutE (by simp only [Op.apply]; rw [decide_eq_false (by omega)])
              refine Has.ite hc5 ?_
              have hgtCut : 1024 * 2 ^ k' < src.length := by omega
              have hleHi : src.length ≤ 1024 * 2 ^ (k' + 1) := by have := Nat.two_pow_pos (k' + 1); omega
              have hlc := leftCount_between k' src.length hgtCut hleHi
              have hgt1 : ¬ (max 1 ((src.length + 1023) / 1024) ≤ 1) := by omega
              have hsubE : Has defs E0 (.op .sub (.param 2) (.op .add (.op .div (.param 3) (.num 2)) (.num 1)))
                  (.int (src.length - (lim / 2 + 1) : Nat)) :=
                (Has.param (E := E0) (k := 2) rfl).op hcutE (by simp only [Op.apply]; congr 2; omega)
              have hL := treeAtCtrArm64_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs
                hChain hChunk hParent hP4 hRed4 hB4 hS4 hC4 hO4 hSub4 hB8 hS8 hC8 hO8 hSub8 hTree
                key src baseCtr flags (lim / 2) hhalfPow 0 (lim / 2 + 1) (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                (Has.num 0) hcutE hhalfE (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
              have hcutE' : Has defs E0 (.op .add (.op .div (.param 3) (.num 2)) (.num 1)) (.int (1024 * 2 ^ k' : Nat)) := by
                rwa [hcut] at hcutE
              have hR := treeAtCtrArm64_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs
                hChain hChunk hParent hP4 hRed4 hB4 hS4 hC4 hO4 hSub4 hB8 hS8 hC8 hO8 hSub8 hTree
                key src baseCtr flags (lim / 2) hhalfPow (2 ^ k') (src.length - (lim / 2 + 1)) (by have := Nat.two_pow_pos k'; omega) (by omega) (by omega)
                (Or.inr (by omega)) (Or.inl (by omega))
                (Has.param (E := E0) (k := 0) rfl) (Has.param (E := E0) (k := 1) rfl)
                hcutE' hsubE hhalfE (Has.param (E := E0) (k := 4) rfl) (Has.param (E := E0) (k := 5) rfl)
              have hLcnt : max 1 ((lim / 2 + 1 + 1023) / 1024) = 2 ^ k' := by
                have := Nat.two_pow_pos k'; omega
              have hRcnt : max 1 ((src.length - (lim / 2 + 1) + 1023) / 1024) =
                  max 1 ((src.length + 1023) / 1024) - 2 ^ k' := by
                have := Nat.two_pow_pos k'; omega
              rw [hLcnt] at hL; rw [hRcnt] at hR
              have hp := rootParent_has hRp key _ _ flags
                (Has.param (E := E0) (k := 0) rfl) hL hR (Has.param (E := E0) (k := 5) rfl)
              have hgoEq : Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0
                  (max 1 ((src.length + 1023) / 1024)) =
                  Blake3.parentNode key flags.toUInt32
                    (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) 0 (2 ^ k')).cv
                    (Blake3.tree.go key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src) (0 + 2 ^ k')
                      (max 1 ((src.length + 1023) / 1024) - 2 ^ k')).cv := by
                rw [Blake3.tree.go, dite_eq_right hgt1]; simp only [hlc]
              rw [hgoEq]; simpa [E0] using hp

private theorem blake3_subtree_verified_of {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String} {kTree kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3SubtreeProc needs kTree kTop)
    (hEval : ∀ {E : Env} (key : Vector UInt32 8) (src : List UInt8) (baseCtr : UInt64) (flags : UInt8),
      src.length < 4611686018427387904 →
      Has a.definitions E (.param 0) (valBytes src) →
      Has a.definitions E (.param 1) (valVec key) →
      Has a.definitions E (.param 2) (.int baseCtr.toNat) →
      Has a.definitions E (.param 3) (valU8 flags) →
      Has a.definitions E (.use kTree (exprCons [
        .param 1, .param 0, .num 0, .len (.param 0),
        .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3]))
        (valVec (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src)).cv)) :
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
              let baseCtr := UInt64.ofNat (s.reg (r[3]!))
              let flags := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 8 =
                (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src)).cv.toList) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have htrue : Has a.definitions Ea
      (.op .eq (.param 4) (.use kTree (exprCons [
        .param 1, .param 0, .num 0, .len (.param 0),
        .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3])))
      (.bool true) :=
    heall _ (by simp [blake3SubtreeProc])
  have hsrcSame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memBytes s'.mem (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) =
      memBytes s.mem (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) := by
    intro armB harmB
    have hcalledB : (blake3SubtreeProc needs kTree kTop).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    simp only [memBytes]
    apply List.map_congr_left
    intro i hi
    have hlt : i < s.reg ((argRegs armB)[1]!) := List.mem_range.mp hi
    have hnotW : ¬ (blake3SubtreeProc needs kTree kTop).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i) := by
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 none (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) rfl (by
          cases armB <;> simp [Procedure.array, blake3SubtreeProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi
        · omega
        · simp only [inStack] at hstk; omega
        · simp only [inStack] at hstk; omega
      · simp only [blake3SubtreeProc, List.mem_singleton] at hk; subst hk
        have h0 : (blake3SubtreeProc needs kTree kTop).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), s.reg ((argRegs armB)[1]!), by
            cases armB <;> simp [Procedure.array, blake3SubtreeProc, places, argRegs, span, Kind.bytes],
            by omega, by omega⟩
        have hap := hcalledB.apart 4 (by simp [blake3SubtreeProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, blake3SubtreeProc] at hap
    rw [hret.2.2.2.2 (s.reg ((argRegs armB)[0]!) + i) (harmB ▸ hnotW)]
  have hkeySame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memWords s'.mem (s.reg ((argRegs armB)[2]!)) 8 =
      memWords s.mem (s.reg ((argRegs armB)[2]!)) 8 := by
    intro armB harmB
    have hcalledB : (blake3SubtreeProc needs kTree kTop).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hbyte : ∀ j < 32, s'.mem (s.reg ((argRegs armB)[2]!) + j) = s.mem (s.reg ((argRegs armB)[2]!) + j) := by
      intro j hj
      have hnotW : ¬ (blake3SubtreeProc needs kTree kTop).mayWrite armB n s (s.reg ((argRegs armB)[2]!) + j) := by
        rintro (hstk | ⟨k, hk, hhold⟩)
        · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[2]!)) 32 rfl (by
            cases armB <;> simp [Procedure.array, blake3SubtreeProc, places, argRegs, span, Kind.bytes])
          rcases harr.2.2.2 with h0 | hlo | hhi
          · omega
          · simp only [inStack] at hstk; omega
          · simp only [inStack] at hstk; omega
        · simp only [blake3SubtreeProc, List.mem_singleton] at hk; subst hk
          have h1 : (blake3SubtreeProc needs kTree kTop).holds armB s 1 (s.reg ((argRegs armB)[2]!) + j) :=
            ⟨s.reg ((argRegs armB)[2]!), 32, by
              cases armB <;> simp [Procedure.array, blake3SubtreeProc, places, argRegs, span, Kind.bytes],
              by omega, by omega⟩
          have hap := hcalledB.apart 4 (by simp [blake3SubtreeProc]) 1 (by decide) _ hhold h1
          simp [Procedure.mayShare, blake3SubtreeProc] at hap
      exact hret.2.2.2.2 (s.reg ((argRegs armB)[2]!) + j) (harmB ▸ hnotW)
    simp only [memWords]
    apply List.map_congr_left
    intro i hi
    have hi8 : i < 8 := List.mem_range.mp hi
    congr 1
    simp only [Ode.load, Nat.add_assoc]
    rw [hbyte (i * 4) (by omega), hbyte (i * 4 + 1) (by omega),
        hbyte (i * 4 + 2) (by omega), hbyte (i * 4 + 3) (by omega)]
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      E = { params := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                       (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                       Val.int (s.reg r3 % 18446744073709551616 : Nat),
                       Val.int (s.reg r4 % 256 : Nat),
                       (Kind.unsigned 4).inMemory s.mem (s.reg r5) 8],
            old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                    (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                    Val.int (s.reg r3 % 18446744073709551616 : Nat),
                    Val.int (s.reg r4 % 256 : Nat),
                    (Kind.unsigned 4).inMemory s.mem (s.reg r5) 8] } →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8,
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        Val.int (s.reg r4 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r5) 8],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     Val.int (s.reg r4 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r5) 8] } →
      memWords s'.mem (s.reg r5) 8 =
        (Blake3.tree ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
          (UInt8.ofNat (s.reg r4)).toUInt32
          (allChunksAt ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
            (UInt8.ofNat (s.reg r4)).toUInt32 (UInt64.ofNat (s.reg r3)).toNat
            (memBytes s.mem (s.reg r0) (s.reg r1)))).cv.toList := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hE hEa
    have hsrcS : memBytes s'.mem (s.reg r0) (s.reg r1) = memBytes s.mem (s.reg r0) (s.reg r1) := by
      rw [← hr0, ← hr1]; exact hsrcSame armB harmB
    have hkeyS : memWords s'.mem (s.reg r2) 8 = memWords s.mem (s.reg r2) 8 := by
      rw [← hr2]; exact hkeySame armB harmB
    let srcL : List UInt8 := memBytes s.mem (s.reg r0) (s.reg r1)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
    let bCtr : UInt64 := UInt64.ofNat (s.reg r3)
    let flg : UInt8 := UInt8.ofNat (s.reg r4)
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
    have hctrP : Has a.definitions Ea (.param 2) (.int bCtr.toNat) :=
      Has.param (E := Ea) (k := 2) (by rw [hEa]; simp [bCtr])
    have hflgP : Has a.definitions Ea (.param 3) (valU8 flg) :=
      Has.param (E := Ea) (k := 3) (by rw [hEa]; simp [valU8, flg])
    have hdstP : Has a.definitions Ea (.param 4) (valWords (memWords s'.mem (s.reg r5) 8)) :=
      Has.param (E := Ea) (k := 4) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, inMemory_u32])
    have hrhs := hEval keyVec srcL bCtr flg hsrcLen hsrcP hkeyP hctrP hflgP
    have hcmp : Has a.definitions Ea
        (.op .eq (.param 4) (.use kTree (exprCons [
          .param 1, .param 0, .num 0, .len (.param 0),
          .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3])))
        (.bool (decide (valWords (memWords s'.mem (s.reg r5) 8) =
          valVec (Blake3.tree keyVec flg.toUInt32 (allChunksAt keyVec flg.toUInt32 bCtr.toNat srcL)).cv))) :=
      hdstP.op hrhs (by simp [Op.apply])
    have hbool := Has.unique htrue hcmp
    injection hbool with hb
    have hvalEq : valWords (memWords s'.mem (s.reg r5) 8) =
        valVec (Blake3.tree keyVec flg.toUInt32 (allChunksAt keyVec flg.toUInt32 bCtr.toNat srcL)).cv :=
      of_decide_eq_true hb.symm
    unfold valVec valWords at hvalEq; injection hvalEq with hl; exact valWords_inj hl
  have hvalBefore := hcalled.values
  dsimp only [arm] at hvalBefore ⊢
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter hvalBefore
    simp [Procedure.after, Procedure.before, blake3SubtreeProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter hvalBefore
    exact hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl hvalBefore.symm hafter.symm
  · rw [harmB] at hafter hvalBefore
    simp [Procedure.after, Procedure.before, blake3SubtreeProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter hvalBefore
    exact hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl hvalBefore.symm hafter.symm

/-- **End-to-end machine-code soundness for arbitrary-counter `blake3_subtree_avx512`**:
    any x86-64 AVX-512 object file accepted by `Accord.verify` for `blake3_subtree_avx512`
    computes the exact 8-word subtree chaining value `(Blake3.tree ...).cv` starting at any
    `start_ctr < 2^64 - 2^62` for any message slice `< 2^62` bytes. -/
theorem blake3_subtree_avx512_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kP8 kP16 kRed4 kB4 kS4 kC4 kO4 kSub4 kB16 kS16 kC16 kO16 kSub16
     kB32 kS32 kC32 kO32 kSub32 kTree kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3SubtreeProc needs kTree kTop)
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
    (hTree : a.definitions[kTree]? = some (treeAtCtrAvx512Def kChunk kParent kSub4 kSub16 kSub32 kTree))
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
              let baseCtr := UInt64.ofNat (s.reg (r[3]!))
              let flags := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 8 =
                (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src)).cv.toList) s := by
  refine blake3_subtree_verified_of accepted hproc fun {E} key src baseCtr flags hlen hSrc hKey hCtr hFlg => ?_
  have hlenP : Has a.definitions E (.len (.param 0)) (.int src.length) := by simpa [valBytes] using hSrc.len
  obtain ⟨lim, hLim, hPow, h0, hnz⟩ := topLimitAvx512_has hTop src.length hlen hlenP
  have ht := treeAtCtrAvx512_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk hParent
    hP4 hP8 hP16 hRed4 hB4 hS4 hC4 hO4 hSub4 hB16 hS16 hC16 hO16 hSub16 hB32 hS32 hC32 hO32 hSub32 hTree
    key src baseCtr flags lim hPow 0 src.length h0 hnz (by omega) (Or.inr (by omega)) (Or.inr rfl)
    hKey hSrc (Has.num 0) hlenP hLim hCtr hFlg
  have hsz : (allChunksAt key flags.toUInt32 baseCtr.toNat src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunksAt]
  simpa [Blake3.tree, hsz] using ht

/-- **End-to-end machine-code soundness for arbitrary-counter AArch64 `blake3_subtree_sha3` and `blake3_subtree_neon`**. -/
theorem blake3_subtree_arm64_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kRed4 kB4 kS4 kC4 kO4 kSub4 kB8 kS8 kC8 kO8 kSub8 kTree kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3SubtreeProc needs kTree kTop)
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
    (hTree : a.definitions[kTree]? = some (treeAtCtrArm64Def kChunk kParent kSub4 kSub8 kTree))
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
              let baseCtr := UInt64.ofNat (s.reg (r[3]!))
              let flags := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 8 =
                (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src)).cv.toList) s := by
  refine blake3_subtree_verified_of accepted hproc fun {E} key src baseCtr flags hlen hSrc hKey hCtr hFlg => ?_
  have hlenP : Has a.definitions E (.len (.param 0)) (.int src.length) := by simpa [valBytes] using hSrc.len
  obtain ⟨lim, hLim, hPow, h0, hnz⟩ := topLimitArm64_has hTop src.length hlen hlenP
  have ht := treeAtCtrArm64_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk hParent
    hP4 hRed4 hB4 hS4 hC4 hO4 hSub4 hB8 hS8 hC8 hO8 hSub8 hTree
    key src baseCtr flags lim hPow 0 src.length h0 hnz (by omega) (Or.inr (by omega)) (Or.inr rfl)
    hKey hSrc (Has.num 0) hlenP hLim hCtr hFlg
  have hsz : (allChunksAt key flags.toUInt32 baseCtr.toNat src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunksAt]
  simpa [Blake3.tree, hsz] using ht

private theorem blake3_root_verified_of {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String} {kRoot kTop : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3RootCtrProc needs kRoot kTop)
    (hEval : ∀ {E : Env} (key : Vector UInt32 8) (src : List UInt8) (baseCtr : UInt64) (flags : UInt8),
      src.length < 4611686018427387904 →
      Has a.definitions E (.param 0) (valBytes src) →
      Has a.definitions E (.param 1) (valVec key) →
      Has a.definitions E (.param 2) (.int baseCtr.toNat) →
      Has a.definitions E (.param 3) (valU8 flags) →
      Has a.definitions E (.use kRoot (exprCons [
        .param 1, .param 0, .len (.param 0),
        .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3]))
        (valWords (nodeWords (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src))))) :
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
              let baseCtr := UInt64.ofNat (s.reg (r[3]!))
              let flags := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 26 =
                nodeWords (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src))) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have htrue : Has a.definitions Ea
      (.op .eq (.param 4) (.use kRoot (exprCons [
        .param 1, .param 0, .len (.param 0),
        .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3])))
      (.bool true) :=
    heall _ (by simp [blake3RootCtrProc])
  have hsrcSame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memBytes s'.mem (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) =
      memBytes s.mem (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) := by
    intro armB harmB
    have hcalledB : (blake3RootCtrProc needs kRoot kTop).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    simp only [memBytes]
    apply List.map_congr_left
    intro i hi
    have hlt : i < s.reg ((argRegs armB)[1]!) := List.mem_range.mp hi
    have hnotW : ¬ (blake3RootCtrProc needs kRoot kTop).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i) := by
      rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 none (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) rfl (by
          cases armB <;> simp [Procedure.array, blake3RootCtrProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi
        · omega
        · simp only [inStack] at hstk; omega
        · simp only [inStack] at hstk; omega
      · simp only [blake3RootCtrProc, List.mem_singleton] at hk; subst hk
        have h0 : (blake3RootCtrProc needs kRoot kTop).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), s.reg ((argRegs armB)[1]!), by
            cases armB <;> simp [Procedure.array, blake3RootCtrProc, places, argRegs, span, Kind.bytes],
            by omega, by omega⟩
        have hap := hcalledB.apart 4 (by simp [blake3RootCtrProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, blake3RootCtrProc] at hap
    rw [hret.2.2.2.2 (s.reg ((argRegs armB)[0]!) + i) (harmB ▸ hnotW)]
  have hkeySame : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      memWords s'.mem (s.reg ((argRegs armB)[2]!)) 8 =
      memWords s.mem (s.reg ((argRegs armB)[2]!)) 8 := by
    intro armB harmB
    have hcalledB : (blake3RootCtrProc needs kRoot kTop).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hbyte : ∀ j < 32, s'.mem (s.reg ((argRegs armB)[2]!) + j) = s.mem (s.reg ((argRegs armB)[2]!) + j) := by
      intro j hj
      have hnotW : ¬ (blake3RootCtrProc needs kRoot kTop).mayWrite armB n s (s.reg ((argRegs armB)[2]!) + j) := by
        rintro (hstk | ⟨k, hk, hhold⟩)
        · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[2]!)) 32 rfl (by
            cases armB <;> simp [Procedure.array, blake3RootCtrProc, places, argRegs, span, Kind.bytes])
          rcases harr.2.2.2 with h0 | hlo | hhi
          · omega
          · simp only [inStack] at hstk; omega
          · simp only [inStack] at hstk; omega
        · simp only [blake3RootCtrProc, List.mem_singleton] at hk; subst hk
          have h1 : (blake3RootCtrProc needs kRoot kTop).holds armB s 1 (s.reg ((argRegs armB)[2]!) + j) :=
            ⟨s.reg ((argRegs armB)[2]!), 32, by
              cases armB <;> simp [Procedure.array, blake3RootCtrProc, places, argRegs, span, Kind.bytes],
              by omega, by omega⟩
          have hap := hcalledB.apart 4 (by simp [blake3RootCtrProc]) 1 (by decide) _ hhold h1
          simp [Procedure.mayShare, blake3RootCtrProc] at hap
      exact hret.2.2.2.2 (s.reg ((argRegs armB)[2]!) + j) (harmB ▸ hnotW)
    simp only [memWords]
    apply List.map_congr_left
    intro i hi
    have hi8 : i < 8 := List.mem_range.mp hi
    congr 1
    simp only [Ode.load, Nat.add_assoc]
    rw [hbyte (i * 4) (by omega), hbyte (i * 4 + 1) (by omega),
        hbyte (i * 4 + 2) (by omega), hbyte (i * 4 + 3) (by omega)]
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      E = { params := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                       (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                       Val.int (s.reg r3 % 18446744073709551616 : Nat),
                       Val.int (s.reg r4 % 256 : Nat),
                       (Kind.unsigned 4).inMemory s.mem (s.reg r5) 26],
            old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                    (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                    Val.int (s.reg r3 % 18446744073709551616 : Nat),
                    Val.int (s.reg r4 % 256 : Nat),
                    (Kind.unsigned 4).inMemory s.mem (s.reg r5) 26] } →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8,
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        Val.int (s.reg r4 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r5) 26],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     Val.int (s.reg r4 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r5) 26] } →
      memWords s'.mem (s.reg r5) 26 =
        nodeWords (Blake3.tree ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
          (UInt8.ofNat (s.reg r4)).toUInt32
          (allChunksAt ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
            (UInt8.ofNat (s.reg r4)).toUInt32 (UInt64.ofNat (s.reg r3)).toNat
            (memBytes s.mem (s.reg r0) (s.reg r1)))) := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hE hEa
    have hsrcS : memBytes s'.mem (s.reg r0) (s.reg r1) = memBytes s.mem (s.reg r0) (s.reg r1) := by
      rw [← hr0, ← hr1]; exact hsrcSame armB harmB
    have hkeyS : memWords s'.mem (s.reg r2) 8 = memWords s.mem (s.reg r2) 8 := by
      rw [← hr2]; exact hkeySame armB harmB
    let srcL : List UInt8 := memBytes s.mem (s.reg r0) (s.reg r1)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
    let bCtr : UInt64 := UInt64.ofNat (s.reg r3)
    let flg : UInt8 := UInt8.ofNat (s.reg r4)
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
    have hctrP : Has a.definitions Ea (.param 2) (.int bCtr.toNat) :=
      Has.param (E := Ea) (k := 2) (by rw [hEa]; simp [bCtr])
    have hflgP : Has a.definitions Ea (.param 3) (valU8 flg) :=
      Has.param (E := Ea) (k := 3) (by rw [hEa]; simp [valU8, flg])
    have hdstP : Has a.definitions Ea (.param 4) (valWords (memWords s'.mem (s.reg r5) 26)) :=
      Has.param (E := Ea) (k := 4) (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, inMemory_u32])
    have hrhs := hEval keyVec srcL bCtr flg hsrcLen hsrcP hkeyP hctrP hflgP
    have hcmp : Has a.definitions Ea
        (.op .eq (.param 4) (.use kRoot (exprCons [
          .param 1, .param 0, .len (.param 0),
          .use kTop (exprCons [.len (.param 0)]), .param 2, .param 3])))
        (.bool (decide (valWords (memWords s'.mem (s.reg r5) 26) =
          valWords (nodeWords (Blake3.tree keyVec flg.toUInt32 (allChunksAt keyVec flg.toUInt32 bCtr.toNat srcL)))))) :=
      hdstP.op hrhs (by simp [Op.apply])
    have hbool := Has.unique htrue hcmp
    injection hbool with hb
    have hvalEq : valWords (memWords s'.mem (s.reg r5) 26) =
        valWords (nodeWords (Blake3.tree keyVec flg.toUInt32 (allChunksAt keyVec flg.toUInt32 bCtr.toNat srcL))) :=
      of_decide_eq_true hb.symm
    unfold valWords at hvalEq; injection hvalEq with hl; exact valWords_inj hl
  have hvalBefore := hcalled.values
  dsimp only [arm] at hvalBefore ⊢
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · rw [harmB] at hafter hvalBefore
    simp [Procedure.after, Procedure.before, blake3RootCtrProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter hvalBefore
    exact hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl hvalBefore.symm hafter.symm
  · rw [harmB] at hafter hvalBefore
    simp [Procedure.after, Procedure.before, blake3RootCtrProc, places, argRegs, valueAt, Kind.ofRegister, Procedure.returned] at hafter hvalBefore
    exact hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl hvalBefore.symm hafter.symm

/-- **End-to-end machine-code soundness for arbitrary-counter `blake3_root_avx512`**:
    any x86-64 AVX-512 object file accepted by `Accord.verify` for `blake3_root_avx512`
    writes the exact 26-word `Blake3.Node` root of `Blake3.tree` starting at any
    `start_ctr < 2^64 - 2^62` for every message `< 2^62` bytes (at `start_ctr = 0`, yielding
    exact `Blake3.blake3` extended output for any output length via `blake3_output_of_nodeWords`;
    for `len > 1024`, words `[8..16]` and `[16..24]` are the left and right child subtree CVs). -/
theorem blake3_root_avx512_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kP8 kP16 kRed4 kB4 kS4 kC4 kO4 kSub4 kB16 kS16 kC16 kO16 kSub16
     kB32 kS32 kC32 kO32 kSub32 kTree kTop
     kRp kRcw kRcb kRChunk kRed4R kSub4R kSub16R kSub32R kRoot : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3RootCtrProc needs kRoot kTop)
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
    (hTree : a.definitions[kTree]? = some (treeAtCtrAvx512Def kChunk kParent kSub4 kSub16 kSub32 kTree))
    (hTop : a.definitions[kTop]? = some topLimitAvx512Def)
    (hRp : a.definitions[kRp]? = some rootParentDef)
    (hRcw : a.definitions[kRcw]? = some rootChunkWordsDef)
    (hRcb : a.definitions[kRcb]? = some (rootChunkBlkDef kRcw kLe32))
    (hRChunk : a.definitions[kRChunk]? = some (rootChunkCtrDef kRcw kRcb kPadWs kChain))
    (hRed4R : a.definitions[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hSub4R : a.definitions[kSub4R]? = some (sub4RootCtrDef kRed4R kO4))
    (hSub16R : a.definitions[kSub16R]? = some (sub16RootCtrDef kRed4R kP4 kP8 kO16))
    (hSub32R : a.definitions[kSub32R]? = some (sub32RootCtrDef kRed4R kP4 kP8 kP16 kO32))
    (hRoot : a.definitions[kRoot]? = some (rootAtCtrAvx512Def kRChunk kRp kSub4R kSub16R kSub32R kTree kRoot)) :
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
              let baseCtr := UInt64.ofNat (s.reg (r[3]!))
              let flags := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 26 =
                nodeWords (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src))) s := by
  refine blake3_root_verified_of accepted hproc fun {E} key src baseCtr flags hlen hSrc hKey hCtr hFlg => ?_
  have hlenP : Has a.definitions E (.len (.param 0)) (.int src.length) := by simpa [valBytes] using hSrc.len
  obtain ⟨lim, hLim, hPow, h0, hnz⟩ := topLimitAvx512_has hTop src.length hlen hlenP
  have ht := rootAtCtrAvx512_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk hParent
    hP4 hP8 hP16 hRed4 hB4 hS4 hC4 hO4 hSub4 hB16 hS16 hC16 hO16 hSub16 hB32 hS32 hC32 hO32 hSub32 hTree
    hRp hRcw hRcb hRChunk hRed4R hSub4R hSub16R hSub32R hRoot
    key src baseCtr flags lim hPow h0 hnz hKey hSrc hlenP hLim hCtr hFlg
  have hsz : (allChunksAt key flags.toUInt32 baseCtr.toNat src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunksAt]
  simpa [Blake3.tree, hsz] using ht

/-- **End-to-end machine-code soundness for arbitrary-counter AArch64 `blake3_root_sha3` and `blake3_root_neon`**. -/
theorem blake3_root_arm64_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCw kCv kPadB kPadW kPadWs kChain kChunk kParent
     kP4 kRed4 kB4 kS4 kC4 kO4 kSub4 kB8 kS8 kC8 kO8 kSub8 kTree kTop
     kRp kRcw kRcb kRChunk kRed4R kSub4R kSub8R kRoot : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = blake3RootCtrProc needs kRoot kTop)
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
    (hTree : a.definitions[kTree]? = some (treeAtCtrArm64Def kChunk kParent kSub4 kSub8 kTree))
    (hTop : a.definitions[kTop]? = some topLimitArm64Def)
    (hRp : a.definitions[kRp]? = some rootParentDef)
    (hRcw : a.definitions[kRcw]? = some rootChunkWordsDef)
    (hRcb : a.definitions[kRcb]? = some (rootChunkBlkDef kRcw kLe32))
    (hRChunk : a.definitions[kRChunk]? = some (rootChunkCtrDef kRcw kRcb kPadWs kChain))
    (hRed4R : a.definitions[kRed4R]? = some (reduce4RootDef kRp kParent))
    (hSub4R : a.definitions[kSub4R]? = some (sub4RootCtrDef kRed4R kO4))
    (hSub8R : a.definitions[kSub8R]? = some (sub8RootCtrDef kRed4R kP4 kO8))
    (hRoot : a.definitions[kRoot]? = some (rootAtCtrArm64Def kRChunk kRp kSub4R kSub8R kTree kRoot)) :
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
              let baseCtr := UInt64.ofNat (s.reg (r[3]!))
              let flags := UInt8.ofNat (s.reg (r[4]!))
              memWords s'.mem (s.reg (r[5]!)) 26 =
                nodeWords (Blake3.tree key flags.toUInt32 (allChunksAt key flags.toUInt32 baseCtr.toNat src))) s := by
  refine blake3_root_verified_of accepted hproc fun {E} key src baseCtr flags hlen hSrc hKey hCtr hFlg => ?_
  have hlenP : Has a.definitions E (.len (.param 0)) (.int src.length) := by simpa [valBytes] using hSrc.len
  obtain ⟨lim, hLim, hPow, h0, hnz⟩ := topLimitArm64_has hTop src.length hlen hlenP
  have ht := rootAtCtrArm64_has hRotr hLe32 hG hRound hPerm hCw hCv hPadB hPadW hPadWs hChain hChunk hParent
    hP4 hRed4 hB4 hS4 hC4 hO4 hSub4 hB8 hS8 hC8 hO8 hSub8 hTree
    hRp hRcw hRcb hRChunk hRed4R hSub4R hSub8R hRoot
    key src baseCtr flags lim hPow h0 hnz hKey hSrc hlenP hLim hCtr hFlg
  have hsz : (allChunksAt key flags.toUInt32 baseCtr.toNat src).size = max 1 ((src.length + 1023) / 1024) := by
    simp [allChunksAt]
  simpa [Blake3.tree, hsz] using ht

/-! ### Arbitrary-count single-block batch (`blake3_many_blk_{avx512,neon}`) -/

private theorem foldr_both_eq_true : ∀ (l : List (Option Val)),
    l.foldr Accord.both (some (.bool true)) = some (.bool true) →
    ∀ x ∈ l, x = some (.bool true)
  | [], _, _, h => by simp at h
  | a :: t, h, x, hx => by
    simp only [List.foldr, Accord.both] at h
    split at h <;> simp at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · rfl
    · exact foldr_both_eq_true t (by assumption) x hxt

private theorem has_through_all_mem {defs : List Definition} {E : Env} {l body : Expr} {xs : List Val}
    (hall : Has defs E (.through .all l body) (.bool true))
    (hl : Has defs E l (.list xs)) :
    ∀ v ∈ xs, Has defs { E with vars := E.vars ++ [v] } body (.bool true) := by
  intro v hv
  obtain ⟨f1, h1⟩ := hall
  obtain ⟨f2, h2⟩ := hl
  have h1' := eval_mono (Nat.le_max_left f1 (f2 + 1)) h1
  let f := max f1 (f2 + 1)
  have hf : f = (f - 1) + 1 := by omega
  have h1s : eval defs ((f - 1) + 1) E (.through .all l body) = some (.bool true) := by
    simpa [f, ← hf] using h1'
  simp only [eval] at h1s
  have h2m : eval defs (f - 1) E l = some (.list xs) := eval_mono (by omega) h2
  rw [h2m] at h1s
  simp only [Through.apply] at h1s
  have hmem := foldr_both_eq_true _ h1s _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  exact ⟨f - 1, hmem⟩

/-- Canonical contract of `blake3_many_blk_{avx512,neon}`:
    hashes `len(dst) / 8` independent 64-byte blocks with `block_len = len_flags mod 256`
    (`<= 64`), `counter = 0`, and `flags = (len_flags div 256) mod 256` in one verified binary. -/
def manyBlkProc (stack : Nat) (needs : List String) (kCv : Nat) : Procedure where
  takes := [.list none (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 8, .list none (.unsigned 4)]
  requires := [
    .op .eq (.op .mod (.len (.param 3)) (.num 8)) (.num 0),
    .op .le (.op .mod (.param 2) (.num 256)) (.num 64),
    .op .eq (.len (.param 0)) (.op .mul (.num 64) (.op .div (.len (.param 3)) (.num 8)))
  ]
  mayChange := [3]
  mayReveal := some [.len (.param 0), .len (.param 3), .param 2]
  stack := stackExpr stack
  needs := needs
  ensures := [.through .all (.op .range (.num 0) (.len (.param 3)))
    (.op .eq (.index (.param 3) (.var 0))
      (.index (.use kCv (exprCons [
        .param 1,
        .index (.param 0) (.op .range
          (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
          (.op .add (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.num 64))),
        .op .mod (.param 2) (.num 256),
        .num 0,
        .op .mod (.op .div (.param 2) (.num 256)) (.num 256)
      ])) (.op .mod (.var 0) (.num 8))))]

/-- **Machine-code soundness for `blake3_many_blk_{avx512,neon}`**:
    any object file accepted by `Accord.verify` for `manyBlkProc` writes `len(dst) / 8`
    independent 8-word chaining values matching `Blake3.BLAKE3_COMPRESS` from `Blake3Spec.lean`
    with `counter = 0`, `block_len = len_flags mod 256`, and `flags = (len_flags div 256) mod 256`. -/
theorem blake3_many_blk_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {stack : Nat} {needs : List String} {kRotr kLe32 kG kRound kPerm kCv : Nat}
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = manyBlkProc stack needs kCv)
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
              let src := memBytes s.mem (s.reg (r[0]!)) (s.reg (r[1]!))
              let key : Vector UInt32 8 := ⟨(memWords s.mem (s.reg (r[2]!)) 8).toArray, by simp [memWords]⟩
              let lf := s.reg (r[3]!)
              let blen := UInt8.ofNat (lf % 256)
              let flg := UInt8.ofNat ((lf / 256) % 256)
              let nwords := s.reg (r[5]!)
              memWords s'.mem (s.reg (r[4]!)) nwords =
                (List.range nwords).map fun k =>
                  let blk := (src.drop (64 * (k / 8))).take 64
                  (Blake3.BLAKE3_COMPRESS key (Blake3.wordsLE ⟨blk.toArray⟩ 0 16)
                    0 blen.toUInt32 flg.toUInt32)[k % 8]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem := heall _ (List.mem_cons_self (a := (manyBlkProc stack needs kCv).ensures[0]!))
  have hnotW01 : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      (∀ i < s.reg ((argRegs armB)[1]!), ¬ (manyBlkProc stack needs kCv).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i)) ∧
      (∀ i < 32, ¬ (manyBlkProc stack needs kCv).mayWrite armB n s (s.reg ((argRegs armB)[2]!) + i)) := by
    intro armB harmB
    have hcalledB : (manyBlkProc stack needs kCv).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    constructor
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 none (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) rfl (by
          cases armB <;> simp [Procedure.array, manyBlkProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [manyBlkProc, List.mem_singleton] at hk; subst hk
        have h0 : (manyBlkProc stack needs kCv).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), s.reg ((argRegs armB)[1]!), by
            cases armB <;> simp [Procedure.array, manyBlkProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [manyBlkProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, manyBlkProc] at hap
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[2]!)) 32 rfl (by
          cases armB <;> simp [Procedure.array, manyBlkProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [manyBlkProc, List.mem_singleton] at hk; subst hk
        have h1 : (manyBlkProc stack needs kCv).holds armB s 1 (s.reg ((argRegs armB)[2]!) + i) :=
          ⟨s.reg ((argRegs armB)[2]!), 32, by
            cases armB <;> simp [Procedure.array, manyBlkProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [manyBlkProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, manyBlkProc] at hap
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8,
                        Val.int (s.reg r3 % 18446744073709551616 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (s.reg r5)],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                     Val.int (s.reg r3 % 18446744073709551616 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r4) (s.reg r5)] } →
      memWords s'.mem (s.reg r4) (s.reg r5) =
        (List.range (s.reg r5)).map fun k =>
          let blk := ((memBytes s.mem (s.reg r0) (s.reg r1)).drop (64 * (k / 8))).take 64
          (Blake3.BLAKE3_COMPRESS ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
            (Blake3.wordsLE ⟨blk.toArray⟩ 0 16)
            0 (UInt8.ofNat (s.reg r3 % 256)).toUInt32 (UInt8.ofNat ((s.reg r3 / 256) % 256)).toUInt32)[k % 8]! := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hEa
    have hcalledB : (manyBlkProc stack needs kCv).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hlenEq : s.reg r1 = 64 * (s.reg r5 / 8) ∧ s.reg r5 % 8 = 0 := by
      have hbefore := hcalledB.values
      have hE : E.params = [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                            (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                            Val.int (s.reg r3 % 18446744073709551616 : Nat),
                            (Kind.unsigned 4).inMemory s.mem (s.reg r4) (s.reg r5)] := by
        cases armB <;> simp [Procedure.before, manyBlkProc, places, argRegs, valueAt, Kind.ofRegister] at hbefore hr0 hr1 hr2 hr3 hr4 hr5 <;>
          subst hr0 hr1 hr2 hr3 hr4 hr5 <;> rw [← hbefore] <;> simp
      have hP0 : Has a.definitions E (.param 0) (valBytes (memBytes s.mem (s.reg r0) (s.reg r1))) :=
        Has.param (by rw [hE]; simp [inMemory_u8])
      have hP3 : Has a.definitions E (.param 3) (valWords (memWords s.mem (s.reg r4) (s.reg r5))) :=
        Has.param (by rw [hE]; simp [inMemory_u32])
      have hlen0 : Has a.definitions E (.len (.param 0)) (.int (s.reg r1)) := by
        simpa [valBytes, memBytes] using hP0.len
      have hlen3 : Has a.definitions E (.len (.param 3)) (.int (s.reg r5)) := by
        simpa [valWords, memWords] using hP3.len
      have hmod8 : Has a.definitions E (.op .mod (.len (.param 3)) (.num 8)) (.int (s.reg r5 % 8 : Nat)) :=
        hlen3.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
      have hreq1 := hcalledB.requires _ List.mem_cons_self
      have heq1 := Has.unique hreq1 (hmod8.op (o := .eq) (Has.num 0) rfl)
      injection heq1 with hd1
      have hmod0 : s.reg r5 % 8 = 0 := by
        have hv : Val.int (s.reg r5 % 8 : Nat) = Val.int 0 := of_decide_eq_true hd1.symm
        injection hv with hi; omega
      have hdiv8 : Has a.definitions E (.op .div (.len (.param 3)) (.num 8)) (.int (s.reg r5 / 8 : Nat)) :=
        hlen3.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
      have hmul64 : Has a.definitions E (.op .mul (.num 64) (.op .div (.len (.param 3)) (.num 8))) (.int (64 * (s.reg r5 / 8) : Nat)) :=
        (Has.num 64).op hdiv8 (by simp only [Op.apply]; norm_cast)
      have hreq2 := hcalledB.requires _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have heq2 := Has.unique hreq2 (hlen0.op (o := .eq) hmul64 rfl)
      injection heq2 with hd2
      have hlen64 : s.reg r1 = 64 * (s.reg r5 / 8) := by
        have hv : Val.int (s.reg r1) = Val.int (64 * (s.reg r5 / 8) : Nat) := of_decide_eq_true hd2.symm
        injection hv with hi; omega
      exact ⟨hlen64, hmod0⟩
    obtain ⟨hnw0, hnw1⟩ := hnotW01 armB harmB
    have hsrcS : memBytes s'.mem (s.reg r0) (s.reg r1) = memBytes s.mem (s.reg r0) (s.reg r1) := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg r0 + i) (harmB ▸ hr0 ▸ hnw0 i (hr1 ▸ List.mem_range.mp hi))]
    have hkeyS : memWords s'.mem (s.reg r2) 8 = memWords s.mem (s.reg r2) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg r2 + (i * 4 + k)) = s.mem (s.reg r2 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg r2 + (i * 4 + k)) (harmB ▸ hr2 ▸ hnw1 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    let srcL := memBytes s.mem (s.reg r0) (s.reg r1)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
    have hsrcEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1) = valBytes srcL := by
      rw [inMemory_u8, hsrcS]
    have hkeyEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8 = valVec keyVec := by
      rw [inMemory_u32, hkeyS]; rfl
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (s.reg r5) = valWords (memWords s'.mem (s.reg r4) (s.reg r5)) :=
      inMemory_u32 s'.mem (s.reg r4) (s.reg r5)
    have hdstP : Has a.definitions Ea (.param 3) (valWords (memWords s'.mem (s.reg r4) (s.reg r5))) :=
      Has.param (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])
    have hlenDst : Has a.definitions Ea (.len (.param 3)) (.int (s.reg r5)) := by
      simpa [valWords, memWords] using hdstP.len
    have hrng := Has.range_zero hlenDst
    have hall := has_through_all_mem hmem hrng
    apply List.ext_getElem (by simp [memWords])
    intro k hk1 hk2
    have hkr : k < s.reg r5 := by simpa [memWords] using hk1
    have hvk := hall (.int k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hkr, rfl⟩)
    let Ek : Env := { Ea with vars := Ea.vars ++ [.int k] }
    have hvar : Has a.definitions Ek (.var 0) (.int k) := Has.var (by simp [Ek, hEa])
    have hdiv : Has a.definitions Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
    have hmod : Has a.definitions Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
      hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
    have hP0 : Has a.definitions Ek (.param 0) (valBytes srcL) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_zero, hsrcEq])
    have hP1 : Has a.definitions Ek (.param 1) (valVec keyVec) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hkeyEq])
    have hP2 : Has a.definitions Ek (.param 2) (.int (s.reg r3 % 2 ^ 64 : Nat)) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero])
    have hP3 : Has a.definitions Ek (.param 3) (valWords (memWords s'.mem (s.reg r4) (s.reg r5))) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])
    have hlhs : Has a.definitions Ek (.index (.param 3) (.var 0))
        (valU32 (memWords s'.mem (s.reg r4) (s.reg r5))[k]) := by
      refine hP3.index hvar ?_
      simp [Accord.element, hk1]
    have hlo : Has a.definitions Ek (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.int (64 * (k / 8) : Nat)) :=
      (Has.num 64).op hdiv (by simp only [Op.apply]; norm_cast)
    have hhi : Has a.definitions Ek (.op .add (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.num 64))
        (.int (64 * (k / 8) + 64 : Nat)) :=
      hlo.op (Has.num 64) (by simp only [Op.apply]; norm_cast)
    have hbound : 64 * (k / 8) + 64 ≤ srcL.length := by
      have : srcL.length = s.reg r1 := by simp [srcL, memBytes]
      omega
    have hblkRng : Has a.definitions Ek
        (.op .range (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
          (.op .add (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.num 64)))
        (.list ((List.range ((64 * (k / 8) + 64) - 64 * (k / 8))).map fun (t : Nat) => .int ((64 * (k / 8) : Nat) + t))) := by
      refine hlo.op hhi ?_
      simp only [Op.apply]
      have : ((64 * (k / 8) + 64 : Nat) : Int) - ((64 * (k / 8) : Nat) : Int) = (((64 * (k / 8) + 64) - 64 * (k / 8) : Nat) : Int) := by omega
      rw [this, Int.toNat_natCast]
    have hblk : Has a.definitions Ek
        (.index (.param 0) (.op .range (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
          (.op .add (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.num 64))))
        (valBytes ((srcL.drop (64 * (k / 8))).take 64)) := by
      have h := hP0.index hblkRng (slice_bytes (by omega) hbound)
      rwa [Nat.add_sub_cancel_left] at h
    have hblkLen : ((srcL.drop (64 * (k / 8))).take 64).length = 64 := by
      simp [List.length_take, List.length_drop]; omega
    have hblen : Has a.definitions Ek (.op .mod (.param 2) (.num 256)) (valU8 (UInt8.ofNat (s.reg r3 % 256))) := by
      refine hP2.op (Has.num 256) ?_
      simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]
      congr 2; simp
    have hflg : Has a.definitions Ek (.op .mod (.op .div (.param 2) (.num 256)) (.num 256))
        (valU8 (UInt8.ofNat ((s.reg r3 / 256) % 256))) := by
      have hd2 : Has a.definitions Ek (.op .div (.param 2) (.num 256)) (.int ((s.reg r3 % 2 ^ 64) / 256 : Nat)) :=
        hP2.op (Has.num 256) (by simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fdiv_nat])
      refine hd2.op (Has.num 256) ?_
      simp only [Op.apply, show (0 : Int) < (256 : Nat) by decide, ite_true, fmod_nat, valU8]
      congr 2
      have : ((s.reg r3 % 2 ^ 64) / 256) % 256 = (s.reg r3 / 256) % 256 := by omega
      simp [this]
    have hctr : Has a.definitions Ek (.num 0) (.int (0 : UInt64).toNat) := Has.num 0
    have hcv := compress_cv_has hRotr hLe32 hG hRound hPerm hCv
      keyVec hblkLen (UInt8.ofNat (s.reg r3 % 256)) 0 (UInt8.ofNat ((s.reg r3 / 256) % 256))
      hP1 hblk hblen hctr hflg
    have hrhs : Has a.definitions Ek
        (.index (.use kCv (exprCons [
          .param 1,
          .index (.param 0) (.op .range
            (.op .mul (.num 64) (.op .div (.var 0) (.num 8)))
            (.op .add (.op .mul (.num 64) (.op .div (.var 0) (.num 8))) (.num 64))),
          .op .mod (.param 2) (.num 256),
          .num 0,
          .op .mod (.op .div (.param 2) (.num 256)) (.num 256)
        ])) (.op .mod (.var 0) (.num 8)))
        (valU32 ((Blake3.BLAKE3_COMPRESS keyVec (Blake3.wordsLE ⟨((srcL.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
          0 (UInt8.ofNat (s.reg r3 % 256)).toUInt32 (UInt8.ofNat ((s.reg r3 / 256) % 256)).toUInt32)[k % 8]!)) := by
      refine hcv.index hmod ?_
      have hm16 : k % 8 < 16 := by omega
      simp [Accord.element, hm16, Blake3.first8, Blake3.lo]
      exact ⟨by omega, by omega, by congr 2⟩
    have heq := Has.unique hvk (hlhs.op (o := .eq) hrhs rfl)
    injection heq with hd
    have hveq : valU32 (memWords s'.mem (s.reg r4) (s.reg r5))[k] =
        valU32 ((Blake3.BLAKE3_COMPRESS keyVec (Blake3.wordsLE ⟨((srcL.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
          0 (UInt8.ofNat (s.reg r3 % 256)).toUInt32 (UInt8.ofNat ((s.reg r3 / 256) % 256)).toUInt32)[k % 8]!) :=
      of_decide_eq_true hd.symm
    have hw : (memWords s'.mem (s.reg r4) (s.reg r5))[k] =
        (Blake3.BLAKE3_COMPRESS keyVec (Blake3.wordsLE ⟨((srcL.drop (64 * (k / 8))).take 64).toArray⟩ 0 16)
          0 (UInt8.ofNat (s.reg r3 % 256)).toUInt32 (UInt8.ofNat ((s.reg r3 / 256) % 256)).toUInt32)[k % 8]! := by
      simp only [valU32] at hveq; injection hveq with hi; exact UInt32.toNat_inj.mp (by omega)
    simpa [List.getElem_map, List.getElem_range] using hw
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · simpa [arm, harmB, argRegs] using
      hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl (by
        simp [harmB, Procedure.after, Procedure.returned, manyBlkProc, places, argRegs, valueAt, Kind.ofRegister] at hafter
        exact hafter.symm)
  · simpa [arm, harmB, argRegs] using
      hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl (by
        simp [harmB, Procedure.after, Procedure.returned, manyBlkProc, places, argRegs, valueAt, Kind.ofRegister] at hafter
        exact hafter.symm)

/-! ### Arbitrary-count 1 KiB chunk-root batch (`blake3_many_chunk_roots_{avx512,neon}`) -/

/-- `chain_chunk1024`: fixed-1024-byte chunk chaining (without redundant `requires`). -/
def chainChunk1024Def (kCv kSelf : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 1024) (.unsigned 1), .int, .unsigned 8, .unsigned 1, .unsigned 1]
  body := .ite (.op .eq (.param 2) (.num 0)) (.param 0)
    (.use kCv (exprCons [
      .use kSelf (exprCons [.param 0, .param 1, .op .sub (.param 2) (.num 1), .param 3, .param 4, .param 5]),
      .index (.param 1) (.op .range (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.op .mul (.num 64) (.param 2))),
      .num 64,
      .param 3,
      .ite (.op .eq (.param 2) (.num 1)) (.param 4) (.param 5)
    ]))

/-- `chunk_root`: single 1 KiB chunk root at counter `0` (`CHUNK_START..CHUNK_END|ROOT`). -/
def chunkRootDef (kCv kChain : Nat) : Definition where
  params := [.list (some 8) (.unsigned 4), .list (some 1024) (.unsigned 1), .unsigned 1]
  names := [.use kCv (exprCons [
    .use kChain (exprCons [.param 0, .param 1, .num 15, .num 0, .op .bitor (.param 2) (.num 1), .param 2]),
    .index (.param 1) (.op .range (.num 960) (.num 1024)),
    .num 64,
    .num 0,
    .op .bitor (.param 2) (.num 10)
  ])]
  body := .list (exprCons [
    .index (.here 0) (.num 0), .index (.here 0) (.num 1),
    .index (.here 0) (.num 2), .index (.here 0) (.num 3),
    .index (.here 0) (.num 4), .index (.here 0) (.num 5),
    .index (.here 0) (.num 6), .index (.here 0) (.num 7)
  ])

private theorem chainSpec_succ_shift (key : Vector UInt32 8) (chunk : List UInt8) (t : UInt64) (f0 f1 : UInt8) :
    ∀ k : Nat,
      chainSpec key chunk (k + 1) t f0 f1 =
      chainSpec (Blake3.first8 (Blake3.BLAKE3_COMPRESS key
        (Blake3.wordsLE ⟨(chunk.take 64).toArray⟩ 0 16) t 64 f0.toUInt32))
        (chunk.drop 64) k t f1 f1
  | 0 => by simp [chainSpec]
  | k + 1 => by
    have hprev := chainSpec_succ_shift key chunk t f0 f1 k
    have hdrop : (chunk.drop 64).drop (64 * k) = chunk.drop (64 * (k + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    change Blake3.first8 (Blake3.BLAKE3_COMPRESS (chainSpec key chunk (k + 1) t f0 f1)
        (Blake3.wordsLE ⟨((chunk.drop (64 * (k + 1))).take 64).toArray⟩ 0 16) t 64 f1.toUInt32) =
      Blake3.first8 (Blake3.BLAKE3_COMPRESS
        (chainSpec (Blake3.first8 (Blake3.BLAKE3_COMPRESS key
          (Blake3.wordsLE ⟨(chunk.take 64).toArray⟩ 0 16) t 64 f0.toUInt32))
          (chunk.drop 64) k t f1 f1)
        (Blake3.wordsLE ⟨(((chunk.drop 64).drop (64 * k)).take 64).toArray⟩ 0 16) t 64
        (if k = 0 then f1 else f1).toUInt32)
    rw [hprev, hdrop]
    simp only [ite_self]

private theorem chain_chunk1024_has {defs : List Definition} {kRotr kLe32 kG kRound kPerm kCv kChain : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hChain : defs[kChain]? = some (chainChunk1024Def kCv kChain))
    (h : Vector UInt32 8) (chunk : List UInt8) (hLen : chunk.length = 1024) (t : UInt64) (f0 f1 : UInt8) :
    ∀ (k : Nat), 64 * k ≤ 1024 →
    ∀ {E : Env} {ecv esrc ek ectr ef0 ef1 : Expr},
    Has defs E ecv (valVec h) → Has defs E esrc (valBytes chunk) →
    Has defs E ek (.int k) → Has defs E ectr (.int t.toNat) →
    Has defs E ef0 (valU8 f0) → Has defs E ef1 (valU8 f1) →
    Has defs E (.use kChain (exprCons [ecv, esrc, ek, ectr, ef0, ef1]))
      (valVec (chainSpec h chunk k t f0 f1)) := by
  intro k
  induction k with
  | zero =>
    intro _ E ecv esrc ek ectr ef0 ef1 hcv hsrc hk ht hf0 hf1
    refine Has.use hChain (Has.cons hcv (Has.cons hsrc (Has.cons hk (Has.cons ht (Has.cons hf0 (Has.cons hf1 Has.nil)))))) rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainChunk1024Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec h
      · exact has_bytes_fixed hLen
      · simp [Kind.has]
      · exact has_u64 t
      · exact has_u8 f0
      · exact has_u8 f1
    · intro r hr; simp [chainChunk1024Def] at hr
    · simp only [chainChunk1024Def, chainSpec]
      have h0 : Has defs { params := [valVec h, valBytes chunk, .int 0, .int t.toNat, valU8 f0, valU8 f1] }
          (.op .eq (.param 2) (.num 0)) (.bool true) :=
        (Has.param rfl).op (Has.num 0) rfl
      exact Has.ite h0 (Has.param rfl)
  | succ k ih =>
    intro hkB E ecv esrc ek ectr ef0 ef1 hcv hsrc hk ht hf0 hf1
    refine Has.use hChain (Has.cons hcv (Has.cons hsrc (Has.cons hk (Has.cons ht (Has.cons hf0 (Has.cons hf1 Has.nil)))))) rfl ?_ ?_ ?_
    · intro p hp
      simp only [chainChunk1024Def, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact has_vec h
      · exact has_bytes_fixed hLen
      · simp [Kind.has]
      · exact has_u64 t
      · exact has_u8 f0
      · exact has_u8 f1
    · intro r hr; simp [chainChunk1024Def] at hr
    · let E0 : Env := { params := [valVec h, valBytes chunk, .int (k + 1 : Nat), .int t.toNat, valU8 f0, valU8 f1] }
      have hP0 : Has defs E0 (.param 0) (valVec h) := Has.param rfl
      have hP1 : Has defs E0 (.param 1) (valBytes chunk) := Has.param rfl
      have hP2 : Has defs E0 (.param 2) (.int (k + 1 : Nat)) := Has.param rfl
      have hP3 : Has defs E0 (.param 3) (.int t.toNat) := Has.param rfl
      have hP4 : Has defs E0 (.param 4) (valU8 f0) := Has.param rfl
      have hP5 : Has defs E0 (.param 5) (valU8 f1) := Has.param rfl
      have hne0 : Has defs E0 (.op .eq (.param 2) (.num 0)) (.bool false) :=
        hP2.op (Has.num 0) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h; omega)])
      dsimp only [chainChunk1024Def]
      refine Has.ite hne0 ?_
      have hsub : Has defs E0 (.op .sub (.param 2) (.num 1)) (.int k) :=
        hP2.op (Has.num 1) (by simp only [Op.apply]; congr 2; omega)
      have hprev := ih (by omega) hP0 hP1 hsub hP3 hP4 hP5
      have hlo : Has defs E0 (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.int (64 * k : Nat)) :=
        (Has.num 64).op hsub (by simp only [Op.apply]; norm_cast)
      have hhi : Has defs E0 (.op .mul (.num 64) (.param 2)) (.int (64 * (k + 1) : Nat)) :=
        (Has.num 64).op hP2 (by simp only [Op.apply]; norm_cast)
      have hrng : Has defs E0 (.op .range (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.op .mul (.num 64) (.param 2)))
          (.list ((List.range (64 * (k + 1) - 64 * k)).map fun (t : Nat) => .int ((64 * k : Nat) + t))) := by
        refine hlo.op hhi ?_
        simp only [Op.apply]
        have : ((64 * (k + 1) : Nat) : Int) - ((64 * k : Nat) : Int) = ((64 * (k + 1) - 64 * k : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      have hblk : Has defs E0 (.index (.param 1) (.op .range (.op .mul (.num 64) (.op .sub (.param 2) (.num 1))) (.op .mul (.num 64) (.param 2))))
          (valBytes ((chunk.drop (64 * k)).take 64)) := by
        have h := hP1.index hrng (slice_bytes (by omega) (by omega))
        simpa [show 64 * (k + 1) - 64 * k = 64 by omega] using h
      have hblkLen : ((chunk.drop (64 * k)).take 64).length = 64 := by
        simp [List.length_take, List.length_drop, hLen]; omega
      have hflg : Has defs E0 (.ite (.op .eq (.param 2) (.num 1)) (.param 4) (.param 5))
          (valU8 (if k = 0 then f0 else f1)) := by
        by_cases hk0 : k = 0
        · subst hk0
          have heq1 : Has defs E0 (.op .eq (.param 2) (.num 1)) (.bool true) :=
            hP2.op (Has.num 1) rfl
          simpa using Has.ite heq1 hP4
        · have hne1 : Has defs E0 (.op .eq (.param 2) (.num 1)) (.bool false) :=
            hP2.op (Has.num 1) (by simp only [Op.apply]; rw [decide_eq_false (by intro h; injection h; omega)])
          simpa [hk0] using Has.ite hne1 hP5
      have hcv := compress_cv_has hRotr hLe32 hG hRound hPerm hCv
        (chainSpec h chunk k t f0 f1) hblkLen 64 t (if k = 0 then f0 else f1)
        hprev hblk (Has.num 64) hP3 hflg
      exact hcv

private theorem valVec_eq_list8 (v : Vector UInt32 8) :
    valVec v = .list [valU32 v[0], valU32 v[1], valU32 v[2], valU32 v[3],
                      valU32 v[4], valU32 v[5], valU32 v[6], valU32 v[7]] := by
  simp only [valVec, valWords]; congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi8 : i < 8 := by simpa using hi1
  match i, hi8 with
  | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp
  | 4, _ => simp | 5, _ => simp | 6, _ => simp | 7, _ => simp

private theorem chunkRoot_has {defs : List Definition} {kRotr kLe32 kG kRound kPerm kCv kChain kRoot : Nat}
    (hRotr : defs[kRotr]? = some rotr32Def) (hLe32 : defs[kLe32]? = some le32Def)
    (hG : defs[kG]? = some (gDef kRotr)) (hRound : defs[kRound]? = some (roundDef kG))
    (hPerm : defs[kPerm]? = some permuteDef) (hCv : defs[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hChain : defs[kChain]? = some (chainChunk1024Def kCv kChain))
    (hRoot : defs[kRoot]? = some (chunkRootDef kCv kChain))
    (key : Vector UInt32 8) (chunk : List UInt8) (hLen : chunk.length = 1024) (flg : UInt8)
    {E : Env} {eKey eChunk eFlg : Expr}
    (hKey : Has defs E eKey (valVec key)) (hChunk : Has defs E eChunk (valBytes chunk))
    (hFlg : Has defs E eFlg (valU8 flg)) :
    Has defs E (.use kRoot (exprCons [eKey, eChunk, eFlg]))
      (valVec (chunkRootSpec key chunk flg)) := by
  refine Has.use hRoot (Has.cons hKey (Has.cons hChunk (Has.cons hFlg Has.nil))) rfl ?_ ?_ ?_
  · intro p hp
    simp only [chunkRootDef, List.zip, List.zipWith, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact has_vec key
    · exact has_bytes_fixed hLen
    · exact has_u8 flg
  · intro r hr; simp [chunkRootDef] at hr
  · let E0 : Env := { params := [valVec key, valBytes chunk, valU8 flg], names := (chunkRootDef kCv kChain).names }
    have hP0 : Has defs E0 (.param 0) (valVec key) := Has.param rfl
    have hP1 : Has defs E0 (.param 1) (valBytes chunk) := Has.param rfl
    have hP2 : Has defs E0 (.param 2) (valU8 flg) := Has.param rfl
    have hf1 : Has defs E0 (.op .bitor (.param 2) (.num 1)) (valU8 (flg ||| 1)) := by
      refine hP2.op (Has.num 1) ?_
      simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, show (0 : Int) ≤ (1 : Nat) by omega, and_self, ite_true, Int.toNat_natCast, UInt8.toNat_or]
      rfl
    have hf10 : Has defs E0 (.op .bitor (.param 2) (.num 10)) (valU8 (flg ||| 10)) := by
      refine hP2.op (Has.num 10) ?_
      simp only [Op.apply, valU8, show (0 : Int) ≤ flg.toNat by omega, show (0 : Int) ≤ (10 : Nat) by omega, and_self, ite_true, Int.toNat_natCast, UInt8.toNat_or]
      rfl
    have hch15 := chain_chunk1024_has hRotr hLe32 hG hRound hPerm hCv hChain
      key chunk hLen 0 (flg ||| 1) flg 15 (by omega) hP0 hP1 (Has.num 15) (Has.num 0) hf1 hP2
    have hrng : Has defs E0 (.op .range (.num 960) (.num 1024))
        (.list ((List.range (1024 - 960)).map fun (t : Nat) => .int ((960 : Nat) + t))) :=
      (Has.num 960).op (Has.num 1024) (by simp [Op.apply])
    have hblk : Has defs E0 (.index (.param 1) (.op .range (.num 960) (.num 1024)))
        (valBytes ((chunk.drop 960).take 64)) := by
      simpa using hP1.index hrng (slice_bytes (by omega) (by omega))
    have hblkLen : ((chunk.drop 960).take 64).length = 64 := by
      simp [List.length_take, List.length_drop, hLen]
    have hc : Has defs E0 (chunkRootDef kCv kChain).names[0]! (valVec (chunkRootSpec key chunk flg)) := by
      have h := compress_cv_has hRotr hLe32 hG hRound hPerm hCv
        (chainSpec key chunk 15 0 (flg ||| 1) flg) hblkLen 64 0 (flg ||| 10)
        hch15 hblk (Has.num 64) (Has.num 0) hf10
      have hsh := chainSpec_succ_shift key chunk 0 (flg ||| 1) flg 14
      simpa [chunkRootDef, chunkRootSpec, hsh] using h
    have hhere : Has defs E0 (.here 0) (valVec (chunkRootSpec key chunk flg)) :=
      Has.here rfl hc
    generalize hr : chunkRootSpec key chunk flg = r at hhere ⊢
    have hel : ∀ i : Nat, (hi : i < 8) → Has defs E0 (.index (.here 0) (.num i))
        (valU32 r[i]) := by
      intro i hi
      refine hhere.index (Has.num i) ?_
      simp [Accord.element, hi]
    dsimp only [chunkRootDef]
    rw [valVec_eq_list8 r]
    exact Has.list (Has.cons (hel 0 (by decide)) (Has.cons (hel 1 (by decide))
      (Has.cons (hel 2 (by decide)) (Has.cons (hel 3 (by decide))
      (Has.cons (hel 4 (by decide)) (Has.cons (hel 5 (by decide))
      (Has.cons (hel 6 (by decide)) (Has.cons (hel 7 (by decide)) Has.nil))))))))

/-- Canonical contract of `blake3_many_chunk_roots_{avx512,neon}` (`w = 16` or `w = 8`):
    hashes `len(dst) / 8` independent 1 KiB chunks (`counter = 0`, `CHUNK_START..CHUNK_END|ROOT`)
    in one verified binary. -/
def manyChunkRootsProc (w : Nat) (stack : Nat) (needs : List String) (kOut kRoot : Nat) : Procedure where
  takes := [.list none (.unsigned 1), .list (some 8) (.unsigned 4), .unsigned 1, .list none (.unsigned 4)]
  requires := [
    .op .eq (.op .mod (.len (.param 3)) (.num 8)) (.num 0),
    .op .eq (.len (.param 0)) (.op .mul (.num 1024) (.op .div (.len (.param 3)) (.num 8)))
  ]
  mayChange := [3]
  mayReveal := some [.len (.param 0), .len (.param 3), .param 2]
  stack := stackExpr stack
  needs := needs
  ensures := [
    .through .all
      (.op .range
        (.op .mul (.num (8 * w)) (.op .div (.len (.param 3)) (.num (8 * w))))
        (.len (.param 3)))
      (.op .eq (.index (.param 3) (.var 0))
        (.index (.use kRoot (exprCons [
          .param 1,
          .index (.param 0) (.op .range
            (.op .mul (.num 1024) (.op .div (.var 0) (.num 8)))
            (.op .add (.op .mul (.num 1024) (.op .div (.var 0) (.num 8))) (.num 1024))),
          .param 2
        ])) (.op .mod (.var 0) (.num 8)))),
    .through .all
      (.op .range (.num 0)
        (.op .mul (.num (8 * w)) (.op .div (.len (.param 3)) (.num (8 * w)))))
      (.op .eq (.index (.param 3) (.var 0))
        (.index (.use kOut (exprCons [
          .param 1,
          .index (.param 0) (.op .range
            (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w))))
            (.op .add (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w)))) (.num (1024 * w)))),
          .param 2
        ])) (.op .mod (.var 0) (.num (8 * w)))))
  ]

/-- **Machine-code soundness for `blake3_many_chunk_roots_{avx512,neon}`** (`w = 16` or `w = 8`):
    any object file accepted by `Accord.verify` for `manyChunkRootsProc` writes `len(dst) / 8`
    independent 1 KiB chunk roots matching `chunkRootSpec` (16-block `Blake3.BLAKE3_COMPRESS`
    at counter `0` with `CHUNK_START..CHUNK_END|ROOT`) from `Blake3Spec.lean`. -/
theorem blake3_many_chunk_roots_verified {table : Ode.MachineTable} {id : String} {file : ByteArray} {a : Accepted}
    {w stack : Nat} {ord : Bool} {needs : List String}
    {kRotr kLe32 kG kRound kPerm kCv kBcast kStep kChainR kOut kChain1 kRoot : Nat}
    (hw : 0 < w)
    (accepted : Accord.verify table id file = .ok a)
    (hproc : a.contract = manyChunkRootsProc w stack needs kOut kRoot)
    (hRotr : a.definitions[kRotr]? = some rotr32Def)
    (hLe32 : a.definitions[kLe32]? = some le32Def)
    (hG : a.definitions[kG]? = some (gDef kRotr))
    (hRound : a.definitions[kRound]? = some (roundDef kG))
    (hPerm : a.definitions[kPerm]? = some permuteDef)
    (hCv : a.definitions[kCv]? = some (compressCvDef kLe32 kRound kPerm))
    (hBcast : a.definitions[kBcast]? = some (bcastDef w))
    (hStep : a.definitions[kStep]? = some (stepRDef w kCv))
    (hChainR : a.definitions[kChainR]? = some (chainRDef w kStep kChainR))
    (hOut : a.definitions[kOut]? = some (chunkRootsOutDef w ord kBcast kStep kChainR))
    (hChain1 : a.definitions[kChain1]? = some (chainChunk1024Def kCv kChain1))
    (hRoot : a.definitions[kRoot]? = some (chunkRootDef kCv kChain1)) :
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
              let flg := UInt8.ofNat (s.reg (r[3]!))
              let nwords := s.reg (r[5]!)
              memWords s'.mem (s.reg (r[4]!)) nwords =
                (List.range nwords).map fun k =>
                  let ch := (src.drop (1024 * (k / 8))).take 1024
                  (chunkRootSpec key ch flg)[k % 8]!) s := by
  intro arm world hlink
  obtain ⟨o, codes, _, harm, _, _, _, _, hkept⟩ := Accord.verify_sound accepted
  obtain ⟨q, hfind, hfits, _, hrun, _⟩ := hkept world hlink
  rw [← harm] at hrun
  refine ⟨q, hfind, hfits, fun s E n hcalled => ?_⟩
  obtain ⟨may, hread, hwrite, hplain⟩ := hrun s E n hcalled
  refine ⟨may, hread, hwrite, Ode.SoundFn.RunsPlain.weaken hplain fun s' ⟨hret, hens⟩ => ⟨hret, ?_⟩⟩
  obtain ⟨Ea, hafter, heall⟩ := hens
  rw [hproc] at hafter heall hret hcalled
  have hmem0 := heall _ List.mem_cons_self
  have hmem1 := heall _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnotW01 : ∀ (armB : Bool), (table.rows.any fun r => r.name == "svc0") = armB →
      (∀ i < s.reg ((argRegs armB)[1]!), ¬ (manyChunkRootsProc w stack needs kOut kRoot).mayWrite armB n s (s.reg ((argRegs armB)[0]!) + i)) ∧
      (∀ i < 32, ¬ (manyChunkRootsProc w stack needs kOut kRoot).mayWrite armB n s (s.reg ((argRegs armB)[2]!) + i)) := by
    intro armB harmB
    have hcalledB : (manyChunkRootsProc w stack needs kOut kRoot).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    constructor
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 0 none (.unsigned 1) (s.reg ((argRegs armB)[0]!)) (s.reg ((argRegs armB)[1]!)) rfl (by
          cases armB <;> simp [Procedure.array, manyChunkRootsProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [manyChunkRootsProc, List.mem_singleton] at hk; subst hk
        have h0 : (manyChunkRootsProc w stack needs kOut kRoot).holds armB s 0 (s.reg ((argRegs armB)[0]!) + i) :=
          ⟨s.reg ((argRegs armB)[0]!), s.reg ((argRegs armB)[1]!), by
            cases armB <;> simp [Procedure.array, manyChunkRootsProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [manyChunkRootsProc]) 0 (by decide) _ hhold h0
        simp [Procedure.mayShare, manyChunkRootsProc] at hap
    · intro i hi; rintro (hstk | ⟨k, hk, hhold⟩)
      · have harr := hcalledB.arrays 1 (some 8) (.unsigned 4) (s.reg ((argRegs armB)[2]!)) 32 rfl (by
          cases armB <;> simp [Procedure.array, manyChunkRootsProc, places, argRegs, span, Kind.bytes])
        rcases harr.2.2.2 with h0 | hlo | hhi <;> simp only [inStack] at hstk <;> omega
      · simp only [manyChunkRootsProc, List.mem_singleton] at hk; subst hk
        have h1 : (manyChunkRootsProc w stack needs kOut kRoot).holds armB s 1 (s.reg ((argRegs armB)[2]!) + i) :=
          ⟨s.reg ((argRegs armB)[2]!), 32, by
            cases armB <;> simp [Procedure.array, manyChunkRootsProc, places, argRegs, span, Kind.bytes], by omega, by omega⟩
        have hap := hcalledB.apart 3 (by simp [manyChunkRootsProc]) 1 (by decide) _ hhold h1
        simp [Procedure.mayShare, manyChunkRootsProc] at hap
  have hstep : ∀ (r0 r1 r2 r3 r4 r5 : Nat) (armB : Bool),
      (table.rows.any fun r => r.name == "svc0") = armB →
      (argRegs armB)[0]! = r0 → (argRegs armB)[1]! = r1 → (argRegs armB)[2]! = r2 →
      (argRegs armB)[3]! = r3 → (argRegs armB)[4]! = r4 → (argRegs armB)[5]! = r5 →
      Ea = { params := [(Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8,
                        Val.int (s.reg r3 % 256 : Nat),
                        (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (s.reg r5)],
             old := [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                     Val.int (s.reg r3 % 256 : Nat),
                     (Kind.unsigned 4).inMemory s.mem (s.reg r4) (s.reg r5)] } →
      memWords s'.mem (s.reg r4) (s.reg r5) =
        (List.range (s.reg r5)).map fun k =>
          let ch := ((memBytes s.mem (s.reg r0) (s.reg r1)).drop (1024 * (k / 8))).take 1024
          (chunkRootSpec ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩ ch (UInt8.ofNat (s.reg r3)))[k % 8]! := by
    intro r0 r1 r2 r3 r4 r5 armB harmB hr0 hr1 hr2 hr3 hr4 hr5 hEa
    have hcalledB : (manyChunkRootsProc w stack needs kOut kRoot).Called a.definitions armB q.base (Ode.InCode world) s E n := by
      simpa [arm, harmB] using hcalled
    have hlenEq : s.reg r1 = 1024 * (s.reg r5 / 8) ∧ s.reg r5 % 8 = 0 := by
      have hbefore := hcalledB.values
      have hE : E.params = [(Kind.unsigned 1).inMemory s.mem (s.reg r0) (s.reg r1),
                            (Kind.unsigned 4).inMemory s.mem (s.reg r2) 8,
                            Val.int (s.reg r3 % 256 : Nat),
                            (Kind.unsigned 4).inMemory s.mem (s.reg r4) (s.reg r5)] := by
        cases armB <;> simp [Procedure.before, manyChunkRootsProc, places, argRegs, valueAt, Kind.ofRegister] at hbefore hr0 hr1 hr2 hr3 hr4 hr5 <;>
          subst hr0 hr1 hr2 hr3 hr4 hr5 <;> rw [← hbefore] <;> simp
      have hP0 : Has a.definitions E (.param 0) (valBytes (memBytes s.mem (s.reg r0) (s.reg r1))) :=
        Has.param (by rw [hE]; simp [inMemory_u8])
      have hP3 : Has a.definitions E (.param 3) (valWords (memWords s.mem (s.reg r4) (s.reg r5))) :=
        Has.param (by rw [hE]; simp [inMemory_u32])
      have hlen0 : Has a.definitions E (.len (.param 0)) (.int (s.reg r1)) := by
        simpa [valBytes, memBytes] using hP0.len
      have hlen3 : Has a.definitions E (.len (.param 3)) (.int (s.reg r5)) := by
        simpa [valWords, memWords] using hP3.len
      have hmod8 : Has a.definitions E (.op .mod (.len (.param 3)) (.num 8)) (.int (s.reg r5 % 8 : Nat)) :=
        hlen3.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
      have hreq0 := hcalledB.requires _ List.mem_cons_self
      have heq0 := Has.unique hreq0 (hmod8.op (o := .eq) (Has.num 0) rfl)
      injection heq0 with hd0
      have hmod0 : s.reg r5 % 8 = 0 := by
        have hv : Val.int (s.reg r5 % 8 : Nat) = Val.int 0 := of_decide_eq_true hd0.symm
        injection hv with hi; omega
      have hdiv8 : Has a.definitions E (.op .div (.len (.param 3)) (.num 8)) (.int (s.reg r5 / 8 : Nat)) :=
        hlen3.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
      have hmul : Has a.definitions E (.op .mul (.num 1024) (.op .div (.len (.param 3)) (.num 8))) (.int (1024 * (s.reg r5 / 8) : Nat)) :=
        (Has.num 1024).op hdiv8 (by simp only [Op.apply]; norm_cast)
      have hreq1 := hcalledB.requires _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have heq1 := Has.unique hreq1 (hlen0.op (o := .eq) hmul rfl)
      injection heq1 with hd1
      have hlen1024 : s.reg r1 = 1024 * (s.reg r5 / 8) := by
        have hv : Val.int (s.reg r1) = Val.int (1024 * (s.reg r5 / 8) : Nat) := of_decide_eq_true hd1.symm
        injection hv with hi; omega
      exact ⟨hlen1024, hmod0⟩
    obtain ⟨hnw0, hnw1⟩ := hnotW01 armB harmB
    have hsrcS : memBytes s'.mem (s.reg r0) (s.reg r1) = memBytes s.mem (s.reg r0) (s.reg r1) := by
      simp only [memBytes]; apply List.map_congr_left; intro i hi
      rw [hret.2.2.2.2 (s.reg r0 + i) (harmB ▸ hr0 ▸ hnw0 i (hr1 ▸ List.mem_range.mp hi))]
    have hkeyS : memWords s'.mem (s.reg r2) 8 = memWords s.mem (s.reg r2) 8 := by
      simp only [memWords]; apply List.map_congr_left; intro i hi
      have hi8 : i < 8 := List.mem_range.mp hi
      congr 1; simp only [Ode.load]
      have hb : ∀ k < 4, s'.mem (s.reg r2 + (i * 4 + k)) = s.mem (s.reg r2 + (i * 4 + k)) := fun k hk =>
        hret.2.2.2.2 (s.reg r2 + (i * 4 + k)) (harmB ▸ hr2 ▸ hnw1 (i * 4 + k) (by omega))
      simp only [Nat.add_assoc]
      have hb0 := hb 0 (by omega); simp only [Nat.add_zero] at hb0
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    let srcL := memBytes s.mem (s.reg r0) (s.reg r1)
    let keyVec : Vector UInt32 8 := ⟨(memWords s.mem (s.reg r2) 8).toArray, by simp [memWords]⟩
    let flgU : UInt8 := UInt8.ofNat (s.reg r3)
    have hsrcEq : (Kind.unsigned 1).inMemory s'.mem (s.reg r0) (s.reg r1) = valBytes srcL := by
      rw [inMemory_u8, hsrcS]
    have hkeyEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r2) 8 = valVec keyVec := by
      rw [inMemory_u32, hkeyS]; rfl
    have hdstEq : (Kind.unsigned 4).inMemory s'.mem (s.reg r4) (s.reg r5) = valWords (memWords s'.mem (s.reg r4) (s.reg r5)) :=
      inMemory_u32 s'.mem (s.reg r4) (s.reg r5)
    have hdstP : Has a.definitions Ea (.param 3) (valWords (memWords s'.mem (s.reg r4) (s.reg r5))) :=
      Has.param (by rw [hEa]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])
    have hlenDst : Has a.definitions Ea (.len (.param 3)) (.int (s.reg r5)) := by
      simpa [valWords, memWords] using hdstP.len
    have hw8 : 0 < 8 * w := by omega
    have hdivW : Has a.definitions Ea (.op .div (.len (.param 3)) (.num (8 * w))) (.int (s.reg r5 / (8 * w) : Nat)) :=
      hlenDst.op (Has.num (8 * w)) (by simp only [Op.apply, show (0 : Int) < (8 * w : Nat) by omega, ite_true, fdiv_nat])
    have hcut : Has a.definitions Ea (.op .mul (.num (8 * w)) (.op .div (.len (.param 3)) (.num (8 * w))))
        (.int (8 * w * (s.reg r5 / (8 * w)) : Nat)) :=
      (Has.num (8 * w)).op hdivW (by simp only [Op.apply]; norm_cast)
    let cut := 8 * w * (s.reg r5 / (8 * w))
    have hcutLe : cut ≤ s.reg r5 := Nat.mul_div_le (s.reg r5) (8 * w)
    have hrngTail : Has a.definitions Ea
        (.op .range (.op .mul (.num (8 * w)) (.op .div (.len (.param 3)) (.num (8 * w)))) (.len (.param 3)))
        (.list ((List.range (s.reg r5 - cut)).map fun (t : Nat) => .int ((cut : Nat) + t))) := by
      refine hcut.op hlenDst ?_
      simp only [Op.apply]
      have : ((s.reg r5 : Nat) : Int) - ((cut : Nat) : Int) = ((s.reg r5 - cut : Nat) : Int) := by omega
      rw [this, Int.toNat_natCast]
    have hrngHead : Has a.definitions Ea
        (.op .range (.num 0) (.op .mul (.num (8 * w)) (.op .div (.len (.param 3)) (.num (8 * w)))))
        (.list ((List.range cut).map fun (t : Nat) => .int t)) := Has.range_zero hcut
    have hallTail := has_through_all_mem hmem0 hrngTail
    have hallHead := has_through_all_mem hmem1 hrngHead
    apply List.ext_getElem (by simp [memWords])
    intro k hk1 hk2
    have hkr : k < s.reg r5 := by simpa [memWords] using hk1
    let Ek : Env := { Ea with vars := Ea.vars ++ [.int k] }
    have hvar : Has a.definitions Ek (.var 0) (.int k) := Has.var (by simp [Ek, hEa])
    have hP0 : Has a.definitions Ek (.param 0) (valBytes srcL) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_zero, hsrcEq])
    have hP1 : Has a.definitions Ek (.param 1) (valVec keyVec) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hkeyEq])
    have hP2 : Has a.definitions Ek (.param 2) (valU8 flgU) := by
      have h : Has a.definitions Ek (.param 2) (.int (s.reg r3 % 256 : Nat)) :=
        Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero])
      simpa [valU8, flgU, UInt8.toNat_ofNat] using h
    have hP3 : Has a.definitions Ek (.param 3) (valWords (memWords s'.mem (s.reg r4) (s.reg r5))) :=
      Has.param (by simp only [Ek, hEa, List.getElem?_cons_succ, List.getElem?_cons_zero, hdstEq])
    have hlhs : Has a.definitions Ek (.index (.param 3) (.var 0))
        (valU32 (memWords s'.mem (s.reg r4) (s.reg r5))[k]) := by
      refine hP3.index hvar ?_; simp [Accord.element, hk1]
    by_cases hkc : k < cut
    · have hvk := hallHead (.int k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hkc, rfl⟩)
      have hdiv : Has a.definitions Ek (.op .div (.var 0) (.num (8 * w))) (.int (k / (8 * w) : Nat)) :=
        hvar.op (Has.num (8 * w)) (by simp only [Op.apply, show (0 : Int) < (8 * w : Nat) by omega, ite_true, fdiv_nat])
      have hmod : Has a.definitions Ek (.op .mod (.var 0) (.num (8 * w))) (.int (k % (8 * w) : Nat)) :=
        hvar.op (Has.num (8 * w)) (by simp only [Op.apply, show (0 : Int) < (8 * w : Nat) by omega, ite_true, fmod_nat])
      have hlo : Has a.definitions Ek (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w))))
          (.int (1024 * w * (k / (8 * w)) : Nat)) :=
        (Has.num (1024 * w)).op hdiv (by simp only [Op.apply]; norm_cast)
      have hhi : Has a.definitions Ek (.op .add (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w)))) (.num (1024 * w)))
          (.int (1024 * w * (k / (8 * w)) + 1024 * w : Nat)) :=
        hlo.op (Has.num (1024 * w)) (by simp only [Op.apply]; norm_cast)
      have hqLt : k / (8 * w) < s.reg r5 / (8 * w) := by
        have : k < (8 * w) * (s.reg r5 / (8 * w)) := hkc
        exact (Nat.div_lt_iff_lt_mul hw8).mpr (by simpa [Nat.mul_comm] using this)
      have hbound : 1024 * w * (k / (8 * w)) + 1024 * w ≤ srcL.length := by
        have hsr : srcL.length = s.reg r1 := by simp [srcL, memBytes]
        have h1 : (k / (8 * w) + 1) * (8 * w) ≤ s.reg r5 := by
          have ha : (k / (8 * w) + 1) * (8 * w) ≤ (s.reg r5 / (8 * w)) * (8 * w) :=
            Nat.mul_le_mul_right (8 * w) (Nat.succ_le_of_lt hqLt)
          have hb : (s.reg r5 / (8 * w)) * (8 * w) ≤ s.reg r5 := by
            rw [Nat.mul_comm]; exact Nat.mul_div_le (s.reg r5) (8 * w)
          exact Nat.le_trans ha hb
        have h2 : (k / (8 * w) + 1) * w ≤ s.reg r5 / 8 := by
          have h1' : ((k / (8 * w) + 1) * w) * 8 ≤ s.reg r5 := by
            calc ((k / (8 * w) + 1) * w) * 8 = (k / (8 * w) + 1) * (8 * w) := by
                  rw [Nat.mul_assoc, Nat.mul_comm w 8]
              _ ≤ s.reg r5 := h1
          exact (Nat.le_div_iff_mul_le (by decide)).mpr h1'
        have h3 := Nat.mul_le_mul_left 1024 h2
        rw [hsr, hlenEq.1]
        have h4 : 1024 * w * (k / (8 * w)) + 1024 * w = 1024 * ((k / (8 * w) + 1) * w) := by
          calc 1024 * w * (k / (8 * w)) + 1024 * w
              = 1024 * (w * (k / (8 * w))) + 1024 * w := by rw [Nat.mul_assoc]
            _ = 1024 * ((k / (8 * w)) * w) + 1024 * (1 * w) := by rw [Nat.mul_comm w (k / (8 * w)), Nat.one_mul]
            _ = 1024 * ((k / (8 * w)) * w + 1 * w) := by rw [← Nat.mul_add]
            _ = 1024 * ((k / (8 * w) + 1) * w) := by rw [← Nat.add_mul]
        exact h4 ▸ h3
      have hblkRng : Has a.definitions Ek
          (.op .range (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w))))
            (.op .add (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w)))) (.num (1024 * w))))
          (.list ((List.range (1024 * w * (k / (8 * w)) + 1024 * w - 1024 * w * (k / (8 * w)))).map fun (t : Nat) =>
            .int ((1024 * w * (k / (8 * w)) : Nat) + t))) := by
        refine hlo.op hhi ?_
        simp only [Op.apply]
        have : ((1024 * w * (k / (8 * w)) + 1024 * w : Nat) : Int) - ((1024 * w * (k / (8 * w)) : Nat) : Int) =
            ((1024 * w * (k / (8 * w)) + 1024 * w - 1024 * w * (k / (8 * w)) : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      let grp := (srcL.drop (1024 * w * (k / (8 * w)))).take (1024 * w)
      have hgrp : Has a.definitions Ek
          (.index (.param 0) (.op .range (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w))))
            (.op .add (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w)))) (.num (1024 * w)))))
          (valBytes grp) := by
        have h := hP0.index hblkRng (slice_bytes (by omega) hbound)
        rwa [Nat.add_sub_cancel_left] at h
      have hgrpLen : grp.length = 1024 * w := by
        simp [grp, List.length_take, List.length_drop]; omega
      have hout := chunkRootsOut_has (ord := ord) hw hRotr hLe32 hG hRound hPerm hCv
        hBcast hStep hChainR hOut keyVec grp hgrpLen flgU hP1 hgrp hP2
      have hkm : k % (8 * w) < 8 * w := Nat.mod_lt k hw8
      have hchEq : (grp.drop (1024 * ((k % (8 * w)) / 8))).take 1024 = (srcL.drop (1024 * (k / 8))).take 1024 := by
        have hdivSplit : 1024 * w * (k / (8 * w)) + 1024 * ((k % (8 * w)) / 8) = 1024 * (k / 8) := by
          have hk8 : k = 8 * w * (k / (8 * w)) + k % (8 * w) := (Nat.div_add_mod k (8 * w)).symm
          have hd : k / 8 = w * (k / (8 * w)) + (k % (8 * w)) / 8 := by
            have h1 : k / 8 = (8 * (w * (k / (8 * w))) + k % (8 * w)) / 8 := by
              congr 1; rw [← Nat.mul_assoc]; exact hk8
            rw [h1, Nat.mul_add_div (by decide)]
          rw [hd, Nat.mul_add, Nat.mul_assoc]
        have hltW : (k % (8 * w)) / 8 < w := by
          have : (k % (8 * w)) / 8 < (8 * w) / 8 :=
            (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using hkm)
          simpa [Nat.mul_div_right _ (by decide : 0 < 8)] using this
        have htake : 1024 * ((k % (8 * w)) / 8) + 1024 ≤ 1024 * w := by
          have := Nat.mul_le_mul_left 1024 (Nat.succ_le_of_lt hltW)
          simpa [Nat.mul_add] using this
        have hmin : min 1024 (1024 * w - 1024 * ((k % (8 * w)) / 8)) = 1024 :=
          Nat.min_eq_left (by omega)
        simp only [grp, List.drop_take, List.take_take, List.drop_drop, hdivSplit, hmin]
      have hmod8 : (k % (8 * w)) % 8 = k % 8 := by rw [Nat.mod_mul_right_mod]
      have hrhs : Has a.definitions Ek
          (.index (.use kOut (exprCons [
            .param 1,
            .index (.param 0) (.op .range
              (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w))))
              (.op .add (.op .mul (.num (1024 * w)) (.op .div (.var 0) (.num (8 * w)))) (.num (1024 * w)))),
            .param 2
          ])) (.op .mod (.var 0) (.num (8 * w))))
          (valU32 (chunkRootSpec keyVec ((srcL.drop (1024 * (k / 8))).take 1024) flgU)[k % 8]!) := by
        refine hout.index hmod ?_
        have hnonneg : (0 : Int) ≤ ((k % (8 * w) : Nat) : Int) := Int.natCast_nonneg _
        have hto : ((k % (8 * w) : Nat) : Int).toNat = k % (8 * w) := Int.toNat_natCast _
        simp only [Accord.element, List.getElem?_map, hnonneg, ite_true, hto,
          List.getElem?_range hkm, Option.map_some, hchEq, hmod8]
      have heq := Has.unique hvk (hlhs.op (o := .eq) hrhs rfl)
      injection heq with hd
      have hveq : valU32 (memWords s'.mem (s.reg r4) (s.reg r5))[k] =
          valU32 (chunkRootSpec keyVec ((srcL.drop (1024 * (k / 8))).take 1024) flgU)[k % 8]! :=
        of_decide_eq_true hd.symm
      have hwEq : (memWords s'.mem (s.reg r4) (s.reg r5))[k] =
          (chunkRootSpec keyVec ((srcL.drop (1024 * (k / 8))).take 1024) flgU)[k % 8]! := by
        simp only [valU32] at hveq; injection hveq with hi; exact UInt32.toNat_inj.mp (by omega)
      simpa [List.getElem_map, List.getElem_range] using hwEq
    · have hmemT : Val.int k ∈ (List.range (s.reg r5 - cut)).map fun (t : Nat) => Val.int ((cut : Nat) + t) := by
        refine List.mem_map.mpr ⟨k - cut, List.mem_range.mpr (by omega), ?_⟩
        congr 1; omega
      have hvk := hallTail (.int k) hmemT
      have hdiv : Has a.definitions Ek (.op .div (.var 0) (.num 8)) (.int (k / 8 : Nat)) :=
        hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fdiv_nat])
      have hmod : Has a.definitions Ek (.op .mod (.var 0) (.num 8)) (.int (k % 8 : Nat)) :=
        hvar.op (Has.num 8) (by simp only [Op.apply, show (0 : Int) < (8 : Nat) by decide, ite_true, fmod_nat])
      have hlo : Has a.definitions Ek (.op .mul (.num 1024) (.op .div (.var 0) (.num 8))) (.int (1024 * (k / 8) : Nat)) :=
        (Has.num 1024).op hdiv (by simp only [Op.apply]; norm_cast)
      have hhi : Has a.definitions Ek (.op .add (.op .mul (.num 1024) (.op .div (.var 0) (.num 8))) (.num 1024))
          (.int (1024 * (k / 8) + 1024 : Nat)) :=
        hlo.op (Has.num 1024) (by simp only [Op.apply]; norm_cast)
      have hbound : 1024 * (k / 8) + 1024 ≤ srcL.length := by
        have hsr : srcL.length = s.reg r1 := by simp [srcL, memBytes]
        omega
      have hblkRng : Has a.definitions Ek
          (.op .range (.op .mul (.num 1024) (.op .div (.var 0) (.num 8)))
            (.op .add (.op .mul (.num 1024) (.op .div (.var 0) (.num 8))) (.num 1024)))
          (.list ((List.range (1024 * (k / 8) + 1024 - 1024 * (k / 8))).map fun (t : Nat) => .int ((1024 * (k / 8) : Nat) + t))) := by
        refine hlo.op hhi ?_
        simp only [Op.apply]
        have : ((1024 * (k / 8) + 1024 : Nat) : Int) - ((1024 * (k / 8) : Nat) : Int) = ((1024 * (k / 8) + 1024 - 1024 * (k / 8) : Nat) : Int) := by omega
        rw [this, Int.toNat_natCast]
      let ch := (srcL.drop (1024 * (k / 8))).take 1024
      have hch : Has a.definitions Ek
          (.index (.param 0) (.op .range (.op .mul (.num 1024) (.op .div (.var 0) (.num 8)))
            (.op .add (.op .mul (.num 1024) (.op .div (.var 0) (.num 8))) (.num 1024))))
          (valBytes ch) := by
        have h := hP0.index hblkRng (slice_bytes (by omega) hbound)
        rwa [Nat.add_sub_cancel_left] at h
      have hchLen : ch.length = 1024 := by
        simp [ch, List.length_take, List.length_drop]; omega
      have hrt := chunkRoot_has hRotr hLe32 hG hRound hPerm hCv hChain1 hRoot
        keyVec ch hchLen flgU hP1 hch hP2
      have hrhs : Has a.definitions Ek
          (.index (.use kRoot (exprCons [
            .param 1,
            .index (.param 0) (.op .range
              (.op .mul (.num 1024) (.op .div (.var 0) (.num 8)))
              (.op .add (.op .mul (.num 1024) (.op .div (.var 0) (.num 8))) (.num 1024))),
            .param 2
          ])) (.op .mod (.var 0) (.num 8)))
          (valU32 (chunkRootSpec keyVec ch flgU)[k % 8]!) := by
        refine hrt.index hmod ?_
        have hm8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
        have hnonneg : (0 : Int) ≤ ((k % 8 : Nat) : Int) := Int.natCast_nonneg _
        have hto : ((k % 8 : Nat) : Int).toNat = k % 8 := Int.toNat_natCast _
        simp only [Accord.element, List.getElem?_map, hnonneg, ite_true, hto,
          Vector.getElem?_toList, Vector.getElem?_eq_getElem hm8, Option.map_some,
          getElem!_pos (chunkRootSpec keyVec ch flgU) (k % 8) hm8]
      have heq := Has.unique hvk (hlhs.op (o := .eq) hrhs rfl)
      injection heq with hd
      have hveq : valU32 (memWords s'.mem (s.reg r4) (s.reg r5))[k] =
          valU32 (chunkRootSpec keyVec ch flgU)[k % 8]! :=
        of_decide_eq_true hd.symm
      have hwEq : (memWords s'.mem (s.reg r4) (s.reg r5))[k] =
          (chunkRootSpec keyVec ch flgU)[k % 8]! := by
        simp only [valU32] at hveq; injection hveq with hi; exact UInt32.toNat_inj.mp (by omega)
      simpa [List.getElem_map, List.getElem_range] using hwEq
  cases harmB : (table.rows.any fun r => r.name == "svc0")
  · simpa [arm, harmB, argRegs] using
      hstep 7 6 2 1 8 9 false harmB rfl rfl rfl rfl rfl rfl (by
        simp [harmB, Procedure.after, Procedure.returned, manyChunkRootsProc, places, argRegs, valueAt, Kind.ofRegister] at hafter
        exact hafter.symm)
  · simpa [arm, harmB, argRegs] using
      hstep 0 1 2 3 31 5 true harmB rfl rfl rfl rfl rfl rfl (by
        simp [harmB, Procedure.after, Procedure.returned, manyChunkRootsProc, places, argRegs, valueAt, Kind.ofRegister] at hafter
        exact hafter.symm)

end AccordBlake3
