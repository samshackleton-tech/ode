import BlakeRestore
import Lean.Data.Json

/-! What would a last-query test miss? Compare correct sessions with ones
that reset after a query, even a request for zero bytes. -/
namespace BlakeTrials
open BlakeClient

variable {S : Type} {p : Ops S} {want : Answer}

def reset (p : Ops S) : Ops S := { p with query := fun s n => ((p.query s n).1, p.init) }

def once (parts : List ByteArray) (n : Nat) : Plan ByteArray :=
  parts.foldr Plan.update (.query n .done)

/-- No number or arrangement of updates before a single final query
can distinguish this change. -/
theorem sameFinal (p : Ops S) (parts : List ByteArray) (n : Nat) (s : S) :
    (once parts n).run (reset p) s = (once parts n).run p s := by
  induction parts generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

def twice (b : ByteArray) (n : Nat) : Plan ByteArray :=
  .update b (.query 0 fun _ => .query n .done)

/-- Ignoring the first reply but making the call distinguishes a reset
exactly when the second reply can depend on the input. -/
theorem reset_iff (old : Supplies p want) : Supplies (reset p) want ↔
    ∀ x : ByteArray, x.size < limit → ∀ n, n < limit → want x n = want .empty n := by
  constructor
  · intro new x small n bound
    have test := correct new (twice x n) (by simp [twice, Plan.legal, small, bound, show 0 < limit by decide])
    have empty := correct old (.query n .done : Plan ByteArray) ⟨bound, trivial⟩
    simp only [twice, Plan.run, Plan.expect, reset, ByteArray.empty_append] at test empty
    exact test.symm.trans empty
  · intro constant
    obtain ⟨R, laws⟩ := old
    refine ⟨fun s x => x.size < limit ∧ ∃ y, y.size ≤ x.size ∧ R s y, ?_⟩
    constructor
    · exact ⟨by decide, .empty, Nat.le_refl _, laws.init⟩
    · rintro s x ⟨_, y, shorter, ok⟩ b room
      rw [ByteArray.size_append]
      refine ⟨room, y ++ b, ?_, laws.update s y ok b (by omega)⟩
      rw [ByteArray.size_append]; omega
    · rintro s x ⟨small, y, shorter, ok⟩ n bound
      refine ⟨?_, small, .empty, by simp, laws.init⟩
      exact (laws.query s y ok n bound).1.trans ((constant y (by omega) n bound).trans
        (constant x small n bound).symm)

open Blake3 BlakeFeed

/-- When the node is the root, the output block number replaces its
counter. This does not apply to a child whose chaining value is used. -/
theorem rootCounter (z : Node) (i : Counter) (n : Nat) : output {z with t := i} n = output z n := by
  simp only [output]

private theorem encode_append (xs ys : List Word) :
    bytesLE (xs ++ ys) = bytesLE xs ++ bytesLE ys := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [bytesLE]

private theorem take {a : ByteArray} {n : Nat} (enough : (a.extract 0 n).size = n) (b : ByteArray) :
    (a ++ b).extract 0 n = a.extract 0 n := by
  rw [ByteArray.size_extract] at enough
  rw [ByteArray.extract_append, Nat.zero_sub, show n - a.size = 0 by omega,
    ByteArray.extract_same, ByteArray.append_empty]

/-- A shorter request at the same point gives the initial bytes of a
longer answer, even when the two requests use different block counts. -/
theorem shorter (root : Node) {n m : Nat} (le : n ≤ m) :
    (output root m).extract 0 n = output root n := by
  have enough := BlakeClient.size root n
  unfold output at enough ⊢
  have count : (m+63)/64 = (n+63)/64 + ((m+63)/64 - (n+63)/64) := by omega
  simp only [ByteArray.extract_extract, Nat.zero_add, Nat.min_eq_left le]
  rw [count, List.range_add, List.map_append, List.flatten_append, encode_append]
  simp only [take enough]

theorem prefix_bytes (key : BlakeTree.CV) (mode : Word) (bytes : ByteArray) {n m : Nat} (le : n ≤ m) :
    (blake3 key mode bytes m).extract 0 n = blake3 key mode bytes n := by
  unfold blake3
  exact shorter _ le

/-! The remaining checks run the executable definitions. Start one session
for the entire sequence of input lengths. Each input is an extension of
the preceding input in the official vectors. -/

private def hex (bytes : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (bytes.data.toList.flatMap fun b => [digits[b.toNat/16]!, digits[b.toNat%16]!])

private structure Sample where
  input : ByteArray
  reply : ByteArray

private def samples (cases : Array Lean.Json) (field : String) (want : Answer) : IO (Array Sample) := do
  let mut rows := #[]
  for c in cases do
    let n ← IO.ofExcept (c.getObjValAs? Nat "input_len")
    let known ← IO.ofExcept (c.getObjValAs? String field)
    let input : ByteArray := ⟨(Array.range n).map fun i => (i % 251).toUInt8⟩
    let reply := want input 131
    unless reply.size == 131 && hex reply == known do
      throw (IO.userError s!"different one-shot answer at {field}/{n}")
    rows := rows.push ⟨input, reply⟩
  IO.println s!"vectors {field} {rows.size}"
  return rows

private def exercise (label : String) (rows : Array Sample) (want : Answer) (p : Ops S) : IO Unit := do
  let mut s := p.init
  let mut seen := ByteArray.empty
  for row in rows do
    let x := row.input
    let n := x.size
    let more := x.extract seen.size n
    unless seen ++ more == x do throw (IO.userError "not a sequence of extensions")
    let (long, a) := p.query (p.update s more) 131
    let (empty, b) := p.query a 0
    let (short, c) := p.query (p.update b .empty) 32
    unless long == row.reply && empty == .empty && short == row.reply.extract 0 32 do
      throw (IO.userError s!"different reply in continued session at {label}/{n}")
    s := c
    seen := x
    -- A fresh session with a single update, and Bob's two-answer client.
    let fresh := (once [x] 131).run p p.init
    unless fresh == row.reply do throw (IO.userError s!"different fresh reply at {label}/{n}")
    let k := if n == 0 then 0 else if [63,64,1023,1024].contains n then 1 else 32
    let y := row.reply.extract 0 k
    let got := (BlakeClient.feedback x k 65).run p p.init
    unless got == (y, want (x ++ y) 65) do throw (IO.userError s!"feedback at {label}/{n}")
  IO.println s!"sessions {label} {rows.size}"

/-- Finish a full chunk as a child too soon and leave an empty last
chunk. This control applies even at the first complete chunk. -/
private def early (s : Stream) : Stream :=
  if s.pending.size = 1024 then
    let leaf := chunkNode IV 0 s.pending s.count
    ⟨s.count+1, BlakeTree.carry IV 0 s.count s.stack leaf.cv, .empty⟩
  else s

private def differences (n : Nat) (right : ByteArray) (tests : List (String × ByteArray × Bool)) :
    IO String := do
  let mut names := #[]
  for (task, answer, expect) in tests do
    let changed := answer != right
    unless changed == expect do throw (IO.userError s!"control {task}/{n}")
    if changed then names := names.push task
  return String.intercalate " " names.toList

private def sameBlock (a b : BlakeCompact.State) : Bool :=
  a.count == b.count && a.stack == b.stack && a.last.done == b.last.done &&
    a.last.h == b.last.h && a.last.bytes == b.last.bytes

private def restored (s : BlakeMove.Session) (want : Stream) : Bool :=
  match s with
  | .block _ => false
  | .chunk t => t.count == want.count && t.stack == want.stack && t.pending == want.pending

/-- Ask for a handover at each input length. Use the first reply to
choose more bytes. Test one update split at the exact switching point,
and another that goes well past that point without a split. -/
private def handovers (label : String) (key : BlakeTree.CV) (mode : Word)
    (rows : Array Sample) : IO Unit := do
  let p := BlakeMove.ops key mode
  let old := stream key mode
  let mut now := 0
  let mut later := 0
  for row in rows do
    let x := row.input
    let s := BlakeMove.whole key mode x
    let t := BlakeMove.compact key mode x
    let r := s.pending.size
    let wait := if r ≤ 64 then 0 else 1025-r
    let (reply, u) := p.query (BlakeMove.request t) row.reply.size
    unless reply == row.reply && reply.size > 0 && wait == BlakeMove.delay x.size &&
        sameBlock t (BlakeCompact.pack key mode s) do
      throw (IO.userError s!"request at {label}/{x.size}")
    let more : ByteArray := ⟨(Array.range (wait+64)).map fun i => reply.get! (i % reply.size)⟩
    let first := more.extract 0 (wait-1)
    let second := more.extract (wait-1) wait
    let (part, v) := p.query (p.update u first) 32
    let held := old.update s first
    let expected := (old.query held 32).1
    unless part == expected do throw (IO.userError s!"while waiting at {label}/{x.size}")
    if wait == 0 then
      unless restored u s && restored v s do throw (IO.userError s!"immediate at {label}/{x.size}")
      now := now+1
    else
      let .block initial := u | throw (IO.userError "switched at request")
      let .block a := v | throw (IO.userError "switched one byte early")
      unless sameBlock initial t && held.pending.size == 1024 &&
          sameBlock a (BlakeCompact.pack key mode held) do
        throw (IO.userError s!"pending state at {label}/{x.size}")
      -- Pretend the last block is the entire chunk. This comparison of
      -- answers is a test at these inputs, not a law of compression.
      let early : Stream := ⟨a.count, a.stack, a.last.bytes⟩
      unless early.pending.size == 64 && (old.query early 32).1 != expected do
        throw (IO.userError s!"early control at {label}/{x.size}")
      later := later+1
    unless restored (p.update v second) (old.update held second) &&
        restored (p.update u more) (old.update s more) do
      throw (IO.userError s!"whole state at {label}/{x.size}")
  IO.println s!"handover {label} immediate {now} delayed {later}"

private def blocks (s : Stream) (x right : ByteArray) : IO Unit := do
  let n := x.size
  let a := BlakeCompact.pack IV 0 s
  let last := a.last
  let size := last.bytes.size
  unless size ≤ 64 &&
      BlakeCompact.pending a == s.pending.size && BlakeCompact.payload a ≤ 1824 do
    throw (IO.userError s!"different compact state at {n}")
  let plan := BlakeClient.feedback .empty 32 65
  unless plan.run (BlakeCompact.ops IV 0) a == plan.run (stream IV 0) s do
    throw (IO.userError s!"live transfer at {n}")
  let read := fun leaf => output (BlakeTree.finish IV 0 a.stack leaf) 32
  let node := BlakeBlock.node 0 a.count
  let leaf := node last
  let counter := {leaf with t := leaf.t+1}
  unless read leaf == right && counter.t != leaf.t do throw (IO.userError s!"last block at {n}")
  let early :=
    if size == 64 then node ⟨last.done+1, BlakeBlock.advance 0 a.count last.done last.h last.bytes, .empty⟩
    else leaf
  let lost := if size < 64 then node {last with bytes := .empty} else leaf
  let changes ← differences n right [
    ("close", read early, n > 0 && n % 64 == 0),
    ("end", read {leaf with flags := leaf.flags ^^^ CHUNK_END}, true),
    ("counter", read counter, n > 1024),
    ("lose", read lost, n % 64 != 0)]
  IO.println s!"block {n} {last.done} {size} {BlakeCompact.payload a} {changes}"

/-- These predictions of different bytes are tests on these inputs,
not theorems that different compression inputs have different outputs. -/
private def controls (rows : Array Sample) : IO Unit := do
  let p := stream IV 0
  let forget := reset p
  for row in rows do
    let x := row.input
    let n := x.size
    let s := p.update p.init x
    let count := (n - 1) / 1024
    unless s.count == count && s.pending == x.extract (1024*count) n && payload s ≤ 2751 do
      throw (IO.userError s!"different retained state at {n}")
    let right := row.reply.extract 0 32
    let read := fun t => (p.query t 32).1
    let alone := (once [x] 32).run forget forget.init
    let again := (twice x 32).run forget forget.init
    unless alone == right && (twice x 32).run p p.init == right do
      throw (IO.userError s!"last-query control at {n}")
    let altered : List (String × ByteArray × Bool) := [
      ("reset", again, n > 0),
      ("early", read (early s), n > 0 && n % 1024 == 0),
      ("index", read {s with count := 0}, n > 1024),
      ("reverse", read {s with stack := s.stack.reverse}, s.stack.length > 1),
      ("child", bytesLE (root IV 0 s).cv.toList, true)]
    let changes ← differences n right altered
    IO.println s!"control {n} {s.count} {s.stack.length} {s.pending.size} {payload s} {changes}"
    blocks s x right

private structure Provider where
  name : String
  State : Type
  make : BlakeTree.CV → Word → Ops State

private def providers : List Provider :=
  [⟨"buffer", _, buffer⟩, ⟨"stream", _, stream⟩, ⟨"block", _, BlakeCompact.ops⟩]

def replay (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one test vector file")
  let vectors ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let key := (← IO.ofExcept (vectors.getObjValAs? String "key")).toUTF8
  let context := (← IO.ofExcept (vectors.getObjValAs? String "context_string")).toUTF8
  let cases ← IO.ofExcept (vectors.getObjValAs? (Array Lean.Json) "cases")
  unless cases.size == 35 && key.size == 32 do throw (IO.userError "different vector set")
  let plain := fun x n => Blake3.hash x n
  let keyed := fun x n => keyed_hash key x n
  let material := fun x n => derive_key context x n
  let a ← samples cases "hash" plain
  let b ← samples cases "keyed_hash" keyed
  let c ← samples cases "derive_key" material
  let contextKey := blake3 IV DERIVE_KEY_CONTEXT context 32
  handovers "context" IV DERIVE_KEY_CONTEXT #[⟨context, contextKey⟩]
  handovers "material" (wordsLE contextKey 0 8) DERIVE_KEY_MATERIAL c
  for mode in [0, KEYED_HASH] do
    let (k, rows, want, name) := if mode == 0 then (IV, a, plain, "hash")
      else (wordsLE key 0 8, b, keyed, "keyed")
    handovers name k mode rows
    for p in providers do exercise (name ++ "/" ++ p.name) rows want (p.make k mode)
  for p in providers do
    for q in providers do
      let first := p.make IV DERIVE_KEY_CONTEXT
      let second := fun k => q.make k DERIVE_KEY_MATERIAL
      exercise ("derive/" ++ p.name ++ "/" ++ q.name) c material (derived first second context)
  controls a

end BlakeTrials

#print axioms BlakeTrials.sameFinal
#print axioms BlakeTrials.reset_iff
#print axioms BlakeTrials.rootCounter
#print axioms BlakeTrials.shorter
#print axioms BlakeTrials.prefix_bytes
