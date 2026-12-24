import Receipt
import Arm64ExecBridge

/-!
# What the contracts of the AArch64 decoder mean

The rows of `arm64.tab` say which words are instructions and what their fields are (`Arm64Tab.parseArm64Tab`). `arm64_decode_word` finds for every word of
32 bits the one row that it belongs to, or none, and the fields; to write these fields into this row gives the word again (`WordSoundOut`).
`arm64-decode-check` writes `arm64DecodeVerdict` of its input. That is `1` only for a file in which each word of the code belongs to a row, needs no more
than the first byte of the input allows, and does not branch out of the code (`Arm64TextModel.arm64DecodeVerdict_sound`).
-/

namespace Arm64DecodeExec
open Ode
open DecodeEval Arm64Tab Arm64TextModel

/-- The table that the decoder was made from. -/
def tab : String := include_str "arm64.tab"

/-! ## The decoder of one word, `arm64_decode_word` -/

def wordOrder (arm : Bool) : Contract :=
  { arm64 := arm,
    args := [("a0", .out 32), ("a1", .number)],
    returns := none,
    bounds := [("a1", 4294967296)],
    ensures := [{ run := "a0", lo := .num 0, hi := .num 32,
                  value := .call "f0" (.cons (.name "a1") .nil) }],
    stack := 256 }

def wordOutBytes (arm : Bool) (initial final : State) : List Nat :=
  (List.range 32).map fun k => (final.mem (initial.reg (if arm then 0 else 7) + k)).val

def wordIn (arm : Bool) (initial : State) : Nat :=
  initial.reg (if arm then 1 else 6)

def WordSoundOut (tabText : String) (arm : Bool) (initial final : State) : Prop :=
  let w := wordIn arm initial
  parseArm64Tab tabText = .ok specRows ∧
  wordOutBytes arm initial final = decWordOut w ∧
  (decOpcode w = 0 → ∀ r ∈ specRows, rowMatches r w = false) ∧
  (decOpcode w ≠ 0 →
    ∃ r ∈ specRows,
      r.id = decOpcode w ∧
      rowMatches r w = true ∧
      (∀ r' ∈ specRows, rowMatches r' w = true → r' = r) ∧
      specEncode r (decOps w r.id) = some w ∧
      decNeeds r.id = r.needs ∧
      decFlags r.id = r.flags ∧
      decNops r.id = r.fields.length)

private theorem word_pre_lt {arm : Bool} {pr : Program} {initial : State}
    (hpre : (wordOrder arm).pre pr initial) : wordIn arm initial < 4294967296 :=
  hpre.2.2.2.2.2.2.2.2.2.1 "a1" 4294967296 (List.Mem.head _) (if arm then 1 else 6)
    (by cases arm <;> decide)

theorem word_observed {tabText : String} {arm : Bool} {ds : List Def} {initial final : State}
    (htab : checkTabText tabText = true)
    (sh : Arm64WordDefs.ShapeNew ds)
    (hw : wordIn arm initial < 4294967296)
    (post : (wordOrder arm).post ds initial final) :
    WordSoundOut tabText arm initial final := by
  have hens := post.2.2.2.2.2.2.1.1 _ (List.Mem.head _)
  rcases hens with ⟨r, n, a, b, l, hout, hlo, hhi, hval, ha0, hlen, _, hmem⟩
  have hr : r = (if arm then 0 else 7) ∧ n = 32 := by
    cases arm <;> simp [wordOrder, Contract.outs, outsIn, Contract.argRegs, argRegsX86, argRegsArm] at hout <;>
      exact ⟨hout.1, hout.2⟩
  have ha : a = 0 := Val.int.inj (hlo.unique (Value.num (by decide)))
  have hb : b = 32 := Val.int.inj (hhi.unique (Value.num (by decide)))
  have hllen : l.length = 32 := by omega
  have ha1 : Value Arm64WordDefs.expectedDefs ((wordOrder arm).envAfter initial final) (.name "a1")
      (.int (wordIn arm initial)) := by
    apply Value.name; cases arm <;> rfl
  have hval' := Arm64WordDefs.liftValueNew sh (by decide) (by decide) (by decide) hval
  have hf0 := Arm64WordBridge.f0_gives (Arm64WordBridge.checkShape_sound (ds := Arm64WordDefs.expectedDefs) (by decide)) (.cons ha1 .nil)
  have hl_eq : l = decWordOut (wordIn arm initial) := bytes_inj (hval'.unique hf0)
  subst hl_eq
  have hout_eq : wordOutBytes arm initial final = decWordOut (wordIn arm initial) := by
    apply List.ext_getElem
    · simp [wordOutBytes, decWordOut, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, u32LE]
    · intro k hk1 hk2
      have hk32 : k < 32 := by simp [wordOutBytes] at hk1; exact hk1
      have hmk := hmem k (by omega)
      rw [hr.1, ha] at hmk
      simp only [Int.toNat_zero, Nat.add_zero] at hmk
      simp only [wordOutBytes, List.getElem_map, List.getElem_range]
      exact hmk
  have ⟨htp, hz, hnz⟩ := arm64_decode_word_sound_of_tab tabText htab (wordIn arm initial) hw
  exact ⟨htp, hout_eq, hz, hnz⟩

/-- The receipt for `arm64_decode_word`. -/
def word (file : ByteArray) :=
  if known : checkTabText tab = true then
    Receipt.function wordOrder Arm64WordDefs.checkShapeNew (WordSoundOut tab)
      (fun same pre post => word_observed known (Arm64WordDefs.checkShapeNew_sound same) (word_pre_lt pre) post) file
  else .error "another table"

/-! ## The program `arm64-decode-check` -/

def execOrder (arm : Bool) : ExecSpec :=
  { arm64 := arm,
    stack := 1777664,
    maxStdin := some 1769472,
    outExpr := .call "f0" (.cons (.name "stdin") .nil),
    needs := [] }

/-- What the equations come to. -/
theorem says {defs : List Def} (known : Arm64ExecDefs.checkShapeNew defs = true) {input out : List Nat}
    (value : Value defs [("stdin", .bytes input)] (.call "f0" (.cons (.name "stdin") .nil)) (.bytes out)) : out = arm64DecodeVerdict input :=
  bytes_inj ((Arm64ExecDefs.liftValueNew (Arm64ExecDefs.checkShapeNew_sound known) (by decide) (by decide) (by decide) value).unique
    (Arm64ExecBridge.f0_gives (Arm64ExecBridge.checkShape_sound (ds := Arm64ExecDefs.expectedDefs) (by decide)) (.cons (Value.name rfl) .nil)))

/-- The receipt for `arm64-decode-check`: it writes `arm64DecodeVerdict` of its input, about the rows of this table. -/
def program (file : ByteArray) :=
  if known : checkTabText tab = true then
    Receipt.program execOrder Arm64ExecDefs.expectedDefsNew (fun input code io => parseArm64Tab tab = .ok specRows ∧ Receipt.Writes arm64DecodeVerdict input code io)
      (fun _ post => ⟨checkTabText_sound tab known, Receipt.writes (fun _ => says (by decide)) post⟩) file
  else .error "another table"

end Arm64DecodeExec

#print axioms Arm64Tab.rows_pairwise_disjoint
#print axioms Arm64Tab.decode_encode_roundtrip
#print axioms Arm64TextModel.arm64DecodeVerdict_sound
receipts Arm64DecodeExec.word, Arm64DecodeExec.program
