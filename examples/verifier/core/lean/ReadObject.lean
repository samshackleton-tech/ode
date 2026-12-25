import ReadCode
import ReadFile
import ReadHash
import Accepted
/-!
# The object that `./ode-verify` accepts is one that Ode writes

`ode_verify` finds parts in a file. The file that `Object.file` of `proof-core/Object.lean` writes for these parts is this one, byte for byte; and the names in it are those that `proof-core/Blake3.lean` gives to the contracts.
-/

namespace OdeVerify

open Ode (Object)
open Ode.Blake3 (contractId contractName)

/-! ## Bytes and characters -/

theorem nums_inj {a b : ByteArray} (h : nums a = nums b) : a = b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  exact List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp) |>.mp h
theorem nums_lt {b : ByteArray} : ∀ x ∈ nums b, x < 256 := fun x h => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp h; exact y.toNat_lt
theorem get_nums (b : ByteArray) (i : Nat) : odeGet (nums b) i = (b.get! i).toNat := by
  unfold odeGet nums
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  show _ = (b.data[i]!).toNat
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]
  cases b.data.toList[i]? <;> rfl
theorem get_lt' {b : ByteArray} (i : Nat) : odeGet (nums b) i < 256 := by rw [get_nums]; exact UInt8.toNat_lt _

/-- Bytes, from their numbers. -/
def bytesOf (l : List Nat) : ByteArray := ⟨(l.map UInt8.ofNat).toArray⟩
theorem nums_bytesOf {l : List Nat} (h : ∀ b ∈ l, b < 256) : nums (bytesOf l) = l := by
  unfold nums bytesOf
  rw [List.toList_toArray, List.map_map]
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun b hb => by simp [Nat.mod_eq_of_lt (h b hb)]

/-- A character below 128 is one byte. -/
theorem ascii {l : List Nat} (h : ∀ c ∈ l, c < 128) : nums (String.ofList (l.map Char.ofNat)).toUTF8 = l := by
  have enc : ∀ b, b < 128 → String.utf8EncodeChar (Char.ofNat b) = [UInt8.ofNat b] := by decide +kernel
  show ((l.map Char.ofNat).utf8Encode).data.toList.map UInt8.toNat = l
  unfold List.utf8Encode
  rw [List.data_toByteArray, List.toList_toArray, List.flatMap_map]
  induction l with
  | nil => rfl
  | cons c l ih =>
    have lt := h c List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, enc c lt, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]

theorem name_bytes {id : List Nat} (h : ∀ c ∈ id, c < 128) : nums ("accord_" ++ String.ofList (id.map Char.ofNat)).toUTF8 = nameL id := by
  have e : "accord_" ++ String.ofList (id.map Char.ofNat) = String.ofList ((nameL id).map Char.ofNat) := by
    unfold nameL
    rw [List.map_append, String.ofList_append]; congr 1
  rw [e]
  refine ascii fun c hc => ?_
  rcases List.mem_append.mp hc with hc | hc
  · exact (by decide : ∀ c ∈ ([97, 99, 99, 111, 114, 100, 95] : List Nat), c < 128) c hc
  · exact h c hc

/-! ## The relocations -/

/-- Where the relocations say that the other function is called: the second in the object's list. -/
def callsIn (rel : List Nat) : List (Nat × Nat) := (List.range (rel.length / 24)).map fun j => (elf.rd_u64 rel (24 * j), 1)

theorem relocs_each {rel : List Nat} {arm : Bool} {n : Nat} : ∀ (d j : Nat), n - j = d → fn_object.relocs_ok rel (machine arm) n j ≠ 0 → ∀ i, j ≤ i → i < n →
    elf.rd_u64 rel (24 * i + 8) = (if arm then 8589934875 else 8589934596) ∧ elf.rd_u64 rel (24 * i + 16) = if arm then 0 else 18446744073709551612 := by
  intro d
  induction d with
  | zero => intro j hd _ i h1 h2; omega
  | succ d ih =>
    intro j hd h i h1 h2
    have next : ∀ {q : Prop} [Decidable q] {x : Nat}, (if q then 0 else x) ≠ 0 → ¬q ∧ x ≠ 0 := by intro q _ x h; by_cases c : q; rw [ite_eq_left c] at h; exact absurd rfl h; rw [ite_eq_right c] at h; exact ⟨c, h⟩
    rw [fn_object.relocs_ok, ite_eq_right (by omega)] at h
    obtain ⟨a, h⟩ := next h
    obtain ⟨b, h⟩ := next h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e
      have a := Decidable.not_not.mp a; have b := Decidable.not_not.mp b
      cases arm
      · exact ⟨a, b⟩
      · exact ⟨a, b⟩
    · exact ih (j + 1) (by omega) h i lt h2

theorem rels_are {rel : List Nat} {arm : Bool} (bytes : ∀ j, odeGet rel j < 256) (h24 : rel.length % 24 = 0) (ok : fn_object.relocs_ok rel (machine arm) (rel.length / 24) 0 ≠ 0) :
    ((callsIn rel).flatMap fun x => u x.1 ++ u (if arm then 8589934875 else 8589934596) ++ u (if arm then 0 else 18446744073709551612)) = rel := by
  have each := relocs_each (n := rel.length / 24) (rel.length / 24) 0 (Nat.sub_zero _) ok
  have go : ∀ k, k ≤ rel.length / 24 → Has rel 0 (((List.range k).map fun j => (elf.rd_u64 rel (24 * j), 1)).flatMap fun x : Nat × Nat => u x.1 ++ u (if arm then 8589934875 else 8589934596) ++ u (if arm then 0 else 18446744073709551612)) ∧
      (((List.range k).map fun j => (elf.rd_u64 rel (24 * j), 1)).flatMap fun x : Nat × Nat => u x.1 ++ u (if arm then 8589934875 else 8589934596) ++ u (if arm then 0 else 18446744073709551612)).length = 24 * k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨.nil, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨e1, e2⟩ := each k (Nat.zero_le _) (by omega)
      rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
      refine ⟨h1.append ?_, by rw [List.length_append, h2]; simp only [List.length_append, u, length_bytesOf]; omega⟩
      rw [h2, Nat.zero_add]
      refine ((has_u bytes rfl (by omega)).append ?_).append ?_
      · exact (has_u bytes e1 (by omega)).at (by simp only [u, length_bytesOf])
      · exact (has_u bytes e2 (by omega)).at (by simp only [List.length_append, u, length_bytesOf])
  obtain ⟨h1, h2⟩ := go _ (Nat.le_refl _)
  exact (h1.whole (by rw [h2]; omega)).symm

theorem calls_none {rel : List Nat} {k : Nat} (h : ∀ j, j < rel.length / 24 → elf.rd_u64 rel (24 * j) ≠ k) : (callsIn rel).lookup k = none := by
  rw [List.lookup_eq_none_iff]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact bne_iff_ne.mpr (h j (List.mem_range.mp hj)).symm
theorem calls_some {rel : List Nat} {k : Nat} (h : ∃ j, j < rel.length / 24 ∧ elf.rd_u64 rel (24 * j) = k) : (callsIn rel).lookup k = some 1 := by
  obtain ⟨j, hj, e⟩ := h
  cases found : (callsIn rel).lookup k with
  | none => exact absurd (List.lookup_eq_none_iff.mp found _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) (by simp [e])
  | some v =>
    obtain ⟨j', -, e'⟩ := List.mem_map.mp (Ode.SoundExec.lookup_mem found)
    rw [← (Prod.mk.inj e').2]

/-- On AArch64 `fn_code` takes one word for a call: that of `bl` with a distance of zero. -/
theorem only_call {w pos : Nat} (h : fn_code.arm64_ins w pos / 16 % 256 = 23) : w = 2483027968 := by
  have pick : ∀ {q : Prop} [Decidable q] {a b : Nat} {G : Prop}, (q → a / 16 % 256 = 23 → G) → (¬q → b / 16 % 256 = 23 → G) → (if q then a else b) / 16 % 256 = 23 → G := fun {q _ a b G} ha hb h => by
    by_cases c : q
    · rw [ite_eq_left c] at h; exact ha c h
    · rw [ite_eq_right c] at h; exact hb c h
  have zero : ∀ {G : Prop}, 0 / 16 % 256 = 23 → G := fun h => by cases h
  have ins : ∀ {op x y z : Nat} {G : Prop}, op < 256 ∧ op ≠ 23 → fn_code.ins 4 op x y z / 16 % 256 = 23 → G := fun {op x y z G} ⟨h1, h2⟩ h => by unfold fn_code.ins at h; omega
  revert h
  unfold fn_code.arm64_ins
  dsimp only
  refine pick (fun _ => ins (by decide)) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun c _ => c) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun _ => pick (fun _ => zero) fun _ => ins (by decide)) fun _ =>
    pick (fun _ => pick (fun _ => zero) fun _ => ins (by decide)) fun _ => pick (fun _ => pick (fun _ => zero) fun _ => ?_) fun _ => pick (fun _ => ?_) fun _ => pick (fun _ => zero) fun _ => ?_
  · unfold fn_code.arm64_sel; dsimp only; exact pick (fun _ => zero) fun _ => ins (by decide)
  · unfold fn_code.arm64_rri fn_code.arm64_sp; dsimp only
    exact pick (fun _ => pick (fun _ => pick (fun _ => zero) fun _ => pick (fun _ => ins (by decide)) fun _ => ins (by decide)) fun _ => pick (fun _ => zero) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun _ => ins (by decide)) fun _ => zero) fun _ =>
      pick (fun _ => zero) fun _ => pick (fun _ => pick (fun _ => zero) fun _ => ins (by decide)) fun _ => pick (fun _ => zero) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun _ => ins (by decide)) fun _ => zero
  · unfold fn_code.arm64_rrr; dsimp only
    exact pick (fun _ => zero) fun _ => pick (fun _ => pick (fun _ => zero) fun _ => ins (by decide)) fun _ => pick (fun _ => zero) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun _ => zero) fun _ => pick (fun _ => ins (by decide)) fun _ =>
      pick (fun _ => ins (by decide)) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun _ => ins (by decide)) fun _ => pick (fun _ => ins (by decide)) fun _ => zero

/-- So the words at the places that the relocations name are calls: 37 stands in their highest six bits. -/
theorem calls_are {code rel own cal : List Nat} {file : ByteArray} (hc : nums file = code) (small : file.size ≤ 960)
    (count : fn_prog.count_calls (made code rel own cal (machine true)).prog (made code rel own cal (machine true)).n = rel.length / 24) : ∀ x ∈ callsIn rel, (Ode.Enc.le file x.1 4).getD 0 / 67108864 = 37 := by
  subst hc
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have S : Scan file true (fn_prog.scan_n words.clear (nums file) (machine true) (nums file).length) := scan small _
  obtain ⟨i, hi, h23, at'⟩ := relocs_are S small count j (List.mem_range.mp hj)
  obtain ⟨n0, nx⟩ := S.next i hi
  have within := S.within (i := i + 1) (by omega)
  have len := (ins_fine (arm := true) (calls := fun _ => none) (callee := "") (code := file) (pos := place (fn_prog.scan_n words.clear (nums file) (machine true) (nums file).length) i) (by omega)).1 h23
  rw [nx, len] at within
  generalize place (fn_prog.scan_n words.clear (nums file) (machine true) (nums file).length) i = pos at *
  dsimp only
  rw [at', ite_eq_left rfl, Nat.add_zero]
  have within : pos + 4 ≤ file.size := within
  unfold fn_prog.ins_at at h23
  rw [ite_eq_right (show ¬machine true = 62 by decide)] at h23
  have w := only_call h23
  have b : ∀ k, k < 4 → (file.get! (pos + k)).toNat = fn_prog.byte_at (nums file) (pos + k) ∧ fn_prog.byte_at (nums file) (pos + k) < 256 := fun k hk => by
    unfold fn_prog.byte_at
    rw [nums_length, ite_eq_left (by omega), get_nums]; exact ⟨rfl, UInt8.toNat_lt _⟩
  unfold Ode.Enc.le
  rw [ite_eq_left within]
  show ((((0 * 256 + (file.get! (pos + 3)).toNat) * 256 + (file.get! (pos + 2)).toNat) * 256 + (file.get! (pos + 1)).toNat) * 256 + (file.get! pos).toNat) / 67108864 = 37
  obtain ⟨e0, l0⟩ := b 0 (by decide); obtain ⟨e1, l1⟩ := b 1 (by decide); obtain ⟨e2, l2⟩ := b 2 (by decide); obtain ⟨e3, l3⟩ := b 3 (by decide)
  rw [Nat.add_zero] at e0 l0
  rw [e0, e1, e2, e3]
  unfold fn_prog.bytes_at at w
  clear nx len b h23 at' S count n0 hi hj e0 e1 e2 e3
  generalize fn_prog.byte_at (nums file) pos = x0 at *; generalize fn_prog.byte_at (nums file) (pos + 1) = x1 at *; generalize fn_prog.byte_at (nums file) (pos + 2) = x2 at *; generalize fn_prog.byte_at (nums file) (pos + 3) = x3 at *
  generalize fn_prog.byte_at (nums file) (pos + 4) = x4 at *; generalize fn_prog.byte_at (nums file) (pos + 5) = x5 at *; generalize fn_prog.byte_at (nums file) (pos + 6) = x6 at *; generalize fn_prog.byte_at (nums file) (pos + 7) = x7 at *
  rw [show x0 + x1 * 256 + x2 * 65536 + x3 * 16777216 + x4 * 4294967296 + x5 * 1099511627776 + x6 * 281474976710656 + x7 * 72057594037927936 = x0 + x1 * 256 + x2 * 65536 + x3 * 16777216 + 4294967296 * (x4 + x5 * 256 + x6 * 65536 + x7 * 16777216) by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at w
  rw [show (((0 * 256 + x3) * 256 + x2) * 256 + x1) * 256 + x0 = 2483027968 by omega]

/-! ## The object -/

/-- The object that Ode writes for the parts that `ode_verify` finds in a file. `called`: the text of the contract of the function that it calls, or nothing. -/
def objectOf (file called : ByteArray) : Object :=
  let P := partsOf (nums file) (nums called)
  oneFile (P.mach == 183) (contractName (bytesOf P.acc)) (bytesOf P.code) (if called.size = 0 then none else some (contractName called)) (callsIn P.rel) (bytesOf P.acc) (bytesOf P.prf)

/-- A text that `fn_contract` reads has at most 65,535 bytes. -/
theorem fair_small {l : List Nat} (h : Fair (told l)) : l.length ≤ 65535 := by
  unfold told fn_contract.read_contract at h
  by_cases c : l.length > 65535
  · rw [ite_eq_left c] at h; exact absurd h (not_bad tab_clear)
  · omega

/-- The part of a list that is there. -/
theorem text_of {l : List Nat} {at' n : Nat} (bytes : ∀ x ∈ l, x < 256) (le : at' + n ≤ l.length) : (bytesOf (odeSlice l at' (at' + n))).size = n ∧ Text l at' (bytesOf (odeSlice l at' (at' + n))) 0 n := by
  have b := nums_bytesOf (l := odeSlice l at' (at' + n)) fun x hx => bytes x (of_slice hx)
  refine ⟨by rw [← nums_length, b, length_slice (by omega) le]; omega, fun i hi => ?_⟩
  rw [Nat.zero_add, ← get_nums, b, get_slice (by omega)]

variable {file called : ByteArray} {want : List Nat}

/-- The names of the two contracts, as `proof-core/Blake3.lean` gives them, are those that `ode_verify` has found. -/
theorem names_are (n : want.length = 52) (A : Accepts (nums file) (nums called) want) :
    contractId (bytesOf (partsOf (nums file) (nums called)).acc) = String.ofList (want.map Char.ofNat) ∧ (∀ c ∈ want, c < 128) ∧ nums (contractName (bytesOf (partsOf (nums file) (nums called)).acc)).toUTF8 = nameL want ∧
      (called.size ≠ 0 → nums (contractName called).toUTF8 = nameL (partsOf (nums file) (nums called)).other) := by
  have fits := A.ends
  have long_ := A.long
  unfold headersAt fn_object.up8 at fits
  have le : accAt (nums file) (nums called) + sizeA (nums file) (nums called) ≤ (nums file).length := by omega
  obtain ⟨size, T⟩ := text_of (l := nums file) nums_lt le
  have small := fair_small A.own
  have own : (partsOf (nums file) (nums called)).acc = odeSlice (nums file) (accAt (nums file) (nums called)) (accAt (nums file) (nums called) + sizeA (nums file) (nums called)) := rfl
  rw [own] at small ⊢
  rw [length_slice (by omega) le] at small
  have name := A.name
  generalize hb : bytesOf (odeSlice _ _ _) = b at *
  rw [← size] at name T le
  obtain ⟨e, low⟩ := name_is (by omega) le T n name
  refine ⟨e, low, by unfold contractName; rw [e]; exact name_bytes low, fun z => ?_⟩
  · have z' : (nums called).length ≠ 0 := by rw [nums_length]; exact z
    have cs := fair_small (A.other z')
    have at' : nameAt (nums file) (nums called) + 135 = accAt (nums file) (nums called) := by
      unfold nameAt accAt callsOne; rw [ite_eq_right z']; unfold fn_object.called_at fn_object.acc_at; omega
    have name := A.theirs z'
    rw [copy_is (by omega), nums_length] at name
    rw [nums_length] at cs
    rw [other_is]
    obtain ⟨e, low⟩ := name_is (l := nums called) (at' := 0) (b := called) (by omega) (by rw [nums_length]; omega) (fun i _ => by rw [Nat.zero_add]; exact get_nums _ _) (by rw [length_slice (by omega) (by omega)]; omega) name
    unfold contractName; rw [e]; exact name_bytes low

theorem rels_good {code rel own cal pb : List Nat} {mach : Nat} (h : fn_verify.verify_code code rel own cal pb mach = 0) : rel.length % 24 = 0 ∧ fn_object.relocs_ok rel mach (rel.length / 24) 0 ≠ 0 := by
  unfold fn_verify.verify_code at h
  dsimp only at h
  by_cases c : rel.length % 24 ≠ 0 ∨ fn_object.relocs_ok rel mach (rel.length / 24) 0 = 0
  · rw [ite_eq_left c] at h; cases h
  · rw [not_or, Decidable.not_not] at c; exact c

/-- **The file is the one that Ode writes for these parts.** -/
theorem object_of (n : want.length = 52) (A : Accepts (nums file) (nums called) want) (hs : 0 < stack1 (told (partsOf (nums file) (nums called)).acc)) : (objectOf file called).file = file := by
  obtain ⟨-, -, ownName, otherName⟩ := names_are n A
  obtain ⟨arm, hm⟩ : ∃ arm, (partsOf (nums file) (nums called)).mach = machine arm := by rcases A.mach with m | m; exact ⟨false, m⟩; exact ⟨true, m⟩
  have count := (A.keeps hs).2
  unfold Parts.fn at count
  have code := A.code
  have few := A.few
  have r0 : callsOne (nums called) = 0 → sizeR (nums file) (nums called) = 0 := fun h => ite_eq_left h
  have c01 : callsOne (nums called) = 0 ∨ callsOne (nums called) = 1 := by unfold callsOne; split; exact .inl rfl; exact .inr rfl
  have ends := A.ends
  have file_ := A.file
  have long_ := A.long
  have head : headersAt (nums file) (nums called) = (nums file).length - 512 - 64 * callsOne (nums called) := rfl
  have size : (nums file).length = headersAt (nums file) (nums called) + 512 + 64 * callsOne (nums called) := by omega
  rw [hm] at file_ count code
  have whole := object_is (arm := arm) (b := nums file) get_lt' n c01 file_ size ends r0
  -- the parts, by their sizes
  have pc : (partsOf (nums file) (nums called)).code = odeSlice (nums file) 64 (64 + sizeT (nums file) (nums called)) := by simp only [partsOf]
  have pr : (partsOf (nums file) (nums called)).rel = odeSlice (nums file) (fn_object.up8 (64 + sizeT (nums file) (nums called))) (fn_object.up8 (64 + sizeT (nums file) (nums called)) + sizeR (nums file) (nums called)) := by simp only [partsOf]
  have pa : (partsOf (nums file) (nums called)).acc = odeSlice (nums file) (accAt (nums file) (nums called)) (accAt (nums file) (nums called) + sizeA (nums file) (nums called)) := by simp only [partsOf]
  have pp : (partsOf (nums file) (nums called)).prf = odeSlice (nums file) (accAt (nums file) (nums called) + sizeA (nums file) (nums called)) (accAt (nums file) (nums called) + sizeA (nums file) (nums called) + sizeP (nums file) (nums called)) := by simp only [partsOf]
  have acc : accAt (nums file) (nums called) = fn_object.sym_at (sizeT (nums file) (nums called)) (sizeR (nums file) (nums called)) + 180 + 95 * callsOne (nums called) := rfl
  have sym : fn_object.sym_at (sizeT (nums file) (nums called)) (sizeR (nums file) (nums called)) = fn_object.up8 (64 + sizeT (nums file) (nums called)) + sizeR (nums file) (nums called) := rfl
  have e8 := up8_is (64 + sizeT (nums file) (nums called))
  have e8' := up8_is (accAt (nums file) (nums called) + sizeA (nums file) (nums called) + sizeP (nums file) (nums called))
  have whole : nums file = headL arm (callsOne (nums called)) (headersAt (nums file) (nums called)) ++
      bodyL (callsOne (nums called)) (partsOf (nums file) (nums called)).code (partsOf (nums file) (nums called)).rel (nameL want) (nameL (partsOf (nums file) (nums called)).other) (partsOf (nums file) (nums called)).acc (partsOf (nums file) (nums called)).prf ++
      upTo8 (accAt (nums file) (nums called) + sizeA (nums file) (nums called) + sizeP (nums file) (nums called)) ++
      headersL (callsOne (nums called)) (sizeT (nums file) (nums called)) (sizeR (nums file) (nums called)) (fn_object.sym_at (sizeT (nums file) (nums called)) (sizeR (nums file) (nums called))) (sizeA (nums file) (nums called)) (sizeP (nums file) (nums called)) := by
    rw [pc, pr, pa, pp, other_is]; exact whole
  have lc : (partsOf (nums file) (nums called)).code.length = sizeT (nums file) (nums called) := by rw [pc, length_slice (by omega) (by omega)]; omega
  have lr : (partsOf (nums file) (nums called)).rel.length = sizeR (nums file) (nums called) := by rw [pr, length_slice (by omega) (by omega)]; omega
  have la : (partsOf (nums file) (nums called)).acc.length = sizeA (nums file) (nums called) := by rw [pa, length_slice (by omega) (by omega)]; omega
  have lp : (partsOf (nums file) (nums called)).prf.length = sizeP (nums file) (nums called) := by rw [pp, length_slice (by omega) (by omega)]; omega
  have other52 : (partsOf (nums file) (nums called)).other.length = 52 := by
    have : nameAt (nums file) (nums called) = fn_object.sym_at (sizeT (nums file) (nums called)) (sizeR (nums file) (nums called)) + 140 := rfl
    rw [other_is, length_slice (by omega) (by omega)]; omega
  have bc := nums_bytesOf (l := (partsOf (nums file) (nums called)).code) fun x hx => nums_lt x (of_slice (pc ▸ hx))
  have ba := nums_bytesOf (l := (partsOf (nums file) (nums called)).acc) fun x hx => nums_lt x (of_slice (pa ▸ hx))
  have bp := nums_bytesOf (l := (partsOf (nums file) (nums called)).prf) fun x hx => nums_lt x (of_slice (pp ▸ hx))
  have br : ∀ j, odeGet (partsOf (nums file) (nums called)).rel j < 256 := fun j => by
    by_cases c : j < sizeR (nums file) (nums called)
    · rw [pr, get_slice (by omega)]; exact get_lt' _
    · unfold odeGet; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
  apply nums_inj
  unfold objectOf
  dsimp only
  have some_ := A.some_
  obtain ⟨r24, rok⟩ := rels_good code
  clear pc pr pa pp file_ size A
  generalize partsOf (nums file) (nums called) = P at *
  generalize headersAt (nums file) (nums called) = sh at *; generalize accAt (nums file) (nums called) = ac at *; generalize fn_object.sym_at (sizeT (nums file) (nums called)) (sizeR (nums file) (nums called)) = s at *
  generalize sizeT (nums file) (nums called) = tt at *; generalize sizeR (nums file) (nums called) = rr at *; generalize sizeA (nums file) (nums called) = aa at *; generalize sizeP (nums file) (nums called) = pp at *
  have sc : (bytesOf P.code).size = tt := by rw [← nums_length, bc, lc]
  have sa : (bytesOf P.acc).size = aa := by rw [← nums_length, ba, la]
  have sp : (bytesOf P.prf).size = pp := by rw [← nums_length, bp, lp]
  have l59 : ∀ {s : String} {l : List Nat}, nums s.toUTF8 = nameL l → l.length = 52 → s.toUTF8.size = 59 := fun h n => by rw [← nums_length, h]; unfold nameL; rw [List.length_append, n]; rfl
  have own59 := l59 ownName n
  have start_ : contractName (bytesOf P.acc) ≠ "_start" := fun e => by rw [e] at own59; exact absurd own59 (by decide)
  rw [hm, show (machine arm == 183) = arm by cases arm <;> rfl]
  rcases c01 with c | c
  · have z : called.size = 0 := by rw [← nums_length]; unfold callsOne at c; split at c <;> omega
    have r := r0 c
    have none : P.rel = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ac = s + 180 := by omega
    rw [ite_eq_left z, none, show callsIn [] = [] from rfl]
    rw [c, none] at whole
    refine (file_none (s := s) (sh := sh) start_ own59 (by rw [sc]; omega) (by rw [sa, sp]; omega)).trans (Eq.trans ?_ whole.symm)
    rw [bc, ba, bp, ownName, sc, sa, sp, r]; rfl
  · have z : called.size ≠ 0 := by rw [← nums_length]; unfold callsOne at c; split at c <;> omega
    have r := some_ (by rw [nums_length]; exact z)
    obtain rfl : ac = s + 275 := by omega
    have other59 := l59 (otherName z) other52
    have cn : callsIn P.rel ≠ [] := fun e => by have := congrArg List.length e; unfold callsIn at this; rw [List.length_map, List.length_range, List.length_nil] at this; omega
    have places : arm = true → ∀ x ∈ callsIn P.rel, (Ode.Enc.le (bytesOf P.code) x.1 4).getD 0 / 67108864 = 37 := fun h => by
      subst h; exact calls_are bc (by omega) count
    have one_ : ∀ x ∈ callsIn P.rel, x.2 = 1 := fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; rfl
    rw [ite_eq_right z]
    rw [c] at whole
    refine (file_some (rel := P.rel) (s := s) (sh := sh) start_ own59 other59 cn ((relocations_are places one_).trans (rels_are br r24 rok)) (by omega) (by rw [sc, lr]; omega) (by rw [sa, sp]; omega)).trans (Eq.trans ?_ whole.symm)
    rw [bc, ba, bp, ownName, otherName z, sc, sa, sp, lr]

end OdeVerify
