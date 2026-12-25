import Accepted
import ReadX86
import ReadArm
/-!
# The code of a function

`fn_prog` reads the code from its first byte to its last. Each instruction that it knows stands, by the table, where it says; so the program made of them is what the machine runs.
-/

namespace OdeVerify

open Ode (Instr Program)

/-- The number of the machine decides which of the two is asked. -/
theorem ins_fine {arm : Bool} {calls : Ode.Decode.Calls} {callee : String} {code : ByteArray} {pos : Nat} (small : code.size < 4294967296) :
    Fine arm calls callee code pos (fn_prog.ins_at (nums code) pos (machine arm)) := by
  unfold fn_prog.ins_at
  cases arm
  · rw [ite_eq_left (show machine false = 62 from rfl)]; exact x86_fine small
  · rw [ite_eq_right (show ¬ machine true = 62 by decide)]; exact arm_fine small

/-! ## Where the instructions start -/

/-- Where instruction i of those that were read starts, and after the last one where the reading has come to. -/
def place (o : List Nat) (i : Nat) : Nat := if i < words.at o 1000 then words.at o i else words.at o 1001

/-- What has been read so far: instructions that lie one after another, from the first byte on. -/
structure Scan (code : ByteArray) (arm : Bool) (o : List Nat) : Prop where
  tab : Tab o
  few : words.at o 1000 ≤ 240
  upto : words.at o 1001 ≤ code.size
  first : place o 0 = 0
  next : ∀ i, i < words.at o 1000 → fn_prog.ins_at (nums code) (place o i) (machine arm) % 16 ≠ 0 ∧ place o (i + 1) = place o i + fn_prog.ins_at (nums code) (place o i) (machine arm) % 16

variable {code : ByteArray} {arm : Bool} {o : List Nat}

theorem Scan.step (S : Scan code arm o) (small : code.size ≤ 960) : Scan code arm (fn_prog.scan_step o (nums code) (machine arm)) := by
  unfold fn_prog.scan_step
  dsimp only [fn_prog.READ, fn_prog.COUNT]
  rw [nums_length]
  split
  · exact S
  next h =>
  split
  · exact S
  next h' =>
  obtain ⟨T, few, upto, first, next⟩ := S
  generalize hn : fn_prog.ins_at (nums code) (words.at o 1001) (machine arm) % 16 = n at *
  have T1 := T.put (i := words.at o 1000) (by omega) (words.at o 1001)
  have T2 := T1.put (i := 1000) (by omega) (words.at o 1000 + 1)
  have T3 := T2.put (i := 1001) (by omega) (words.at o 1001 + n)
  have at' : ∀ j, words.at (words.put (words.put (words.put o (words.at o 1000) (words.at o 1001)) 1000 (words.at o 1000 + 1)) 1001 (words.at o 1001 + n)) j =
      if j = 1001 then words.at o 1001 + n else if j = 1000 then words.at o 1000 + 1 else if j = words.at o 1000 then words.at o 1001 else words.at o j := fun j => by
    rw [at_put T2 (by omega), at_put T1 (by omega), at_put T (by omega)]
    repeat' split
    all_goals omega
  generalize words.put (words.put (words.put o (words.at o 1000) (words.at o 1001)) 1000 (words.at o 1000 + 1)) 1001 (words.at o 1001 + n) = o' at *
  have count : words.at o' 1000 = words.at o 1000 + 1 := by rw [at', ite_eq_right (by decide), ite_eq_left rfl]
  have read : words.at o' 1001 = words.at o 1001 + n := by rw [at', ite_eq_left rfl]
  have last : words.at o' (words.at o 1000) = words.at o 1001 := by rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have old : ∀ i, i < words.at o 1000 → words.at o' i = words.at o i := fun i hi => by rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have pl : ∀ i, i ≤ words.at o 1000 → place o' i = place o i := fun i hi => by
    unfold place
    rw [count, ite_eq_left (by omega)]
    split
    · exact old i (by assumption)
    · rw [show i = words.at o 1000 by omega]; exact last
  refine ⟨T3, by omega, by omega, by rw [pl 0 (by omega)]; exact first, fun i hi => ?_⟩
  rw [pl i (by omega)]
  by_cases c : i < words.at o 1000
  · rw [pl (i + 1) (by omega)]; exact next i c
  · have e : place o i = words.at o 1001 := by unfold place; rw [ite_eq_right c]
    have e' : place o' (i + 1) = words.at o' 1001 := by unfold place; rw [ite_eq_right (by omega)]
    rw [e, e', read, hn]; exact ⟨by omega, rfl⟩

theorem scan (small : code.size ≤ 960) (k : Nat) : Scan code arm (fn_prog.scan_n words.clear (nums code) (machine arm) k) := by
  induction k with
  | zero =>
    rw [fn_prog.scan_n, ite_eq_left rfl]
    refine ⟨tab_clear, by rw [at_clear]; omega, by rw [at_clear]; omega, by unfold place; simp only [at_clear]; exact ite_self 0, fun i hi => by rw [at_clear] at hi; omega⟩
  | succ k ih => rw [fn_prog.scan_n, ite_eq_right (by omega), Nat.add_sub_cancel]; exact ih.step small

/-- Each starts after the one before it. -/
theorem Scan.before (S : Scan code arm o) {i j : Nat} (h : i < j) (hj : j ≤ words.at o 1000) : place o i < place o j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := S.next j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · have := ih h (by omega); omega
    · subst h; omega

theorem Scan.within (S : Scan code arm o) {i : Nat} (h : i ≤ words.at o 1000) : place o i ≤ code.size := by
  have := S.upto
  have e : place o (words.at o 1000) = words.at o 1001 := by unfold place; rw [ite_eq_right (by omega)]
  rcases Nat.lt_or_eq_of_le h with h | h
  · have := S.before h (Nat.le_refl _); omega
  · subst h; omega

theorem Scan.follows (S : Scan code arm o) {i : Nat} (h : i < words.at o 1000) : place o i < place o (i + 1) := S.before (Nat.lt_succ_self i) h

/-! ## The operations -/

section
variable {rel : List Nat} {nrel : Nat}

/-- Operation i, as `fn_prog` writes it. -/
def opAt (code : ByteArray) (rel : List Nat) (nrel : Nat) (arm : Bool) (o : List Nat) (i : Nat) : Nat :=
  fn_prog.op_of o (words.at o 1000) rel nrel (machine arm) i (place o i) (fn_prog.ins_at (nums code) (place o i) (machine arm) / 16)

theorem at_lower (S : Scan code arm o) (small : code.size ≤ 960) (k : Nat) (hk : k ≤ words.at o 1000) :
    Tab (fn_prog.lower_n words.clear o (nums code) rel nrel (machine arm) (words.at o 1000) k) ∧
      ∀ i, i < k → words.at (fn_prog.lower_n words.clear o (nums code) rel nrel (machine arm) (words.at o 1000) k) i = opAt code rel nrel arm o i % W64 := by
  have few := S.few
  induction k with
  | zero => rw [fn_prog.lower_n, ite_eq_left rfl]; exact ⟨tab_clear, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨T, old⟩ := ih (by omega)
    rw [fn_prog.lower_n, ite_eq_right (by omega), Nat.add_sub_cancel]
    unfold fn_prog.lower_one
    dsimp only
    have e : words.at o k % 65536 = place o k := by
      have := S.within (i := k) (by omega)
      unfold place at *; rw [ite_eq_left (by omega)] at *; omega
    rw [e]
    refine ⟨T.put (by omega) _, fun i hi => ?_⟩
    rw [at_put T (by omega)]
    split
    · subst i; rfl
    · exact old i (by omega)

theorem has_rel_is (off k : Nat) : fn_prog.has_rel rel off k = 0 ∧ (∀ j, j < k → elf.rd_u64 rel (24 * j) ≠ off) ∨ fn_prog.has_rel rel off k = 1 ∧ ∃ j, j < k ∧ elf.rd_u64 rel (24 * j) = off := by
  induction k with
  | zero => rw [fn_prog.has_rel, ite_eq_left rfl]; exact .inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [fn_prog.has_rel, ite_eq_right (by omega), Nat.add_sub_cancel]
    rcases ih with ⟨h, none'⟩ | ⟨h, j, hj, e⟩
    · rw [h, ite_eq_right (by decide)]
      split
      next e => exact .inr ⟨rfl, k, Nat.lt_succ_self k, e⟩
      next e => exact .inl ⟨rfl, fun j hj => by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with c | c; exact none' j c; subst c; exact e⟩
    · rw [h, ite_eq_left rfl]; exact .inr ⟨rfl, j, by omega, e⟩

/-- The instruction that starts at a byte, if one does. -/
theorem starts_at_is (n at_ k : Nat) (hk : k ≤ n) : fn_prog.starts_at o n at_ k = n ∨ fn_prog.starts_at o n at_ k < k ∧ words.at o (fn_prog.starts_at o n at_ k) = at_ := by
  induction k with
  | zero => rw [fn_prog.starts_at, ite_eq_left rfl]; exact .inl rfl
  | succ k ih =>
    rw [fn_prog.starts_at, ite_eq_right (by omega), Nat.add_sub_cancel]
    split
    next h => exact .inr ⟨by omega, h⟩
    · rcases ih (by omega) with h | ⟨h, e⟩
      · exact .inl h
      · exact .inr ⟨by omega, e⟩

/-- How many calls there are among the first k operations: those whose places these are. -/
theorem count_is (prog : List Nat) (k : Nat) : fn_prog.count_calls prog k = ((List.range k).filter fun i => words.at prog i % 256 == 23).length := by
  induction k with
  | zero => rw [fn_prog.count_calls, ite_eq_left rfl]; rfl
  | succ k ih =>
    rw [fn_prog.count_calls, ite_eq_right (by omega), Nat.add_sub_cancel, ih, List.range_succ, List.filter_append, List.length_append]
    by_cases h : words.at prog k % 256 = 23 <;> simp [h]

/-- If as many different things as there are in a list are in it, there is nothing else in it. -/
theorem all_hit : ∀ {l r : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ r) → r.length ≤ l.length → ∀ x ∈ r, x ∈ l
  | [], r, _, _, h, x, hx => by have : r = [] := List.length_eq_zero_iff.mp (by simpa using h); subst this; exact absurd hx List.not_mem_nil
  | a :: l, r, nd, sub, h, x, hx => by
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have ha := sub a List.mem_cons_self
    by_cases e : x = a
    · subst e; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (all_hit (r := r.erase a) nd (fun y hy => ?_) ?_ x ((List.mem_erase_of_ne e).mpr hx))
      · exact (List.mem_erase_of_ne fun c => na (by rw [← c]; exact hy)).mpr (sub y (List.mem_cons_of_mem _ hy))
      · rw [List.length_erase_of_mem ha]; simp at h; omega
end

/-! ## What an operation stands for, with jumps to instructions and no longer to bytes -/

section
variable {at' : Nat → Nat} {callee : String} {b : Ode.Bind} {op x y z : Nat} {e : List Ode.Stmt}

theorem is_plain (h : Is arm id callee b op x y z e) (h20 : op ≠ 20) (h22 : op ≠ 22) : Is arm at' callee b op x y z e := by
  cases h with
  | movI a c => exact .movI a c
  | mov a c => exact .mov a c
  | bin o a c d f => exact .bin o a c d f
  | binI o a c d f => exact .binI o a c d f
  | zero a c d => exact .zero a c d
  | select o a c d => exact .select o a c d
  | cmp a c => exact .cmp a c
  | cmpI a c => exact .cmpI a c
  | push o a => exact .push o a
  | pop o a => exact .pop o a
  | store o a c => exact .store o a c
  | load o a c => exact .load o a c
  | down o a c d f => exact .down o a c d f
  | up o a c d f => exact .up o a c d f
  | nop => exact .nop
  | jump _ => exact absurd rfl h22
  | branch _ _ => exact absurd rfl h20
  | ret o => exact .ret o
  | retLink o => exact .retLink o
  | call o a => exact .call o a
  | callLink o a => exact .callLink o a

theorem is_jump {k : Nat} (h : Is arm id callee b 22 z 0 0 e) (ht : at' k = z) : Is arm at' callee b 22 k 0 0 e := by
  cases h with
  | bin o _ _ _ _ => omega
  | binI o _ _ _ _ => omega
  | jump a => exact .jump (by rw [ht]; exact a)

theorem is_branch {k : Nat} (h : Is arm id callee b 20 x z 0 e) (ht : at' k = z) (n : Nat) : Is arm at' callee b 20 x k n e := by
  cases h with
  | bin o _ _ _ _ => omega
  | binI o _ _ _ _ => omega
  | branch o a => exact .branch o (by rw [ht]; exact a)
end

section
variable {rel : List Nat} {nrel : Nat} {calls : Ode.Decode.Calls} {callee : String}

/-- What `fn_prog` makes of an instruction that `fn_code` says v of. -/
theorem opAt_is (S : Scan code arm o) {i : Nat} : let v := fn_prog.ins_at (nums code) (place o i) (machine arm) / 16; let w := opAt code rel nrel arm o i
    w = 99 ∨ (v % 256 = 22 ∧ ∃ k, k < words.at o 1000 ∧ place o k = v / 16777216 ∧ w = 22 + k * 256) ∨
      (v % 256 = 20 ∧ ∃ k, k < words.at o 1000 ∧ place o k = v / 16777216 ∧ w = 20 + v / 256 % 256 * 256 + k * 65536 + (i + 1) * 16777216) ∨
      (v % 256 ≠ 22 ∧ v % 256 ≠ 20 ∧ w = v ∧ (v % 256 = 23 → ∃ j, j < nrel ∧ elf.rd_u64 rel (24 * j) = place o i + if arm then 0 else 1)) := by
  dsimp only
  unfold opAt fn_prog.op_of
  generalize fn_prog.ins_at (nums code) (place o i) (machine arm) / 16 = v
  rw [show (if machine arm = 62 then 1 else 0) = if arm then 0 else 1 by cases arm <;> rfl]
  generalize (if arm then 0 else 1) = d
  dsimp only
  split
  next h =>
    split
    · exact .inl rfl
    next hk =>
    have to := (starts_at_is (o := o) (words.at o 1000) (v / 16777216) (words.at o 1000) (Nat.le_refl _)).resolve_left (by omega)
    generalize fn_prog.starts_at o (words.at o 1000) (v / 16777216) (words.at o 1000) = k at *
    have pl : place o k = v / 16777216 := by unfold place; rw [ite_eq_left to.1]; exact to.2
    split
    next h22 => exact .inr (.inl ⟨h22, k, to.1, pl, by unfold fn_prog.pack; omega⟩)
    next h22 => exact .inr (.inr (.inl ⟨by omega, k, to.1, pl, by unfold fn_prog.pack; omega⟩))
  next h =>
    split
    · exact .inl rfl
    next h23 =>
    refine .inr (.inr (.inr ⟨by omega, by omega, rfl, fun c => ?_⟩))
    rcases has_rel_is (rel := rel) (place o i + d) nrel with ⟨h0, -⟩ | ⟨-, hj⟩
    · exact absurd ⟨c, h0⟩ h23
    · exact hj

/-- The relocations are where the calls are: there are as many of one as of the other, and each call has one. -/
theorem relocs_are (S : Scan code arm o) (small : code.size ≤ 960)
    (count : fn_prog.count_calls (fn_prog.lower_n words.clear o (nums code) rel nrel (machine arm) (words.at o 1000) (words.at o 1000)) (words.at o 1000) = nrel) :
    ∀ j, j < nrel → ∃ i, i < words.at o 1000 ∧ fn_prog.ins_at (nums code) (place o i) (machine arm) / 16 % 256 = 23 ∧ elf.rd_u64 rel (24 * j) = place o i + if arm then 0 else 1 := by
  obtain ⟨T, prog⟩ := at_lower (rel := rel) (nrel := nrel) S small (words.at o 1000) (Nat.le_refl _)
  generalize fn_prog.lower_n words.clear o (nums code) rel nrel (machine arm) (words.at o 1000) (words.at o 1000) = p at *
  rw [count_is] at count
  have call : ∀ i, i ∈ (List.range (words.at o 1000)).filter (fun i => words.at p i % 256 == 23) → i < words.at o 1000 ∧ fn_prog.ins_at (nums code) (place o i) (machine arm) / 16 % 256 = 23 ∧
      ∃ j, j < nrel ∧ elf.rd_u64 rel (24 * j) = place o i + if arm then 0 else 1 := fun i hi => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
    have h1 := List.mem_range.mp h1
    have h2 : words.at p i % 256 = 23 := by simpa using h2
    rw [prog i h1] at h2
    refine ⟨h1, ?_⟩
    rcases opAt_is (rel := rel) (nrel := nrel) S (i := i) with h | ⟨-, k, -, -, h⟩ | ⟨-, k, -, -, h⟩ | ⟨-, -, h, hj⟩
    · rw [h] at h2; omega
    · rw [h] at h2; omega
    · rw [h] at h2; omega
    · rw [h] at h2; exact ⟨by omega, hj (by omega)⟩
  have nd : (((List.range (words.at o 1000)).filter fun i => words.at p i % 256 == 23).map fun i => place o i + if arm then 0 else 1).Nodup := by
    refine List.pairwise_map.mpr ((List.nodup_range.filter _).imp_of_mem fun {a b} ha hb ne e => ne ?_)
    have ha := (call a ha).1; have hb := (call b hb).1
    rcases Nat.lt_trichotomy a b with c | c | c
    · have := S.before c (by omega); omega
    · exact c
    · have := S.before c (by omega); omega
  intro j hj
  have hit := all_hit (r := (List.range nrel).map fun j => elf.rd_u64 rel (24 * j)) nd (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, j, hj, e⟩ := call i hi
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, e⟩) (by rw [List.length_map, List.length_map, List.length_range, count]; omega) (elf.rd_u64 rel (24 * j)) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hit
  exact ⟨i, (call i hi).1, (call i hi).2.1, e.symm⟩

/-- Every operation that is known stands for the instruction that is there by the table. -/
theorem knows (S : Scan code arm o) (small : code.size ≤ 960)
    (count : fn_prog.count_calls (fn_prog.lower_n words.clear o (nums code) rel nrel (machine arm) (words.at o 1000) (words.at o 1000)) (words.at o 1000) = nrel)
    (named : ∀ k, (∃ j, j < nrel ∧ elf.rd_u64 rel (24 * j) = k) → calls k = some callee) (others : ∀ k, (∀ j, j < nrel → elf.rd_u64 rel (24 * j) ≠ k) → calls k = none)
    {i : Nat} (hi : i < words.at o 1000) : opAt code rel nrel arm o i = 99 ∨ opAt code rel nrel arm o i < W64 ∧ (opAt code rel nrel arm o i % 256 = 20 → opAt code rel nrel arm o i / 16777216 = i + 1) ∧
      ∃ ins, (∃ n, Ode.SoundObject.Writes (table arm) arm calls code (place o i) ins n) ∧ ins.next = place o (i + 1) ∧
        Is arm (place o) callee ins.bind (opAt code rel nrel arm o i % 256) (opAt code rel nrel arm o i / 256 % 256) (opAt code rel nrel arm o i / 65536 % 256) (opAt code rel nrel arm o i / 16777216) ins.effect := by
  have few := S.few
  obtain ⟨n0, next⟩ := S.next i hi
  have fits := S.within (i := i + 1) (by omega)
  obtain ⟨len, fine⟩ := ins_fine (arm := arm) (calls := calls) (callee := callee) (code := code) (pos := place o i) (by omega)
  have reloc := relocs_are S small count
  have what := opAt_is (rel := rel) (nrel := nrel) S (i := i)
  dsimp only at what
  rw [next] at fits
  have fine := fine n0 fits
  generalize hu : fn_prog.ins_at (nums code) (place o i) (machine arm) = u at *
  generalize opAt code rel nrel arm o i = w at *
  rcases what with h | what
  · exact .inl h
  have call : calls (place o i + u % 16 - 4) = if u / 16 % 256 = 23 then some callee else none := by
    split
    next c =>
      rcases what with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩
      · omega
      · omega
      · refine named _ ?_
        obtain ⟨j, hj, e⟩ := h c
        refine ⟨j, hj, ?_⟩
        rw [e, len c]; cases arm <;> simp <;> omega
    next c =>
      refine others _ fun j hj e => ?_
      obtain ⟨i', hi', c', e'⟩ := reloc j hj
      obtain ⟨-, next'⟩ := S.next i' hi'
      have len' := (ins_fine (arm := arm) (calls := calls) (callee := callee) (code := code) (pos := place o i') (by omega)).1 c'
      rw [len'] at next'
      have ne : i ≠ i' := fun h => by subst h; rw [hu] at c'; exact c c'
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · have := S.before (i := i) (j := i') l (by omega)
        have : place o (i + 1) ≤ place o i' := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt l) with l | l
          · exact Nat.le_of_lt (S.before l (by omega))
          · rw [← l]; exact Nat.le_refl _
        cases arm <;> simp at e' <;> omega
      · have : place o (i' + 1) ≤ place o i := by
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt l) with l | l
          · exact Nat.le_of_lt (S.before l (by omega))
          · rw [← l]; exact Nat.le_refl _
        cases arm <;> simp at e' next' <;> omega
  obtain ⟨small', ins, wr, nx, r⟩ := fine call (fun c => by
    rcases what with ⟨-, k, hk, e, -⟩ | ⟨-, k, hk, e, -⟩ | ⟨h1, h2, -⟩
    · have := S.within (i := k) (by omega); omega
    · have := S.within (i := k) (by omega); omega
    · omega)
  unfold Raw at r
  rcases what with ⟨c, k, hk, e, rfl⟩ | ⟨c, k, hk, e, rfl⟩ | ⟨c1, c2, rfl, -⟩
  · rw [ite_eq_left c] at r
    refine .inr ⟨by omega, fun h => by omega, ins, ⟨_, wr⟩, by rw [nx, next], ?_⟩
    rw [show (22 + k * 256) % 256 = 22 by omega, show (22 + k * 256) / 256 % 256 = k by omega, show (22 + k * 256) / 65536 % 256 = 0 by omega, show (22 + k * 256) / 16777216 = 0 by omega]
    exact is_jump r e
  · rw [ite_eq_right (by omega), ite_eq_left c] at r
    refine .inr ⟨by omega, fun _ => by omega, ins, ⟨_, wr⟩, by rw [nx, next], ?_⟩
    rw [show (20 + u / 16 / 256 % 256 * 256 + k * 65536 + (i + 1) * 16777216) % 256 = 20 by omega, show (20 + u / 16 / 256 % 256 * 256 + k * 65536 + (i + 1) * 16777216) / 256 % 256 = u / 16 / 256 % 256 by omega,
      show (20 + u / 16 / 256 % 256 * 256 + k * 65536 + (i + 1) * 16777216) / 65536 % 256 = k by omega]
    exact is_branch r e _
  · rw [ite_eq_right c1, ite_eq_right c2] at r
    exact .inr ⟨small', fun h => absurd h c2, ins, ⟨_, wr⟩, by rw [nx, next], is_plain r c2 c1⟩
end

/-- **The program that a function's code is.** Each of its instructions is what the bytes at its place are by the table, and `fn_prog`'s operation there stands for it. (What `fn_prog` does not know is not in it. `cfg_verify` finds
that it is never run.) `rel` are the relocations, each of which names the function called. -/
theorem code_is {rel own cal : List Nat} {calls : Ode.Decode.Calls} {callee : String} (small : code.size ≤ 960)
    (count : fn_prog.count_calls (made (nums code) rel own cal (machine arm)).prog (made (nums code) rel own cal (machine arm)).n = rel.length / 24)
    (named : ∀ k, (∃ j, j < rel.length / 24 ∧ elf.rd_u64 rel (24 * j) = k) → calls k = some callee) (others : ∀ k, (∀ j, j < rel.length / 24 → elf.rd_u64 rel (24 * j) ≠ k) → calls k = none) :
    ∃ l : List (Nat × Instr), (∀ x ∈ l, ∃ n, Ode.SoundObject.Writes (table arm) arm calls code x.1 x.2 n) ∧
      ∀ p : Program, p.code = l → ∃ at', Code (made (nums code) rel own cal (machine arm)) arm p at' callee := by
  have S : Scan code arm (fn_prog.scan_n words.clear (nums code) (machine arm) (nums code).length) := scan small _
  have mk : made (nums code) rel own cal (machine arm) = ⟨machine arm, fn_prog.lower_n words.clear (fn_prog.scan_n words.clear (nums code) (machine arm) (nums code).length) (nums code) rel (rel.length / 24) (machine arm)
    (words.at (fn_prog.scan_n words.clear (nums code) (machine arm) (nums code).length) 1000) (words.at (fn_prog.scan_n words.clear (nums code) (machine arm) (nums code).length) 1000),
    words.at (fn_prog.scan_n words.clear (nums code) (machine arm) (nums code).length) 1000, own, cal⟩ := rfl
  rw [mk] at count ⊢
  generalize fn_prog.scan_n words.clear (nums code) (machine arm) (nums code).length = o at *
  clear mk
  have know := fun i hi => knows (i := i) S small count named others hi
  have prog := (at_lower (rel := rel) (nrel := rel.length / 24) S small (words.at o 1000) (Nat.le_refl _)).2
  generalize fn_prog.lower_n words.clear o (nums code) rel (rel.length / 24) (machine arm) (words.at o 1000) (words.at o 1000) = pr at *
  have upTo : ∀ m, m ≤ words.at o 1000 → ∃ l : List (Nat × Instr), (∀ x ∈ l, (∃ k, k < m ∧ x.1 = place o k) ∧ ∃ n, Ode.SoundObject.Writes (table arm) arm calls code x.1 x.2 n) ∧
      ∀ k, k < m → words.at pr k % 256 ≠ 99 → ∃ i, l.lookup (place o k) = some i ∧ i.next = place o (k + 1) ∧
        Is arm (place o) callee i.bind (words.at pr k % 256) (words.at pr k / 256 % 256) (words.at pr k / 65536 % 256) (words.at pr k / 16777216) i.effect := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨[], fun x hx => absurd hx List.not_mem_nil, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨l, each, all⟩ := ih (by omega)
      rcases know m (by omega) with h | ⟨h64, -, i, wr, nx, is⟩
      · refine ⟨l, fun x hx => ⟨?_, (each x hx).2⟩, fun k hk h' => ?_⟩
        · obtain ⟨k, hk, e⟩ := (each x hx).1; exact ⟨k, by omega, e⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with c | c
          · exact all k c h'
          · subst c; rw [prog k (by omega), h] at h'; exact absurd rfl h'
      · refine ⟨l ++ [(place o m, i)], fun x hx => ?_, fun k hk h' => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨⟨k, hk, e⟩, w⟩ := each x hx; exact ⟨⟨k, by omega, e⟩, w⟩
          · cases List.mem_singleton.mp hx; exact ⟨⟨m, by omega, rfl⟩, wr⟩
        · rw [List.lookup_append]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with c | c
          · obtain ⟨j, hj, rest⟩ := all k c h'; exact ⟨j, by rw [hj]; rfl, rest⟩
          · subst c
            have new : l.lookup (place o k) = none := by
              rw [List.lookup_eq_none_iff]
              intro x hx
              obtain ⟨⟨j, hj, e⟩, -⟩ := each x hx
              have := S.before hj (by omega)
              rw [e]; exact bne_iff_ne.mpr (by omega)
            refine ⟨i, by rw [new]; simp [List.lookup], nx, ?_⟩
            rw [prog k (by omega), Nat.mod_eq_of_lt h64]; exact is
  obtain ⟨l, each, all⟩ := upTo _ (Nat.le_refl _)
  refine ⟨l, fun x hx => (each x hx).2, fun p hp => ⟨place o, rfl, S.first, fun k hk h99 => ?_, fun k hk h20 => ?_⟩⟩
  · obtain ⟨i, find, rest⟩ := all k hk h99
    exact ⟨i, by unfold Program.fetch; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hp]; exact find, rest⟩
  · show words.at pr k / 16777216 = k + 1
    have h20 : words.at pr k % 256 = 20 := h20
    rw [prog k hk] at h20 ⊢
    rcases know k hk with h | ⟨h64, z, -⟩
    · rw [h] at h20; omega
    · rw [Nat.mod_eq_of_lt h64] at h20 ⊢; exact z h20

end OdeVerify
