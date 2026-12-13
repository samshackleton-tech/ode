import LibraryChoice

/-! A bound on how many distinct libraries it takes to expose a wrong
answer. The number of inputs and switches is not bounded. -/
namespace LibraryChoice
open Checksum

variable {I S : Type} {lib : I → Ops S} {s : S} {x : Byte} {j k : Nat}

def Every (lib : I → Ops S) : Prop := Portable lib (fun _ => True)

/-- A list limits which libraries may participate, not how often each
may be used. Repetitions in the list give no additional choices. -/
def Groups (lib : I → Ops S) (k : Nat) : Prop :=
  ∀ team : List I, team.length ≤ k → Portable lib (· ∈ team)

def Via (lib : I → Ops S) (j : Nat) (s : S) (x : Byte) : Prop :=
  ∃ team : List I, team.length ≤ j ∧ Live lib (· ∈ team) s x

theorem Via.more (h : Via lib j s x) (le : j ≤ k) : Via lib k s x := by
  obtain ⟨t, len, a⟩ := h
  exact ⟨t, Nat.le_trans len le, a⟩

theorem Via.start (lib : I → Ops S) (i : I) : Via lib 1 (lib i).init 0 :=
  ⟨[i], Nat.le_refl _, .start i (List.mem_cons_self ..)⟩

theorem Via.feed (h : Via lib j s x) (i : I) (b : Byte) :
    Via lib (j+1) ((lib i).update s b) (x ^^^ b) := by
  obtain ⟨t, len, a⟩ := h
  refine ⟨i :: t, Nat.succ_le_succ len, .feed ?_ i b (List.mem_cons_self ..)⟩
  exact a.grow fun _ h => List.mem_cons_of_mem _ h

/-- If there is room for one more library, anyone can ask. -/
theorem Via.any (h : Via lib j s x) (ok : Groups lib k) (lt : j < k) (i : I) :
    (lib i).finish s = x := by
  obtain ⟨t, len, a⟩ := h
  exact ok (i :: t) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt len lt))
    (a.grow fun _ h => List.mem_cons_of_mem _ h) (List.mem_cons_self ..)

/-- At the limit, someone on the team can still ask. -/
theorem Via.someone (h : Via lib k s x) (ok : Groups lib k) :
    ∃ i, (lib i).finish s = x := by
  obtain ⟨t, len, a⟩ := h
  obtain ⟨i, hi⟩ := a.used
  exact ⟨i, ok t len a hi⟩

/-- If one more library reaches no new storage state, the old pairs
already form a common interpretation. It suffices for the last team
to have *one* correct reader because every reader agrees on old states. -/
theorem closed (ok : Groups lib k) (lo : 1 ≤ j) (lt : j < k)
    (stable : ∀ t y, Via lib (j+1) t y → ∃ z, Via lib j t z) : Every lib := by
  refine common.mpr ⟨Via lib j, ?_⟩
  intro i _
  refine ⟨(Via.start _ _).more lo, ?_, fun _ _ h => h.any ok lt i⟩
  intro t y b h
  have next := h.feed i b
  obtain ⟨z, prior⟩ := stable _ _ next
  obtain ⟨a, rd⟩ := (next.more lt).someone ok
  have eq := (prior.any ok lt a).symm.trans rd
  exact eq ▸ prior

theorem growth (ok : Groups lib k) (bad : ¬ Every lib) (lo : 1 ≤ j) (lt : j < k) :
    ∃ t y, Via lib (j+1) t y ∧ ¬ ∃ z, Via lib j t z := by
  apply Classical.byContradiction
  intro none
  apply bad
  exact closed ok lo lt fun t y h => Classical.byContradiction fun miss => none ⟨t,y,h,miss⟩

private def encode (lib : I → Ops S) (i : I) (x : Byte) := (lib i).update (lib i).init x

private theorem represented (lib : I → Ops S) (i : I) (x : Byte) :
    Live lib (· ∈ [i]) (encode lib i x) x := by
  have a : Live lib (· ∈ [i]) (lib i).init 0 := .start i (List.mem_cons_self ..)
  simpa [encode] using a.feed i x (List.mem_cons_self ..)

private theorem first (lib : I → Ops S) (i : I) (x : Byte) :
    Via lib 1 (encode lib i x) x := ⟨[i], Nat.le_refl _, represented lib i x⟩

/-- If every single-library history with checksum x ends in the same
state, any library can continue it from its own encoding of x. -/
theorem spare (ok : Groups lib k) (two : 2 ≤ k) (bad : ¬ Every lib) :
    ∃ i s x, Via lib 1 s x ∧ s ≠ (lib i).update (lib i).init x := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine common.mpr ⟨Via lib 1, ?_⟩
  intro i _
  refine ⟨Via.start _ _, ?_, fun _ _ h => h.any ok two i⟩
  intro t y b h
  have eq : t = encode lib i y := Classical.byContradiction fun diff => none ⟨i,t,y,h,diff⟩
  rw [eq]
  exact ⟨[i], Nat.le_refl _, (represented lib i y).feed i b (List.mem_cons_self ..)⟩

/-- A failing family whose pairs work already uses at least 257 different
storage states in sessions that never switch. -/
private theorem seed (ok : Groups lib k) (two : 2 ≤ k) (bad : ¬ Every lib) :
    ∃ xs : List S, xs.Nodup ∧ xs.length = 257 ∧ ∀ s ∈ xs, ∃ x, Via lib 1 s x := by
  obtain ⟨i,t,y,h,extra⟩ := spare ok two bad
  let emit := fun a : Fin (2^8) => encode lib i (BitVec.ofFin a)
  have read (a : Fin (2^8)) : (lib i).finish (emit a) = BitVec.ofFin a :=
    (first lib i (BitVec.ofFin a)).any ok two i
  let states := (List.finRange (2^8)).map emit
  have nd : states.Nodup := by
    unfold states
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro a b ne eq
    have same := congrArg (lib i).finish eq
    rw [read, read] at same
    exact ne (congrArg BitVec.toFin same)
  have fresh : t ∉ states := by
    intro inside
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp inside
    have agree := (h.any ok two i).symm.trans (read a)
    exact extra (congrArg (encode lib i) agree.symm)
  refine ⟨t :: states, List.nodup_cons.mpr ⟨fresh,nd⟩, ?_, ?_⟩
  · simp [states]
  · intro s member
    rcases List.mem_cons.mp member with rfl | inside
    · exact ⟨_,h⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp inside
      exact ⟨_,first lib i (BitVec.ofFin a)⟩

/-- Count distinct concrete states rather than pairs. -/
theorem count (ok : Groups lib k) (two : 2 ≤ k) (bad : ¬ Every lib)
    (lo : 1 ≤ j) (hi : j ≤ k) :
    ∃ xs : List S, xs.Nodup ∧ xs.length = 256 + j ∧ ∀ s ∈ xs, ∃ x, Via lib j s x := by
  cases j with
  | zero => omega
  | succ n =>
    induction n with
    | zero => exact seed ok two bad
    | succ n ih =>
      obtain ⟨xs,nd,len,prior⟩ := ih (by omega) (by omega)
      obtain ⟨t,y,next,fresh⟩ := growth ok bad (j := n+1) (by omega) hi
      have different : t ∉ xs := fun h => fresh (prior _ h)
      refine ⟨t :: xs, List.nodup_cons.mpr ⟨different,nd⟩, by rw [List.length_cons,len]; omega, ?_⟩
      intro s member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact ⟨_,next⟩
      · obtain ⟨x, h⟩ := prior _ earlier
        exact ⟨x, h.more (by omega)⟩

/-- With at most r states beyond the 256 necessary for XOR, it suffices
to consider groups of size at most max(2,r+1), even for an infinite family. -/
theorem sufficient {r : Nat} (states : List S) (cover : ∀ s, s ∈ states)
    (limit : states.length ≤ 256 + r) : Every lib ↔ Groups lib (max 2 (r+1)) := by
  refine ⟨fun all team _ => Portable.restrict all (fun _ _ => trivial), ?_⟩
  intro ok
  apply Classical.byContradiction
  intro bad
  obtain ⟨xs,nd,len,_⟩ := count ok (Nat.le_max_left ..) bad (by omega) (Nat.le_refl _)
  have bound := nd.length_le_of_subset (l₂ := states) (fun {a} _ => cover a)
  omega

end LibraryChoice

#print axioms LibraryChoice.Via.more
#print axioms LibraryChoice.Via.start
#print axioms LibraryChoice.Via.feed
#print axioms LibraryChoice.Via.any
#print axioms LibraryChoice.Via.someone
#print axioms LibraryChoice.closed
#print axioms LibraryChoice.growth
#print axioms LibraryChoice.spare
#print axioms LibraryChoice.count
#print axioms LibraryChoice.sufficient
