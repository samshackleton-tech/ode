import Contract

/-! When can one memory supply every byte required by a list of pieces?
Addresses may coincide. The file bytes, not the order of loading, must
determine the result. This concerns data in the model, not an ELF loader. -/
namespace PieceLayout
open Ode

structure Layout where
  pieces : List Piece
  base : Nat → Nat

namespace Layout
variable (l : Layout)

/-- Each occurrence of an address makes a demand on memory. -/
def cells : List (Nat × Nat) :=
  l.pieces.zipIdx.flatMap fun (p, k) =>
    p.bytes.zipIdx.map fun (v, j) => (l.base k + j, v)

theorem cell (a v : Nat) : (a, v) ∈ l.cells ↔
    ∃ k p, l.pieces[k]? = some p ∧ ∃ j, p.bytes[j]? = some v ∧ l.base k + j = a := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨p, k⟩, hp, ⟨b, j⟩, hb, eq⟩
    change (l.base k + j, b) = (a, v) at eq
    cases eq
    exact ⟨k, p, hp, j, hb, rfl⟩
  · rintro ⟨k, p, hp, j, hb, rfl⟩
    exact ⟨(p, k), hp, (v, j), hb, rfl⟩

theorem covers {s : State} (atBase : s.data = l.base) (a : Nat) :
    inPieces l.pieces s a = true ↔ ∃ v, (a, v) ∈ l.cells := by
  simp only [inPieces, atBase, List.any_eq_true, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨p, k⟩, hp, here⟩
    change (decide (l.base k ≤ a) && decide (a < l.base k + p.bytes.length)) = true at here
    simp at here
    have h : a - l.base k < p.bytes.length := by omega
    exact ⟨_, (l.cell _ _).mpr ⟨k, p, hp, a - l.base k, List.getElem?_eq_getElem h, by omega⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨k, p, hp, j, byte, rfl⟩ := (l.cell _ _).mp hv
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp byte
    exact ⟨(p, k), hp, by simp [h]⟩

/-- Exact bounds, alignment, byte values and agreement on overlaps. -/
structure Compatible : Prop where
  fits : ∀ k p, l.pieces[k]? = some p →
    l.base k + p.bytes.length < M64 ∧ l.base k % p.align = 0
  octet : ∀ a v, (a, v) ∈ l.cells → v < 256
  agree : ∀ a v w, (a, v) ∈ l.cells → (a, w) ∈ l.cells → v = w

theorem required {s : State} (atBase : s.data = l.base) (ok : Loaded l.pieces s)
    {a v : Nat} (claim : (a, v) ∈ l.cells) : (s.mem a).val = v := by
  obtain ⟨k, p, hp, j, byte, rfl⟩ := (l.cell _ _).mp claim
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp byte
  rw [← atBase]
  exact (ok k p hp).2.2 j h

theorem necessary {s : State} (atBase : s.data = l.base) (ok : Loaded l.pieces s) : l.Compatible := by
  constructor
  · intro k p hp
    rw [← atBase]
    exact ⟨(ok k p hp).1, (ok k p hp).2.1⟩
  · intro a v claim
    rw [← l.required atBase ok claim]
    exact (s.mem a).isLt
  · intro a v w h g
    exact (l.required atBase ok h).symm.trans (l.required atBase ok g)

/-- Put a byte at each address requested, leaving all other bytes alone. -/
def install (s : State) : State :=
  let requests := l.cells
  { s with data := l.base, mem := fun a =>
      match requests.lookup a with
      | some v => Fin.ofNat 256 v
      | none => s.mem a }

theorem outside (s : State) {a : Nat} (free : ∀ v, (a, v) ∉ l.cells) :
    (l.install s).mem a = s.mem a := by
  have miss : l.cells.lookup a = none := by
    apply List.lookup_eq_none_iff.mpr
    rintro ⟨b, v⟩ h
    have : a ≠ b := fun eq => free v (eq.symm ▸ h)
    simp [this]
  simp [install, miss]

private theorem atCell (ok : l.Compatible) {a v : Nat} (h : (a, v) ∈ l.cells) :
    l.cells.lookup a = some v := by
  cases hit : l.cells.lookup a with
  | none => exact absurd (List.lookup_eq_none_iff.mp hit (a, v) h) (by simp)
  | some w =>
    obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp hit
    have m : (a, w) ∈ l.cells := by rw [eq]; simp
    rw [ok.agree a w v m h]

theorem loaded (ok : l.Compatible) (s : State) : Loaded l.pieces (l.install s) := by
  intro k p hp
  obtain ⟨endAt, align⟩ := ok.fits k p hp
  refine ⟨endAt, align, ?_⟩
  intro j h
  have cell := (l.cell _ _).mpr ⟨k, p, hp, j, List.getElem?_eq_getElem h, rfl⟩
  simp only [install, l.atCell ok cell, Fin.val_ofNat, Nat.mod_eq_of_lt (ok.octet _ _ cell)]

theorem exists_iff (s : State) :
    (∃ t : State, t.data = l.base ∧ Loaded l.pieces t ∧
      ∀ a, (∀ v, (a, v) ∉ l.cells) → t.mem a = s.mem a) ↔ l.Compatible := by
  constructor
  · rintro ⟨_, hd, h, _⟩; exact l.necessary hd h
  · exact fun h => ⟨l.install s, rfl, l.loaded h s, fun _ => l.outside s⟩

/-- For small examples, compare every demand with the first at its address. -/
def fits : Bool :=
  let requests := l.cells
  (l.pieces.zipIdx.all fun x => l.base x.2 + x.1.bytes.length < M64 && l.base x.2 % x.1.align == 0) &&
    requests.all fun x => x.2 < 256 && requests.lookup x.1 == some x.2

theorem fits_iff : l.fits = true ↔ l.Compatible := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨ends, first⟩
    refine ⟨fun i p h => ends (p, i) h, fun a v h => (first (a, v) h).1, ?_⟩
    intro a v w hv hw
    exact Option.some.inj ((first (a, v) hv).2.symm.trans (first (a, w) hw).2)
  · intro ok
    constructor
    · rintro ⟨p, i⟩ h; exact ok.fits i p h
    · rintro ⟨a, b⟩ h; exact ⟨ok.octet a b h, l.atCell ok h⟩

end Layout

/-- Three bytes at 512 and two at 514 share the last byte of the first piece. -/
def pair (v : Nat) : Layout :=
  ⟨[⟨[4, 5, 6], 8⟩, ⟨[v, 7], 2⟩], fun i => if i = 0 then 512 else 514⟩

theorem overlap (v : Nat) : (pair v).Compatible ↔ v = 6 := by
  constructor
  · intro ok
    exact ok.agree 514 v 6 (by simp [Layout.cells, pair, List.zipIdx])
      (by simp [Layout.cells, pair, List.zipIdx])
  · rintro rfl; exact (pair 6).fits_iff.mp (by decide)

/-- Alignment, the strict end bound and byte width matter independently. -/
theorem edges :
    (Layout.mk [⟨[255], 8⟩] (fun _ => 512)).Compatible ∧
    ¬(Layout.mk [⟨[255], 8⟩] (fun _ => 513)).Compatible ∧
    ¬(Layout.mk [⟨[256], 8⟩] (fun _ => 512)).Compatible ∧
    (Layout.mk [⟨[1], 1⟩] (fun _ => M64 - 2)).Compatible ∧
    ¬(Layout.mk [⟨[1], 1⟩] (fun _ => M64 - 1)).Compatible := by
  simp only [← Layout.fits_iff]
  decide

end PieceLayout

#print axioms PieceLayout.Layout.covers
#print axioms PieceLayout.Layout.required
#print axioms PieceLayout.Layout.necessary
#print axioms PieceLayout.Layout.outside
#print axioms PieceLayout.Layout.loaded
#print axioms PieceLayout.Layout.exists_iff
#print axioms PieceLayout.Layout.fits_iff
#print axioms PieceLayout.overlap
#print axioms PieceLayout.edges
