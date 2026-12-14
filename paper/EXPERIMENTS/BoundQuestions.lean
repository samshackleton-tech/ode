import TwoBounds
import SpareQuestions

/-! If inclusion fails, how many observations of complete messages
can stand in for it? Each question starts a fresh session. The only
observation is the last byte returned. -/
namespace BoundQuestions
open OneAnswer LiveStates TwoBounds
open WideFacts (Fits)
open SpareQuestions (Message Plan path ideal askAll)
open SpareWalk (checksum)

variable {n j k : Nat} {J : Fits n j} {K : Fits n k} {qs : List Message}

def Right {S : Type} (p : Steps S) (m : Message) := Answer p m.1 m.2 (checksum m.1 m.2)

def Enough (J : Fits n j) (K : Fits n k) (qs : List Message) :=
  ∀ p, Given p J K → (∀ m ∈ qs, Right p m) → Correct p

def Pairs (qs : List Message) := ∀ a b, ∃ rest, (a,b::rest) ∈ qs

/-- The exceptional transition can be reserved for any ordered
pair. A question that starts differently can never observe it. -/
theorem necessary (space : 256 ≤ k) (gap : k < j) (ok : Enough J K qs) : Pairs qs := by
  intro a b
  apply Classical.byContradiction
  intro miss
  have room := Nat.lt_of_lt_of_le gap J.2
  apply wrong space room a b
  apply ok _ (promises space room a b _ J K gap)
  intro m hit
  refine (reply space room a b _ m.1 m.2 _ ?_).mpr rfl
  intro rest same
  have occurs : (a,b::rest) ∈ qs := (show m = (a,b::rest) from same) ▸ hit
  exact False.elim (miss ⟨rest,occurs⟩)

private def key (m : Message) := 256 * m.1.toNat + (m.2.headD 0).toNat

theorem lower (all : Pairs qs) : 65536 ≤ qs.length := by
  have sub : List.range 65536 ⊆ qs.map key := by
    intro i hit
    have lt := List.mem_range.mp hit
    obtain ⟨rest,mem⟩ := all (BitVec.ofNat 8 (i/256)) (BitVec.ofNat 8 i)
    refine List.mem_map.mpr ⟨_,mem,?_⟩
    simp [key,BitVec.toNat_ofNat]; omega
  simpa only [List.length_range,List.length_map] using List.nodup_range.length_le_of_subset sub

/-- One triple per pair, always ending in zero. -/
def questions : List Message :=
  (List.range 65536).map fun i => (BitVec.ofNat 8 (i / 256), [BitVec.ofNat 8 i, 0])

private theorem includes (a b : B) : (a,[b,0]) ∈ questions := by
  refine List.mem_map.mpr ⟨256*a.toNat + b.toNat,List.mem_range.mpr (by omega),?_⟩
  simp only [Prod.mk.injEq,List.cons.injEq]
  refine ⟨BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_,trivial⟩
  all_goals simp only [BitVec.toNat_ofNat]; omega

theorem upper (J : Fits n j) (K : Fits n k) (bound : n ≤ k + 1) :
    Enough J K questions ∧ questions.length = 65536 := by
  refine ⟨?_,by rw [questions,List.length_map,List.length_range]⟩
  intro p given yes
  apply one given bound
  intro x b
  obtain ⟨s,i,t,f,last⟩ := yes _ (includes x b)
  refine ⟨s,t,i,f,?_⟩
  simpa [checksum,More,Last] using last

/-! Keep the same adaptive questions as in the spare-state experiment.
These operations are total: at every branch the reply is a byte. -/
variable {S T : Type} {p : Steps S} {q : Steps T} {t : Plan}

def Yes (p : Steps S) : Plan → Prop
  | .stop y => y = true
  | .ask m branch => ∃ y, Answer p m.1 m.2 y ∧ Yes p (branch (some y))

def Decides (J : Fits n j) (K : Fits n k) (t : Plan) :=
  ∀ p, Given p J K → (Yes p t ↔ Correct p)

private theorem follow (right : Correct p) (t : Plan) (yes : Yes p t)
    (sameReplies : ∀ m ∈ path t, Right q m) : Yes q t := by
  induction t with
  | stop => exact yes
  | ask m branch ih =>
    obtain ⟨y,reply,rest⟩ := yes
    have same : y = checksum m.1 m.2 := (right _ _ _).mp reply
    subst y
    exact ⟨_,sameReplies m (List.mem_cons_self ..),
      ih (ideal m) rest (fun z mem => sameReplies z (List.mem_cons_of_mem _ mem))⟩

/-- Follow a genuine library that always gives the right answer.
On this path the worst-case lower bound holds, even if each new
question depends on all earlier replies. -/
theorem adaptive (space : 256 ≤ k) (gap : k < j) (ok : Decides J K t) :
    Pairs (path t) ∧ 65536 ≤ (path t).length := by
  have room := Nat.lt_of_lt_of_le gap J.2
  let v := pack space room (0 ^^^ 0)
  have good : Correct (table space room 0 0 v) :=
    fun x bs z => reply space room 0 0 v x bs z (fun _ _ => rfl)
  have yes := (ok _ (promises space room 0 0 v J K gap)).mpr good
  have all : Enough J K (path t) :=
    fun _ offer same => (ok _ offer).mp (follow good t yes same)
  have cover := necessary space gap all
  exact ⟨cover,lower cover⟩

private theorem serial (qs : List Message) : Yes p (askAll qs) ↔ ∀ m ∈ qs, Right p m := by
  induction qs with
  | nil => simp [askAll,Yes]
  | cons m qs ih =>
    rw [askAll,Yes]
    constructor
    · rintro ⟨y,reply,rest⟩
      split at rest
      · next same =>
        have eq : y = checksum m.1 m.2 := Option.some.inj same
        subst y
        intro z mem
        rcases List.mem_cons.mp mem with rfl | hit
        · exact reply
        · exact ih.mp rest z hit
      · cases rest
    · intro all
      refine ⟨_,all _ (List.mem_cons_self ..),?_⟩
      rw [ideal,ite_eq_left rfl]
      exact ih.mpr (fun _ h => all _ (List.mem_cons_of_mem _ h))

/-- Bound the number of questions on every branch, not just the
one with the expected replies. -/
def Within : Plan → Nat → Prop
  | .stop _, _ => True
  | .ask _ _, 0 => False
  | .ask _ branch, n+1 => ∀ y, Within (branch y) n

private theorem cost (qs : List Message) : Within (askAll qs) qs.length := by
  induction qs with
  | nil => trivial
  | cons m tail ih =>
    rw [askAll,List.length_cons,Within]
    intro y; split
    · exact ih
    · trivial

private theorem series {m : Nat} (h : Enough J K qs ∧ qs.length = m) :
    Decides J K (askAll qs) ∧ Within (askAll qs) m ∧ (path (askAll qs)).length = m := by
  obtain ⟨ok,rfl⟩ := h
  refine ⟨?_,cost qs,?_⟩
  · intro q h; rw [serial]
    exact ⟨ok q h,fun good _ _ => (good _ _ _).mpr rfl⟩
  · have exactPath (ms : List Message) : path (askAll ms) = ms := by
      induction ms with
      | nil => rfl
      | cons m tail ih => simp [path,askAll,ih]
    rw [exactPath]

theorem attains (J : Fits n j) (K : Fits n k) (bound : n ≤ k + 1) :
    Decides J K (askAll questions) ∧ Within (askAll questions) 65536 ∧
      (path (askAll questions)).length = 65536 :=
  series (upper J K bound)

end BoundQuestions

#print axioms BoundQuestions.necessary
#print axioms BoundQuestions.lower
#print axioms BoundQuestions.upper
#print axioms BoundQuestions.adaptive
#print axioms BoundQuestions.attains
