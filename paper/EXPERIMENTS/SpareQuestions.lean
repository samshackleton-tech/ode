import SpareWalk

/-! The buyer has the answer on every triple. Which further messages
suffice if each observation is only the final reply of a fresh session?
A message is a first byte and a list of subsequent bytes. -/
namespace SpareQuestions
open OneAnswer SpareState SpareWalk

abbrev Message := B × List B

def Pass (p : Steps S) (m : Message) := Answer p m.1 m.2 (checksum m.1 m.2)

def Enough (qs : List Message) := ∀ p : Steps S, Determined p → Triples p →
  (∀ m ∈ qs, Pass p m) → ∃ R, Law p R

def Covers (qs : List Message) :=
  (∀ a, (a,[]) ∈ qs) ∧ ∃ m ∈ qs, m.2.length % 2 = 1

/-- A model with a constant error per feed, possibly zero. -/
def exampleWith (k : B) : Steps S where
  start a s := s = some a
  feed s b t := t = some (k ^^^ s.getD 0 ^^^ b)
  readout s x := x = s.getD 0

theorem exampleFacts (k : B) :
    let p := exampleWith k
    Determined p ∧ Triples p ∧ Immediate p ∧ Offset p k := by
  let p := exampleWith k
  have d : Determined p :=
    ⟨fun x y => x.trans y.symm,fun x y => x.trans y.symm,fun x y => x.trans y.symm⟩
  have form : Form p k (fun s => s.getD 0) :=
    ⟨fun a => ⟨some a,rfl,rfl⟩,fun s b => ⟨_,rfl,rfl⟩,fun s => rfl⟩
  obtain ⟨j,h⟩ := offset d form.triples
  cases d.probe (h.probe d form.triples) form.probe
  exact ⟨d,form.triples,fun a => ⟨some a,rfl,rfl⟩,h⟩

variable {qs : List Message}

/-- Omitting any single byte leaves room for exactly one wrong answer. -/
theorem singletons (h : Enough qs) (a : B) : (a,[]) ∈ qs := by
  apply Classical.byContradiction
  intro missed
  obtain ⟨ok,_,bad⟩ := AnswerLimits.insufficient a
  apply bad
  apply h _ (AnswerLimits.total a).1 ok
  rintro ⟨x, _ | ⟨b,bs⟩⟩ mem
  · exact (AnswerLimits.immediate a x).mpr (fun eq => missed (eq ▸ mem))
  · exact (AnswerLimits.afterOne a x b bs _).mpr rfl

/-- The constant one escapes every test of odd length. -/
theorem evenLength (h : Enough qs) : ∃ m ∈ qs, m.2.length % 2 = 1 := by
  apply Classical.byContradiction
  intro odd
  obtain ⟨d,ok,one,off⟩ := exampleFacts 1
  have all : ∀ m ∈ qs, Pass (exampleWith 1) m := by
    intro m hit
    have no : m.2.length % 2 ≠ 1 := fun eq => odd ⟨m,hit,eq⟩
    have even : m.2.length % 2 = 0 := by omega
    exact (every d ok one off m.1 m.2 _).mpr (by simp [predicted,even])
  have bad := ((SpareWalk.criterion d ok off).mp (h _ d ok all)).2
  exact (by decide : (1 : B) ≠ 0) bad

theorem criterion : Enough qs ↔ Covers qs := by
  refine ⟨fun h => ⟨singletons h,evenLength h⟩,?_⟩
  rintro ⟨singles,m,hit,odd⟩ p d ok reply
  exact (test d ok m.1 m.2 odd).mpr ⟨fun x => reply _ (singles x),reply _ hit⟩

private def singles : List Message :=
  (List.finRange 256).map (fun i => (BitVec.ofFin i, []))

private theorem listed (a : B) : (a,[]) ∈ singles :=
  List.mem_map.mpr ⟨a.toFin,List.mem_finRange _,rfl⟩

private theorem distinct : singles.Nodup := by
  rw [singles,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_finRange _)
  intro i j ne eq
  exact ne (congrArg BitVec.toFin (Prod.mk.inj eq).1)

theorem lower (h : Enough qs) : 257 ≤ qs.length := by
  obtain ⟨all,m,hit,odd⟩ := criterion.mp h
  have extra : m ∉ singles := by
    intro mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    contradiction
  have sub : m :: singles ⊆ qs := by
    intro z mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
    exact all _
  have count := (List.nodup_cons.mpr ⟨extra,distinct⟩).length_le_of_subset sub
  simpa [singles] using count

def sample : List Message := (0,[0]) :: singles

theorem upper : Enough sample ∧ sample.length = 257 := by
  refine ⟨criterion.mpr ⟨fun a => List.mem_cons_of_mem _ (listed a),?_⟩,?_⟩
  · exact ⟨(0,[0]),List.mem_cons_self ..,rfl⟩
  · simp [sample,singles]

/-! The next question can depend on every earlier reply, including the
absence of an answer. No branch sees the storage or program. -/
inductive Plan where
  | stop (yes : Bool)
  | ask (m : Message) (branch : Option B → Plan)

def ideal (m : Message) := some (checksum m.1 m.2)

def path : Plan → List Message
  | .stop _ => []
  | .ask m branch => m :: path (branch (ideal m))

def Reply (p : Steps S) (m : Message) : Option B → Prop
  | none => ¬ ∃ y, Answer p m.1 m.2 y
  | some y => Answer p m.1 m.2 y

def Accepts (p : Steps S) : Plan → Prop
  | .stop yes => yes = true
  | .ask m branch => ∃ y, Reply p m y ∧ Accepts p (branch y)

def Decides (t : Plan) := ∀ p : Steps S, Determined p → Triples p →
  (Accepts p t ↔ ∃ R, Law p R)

private theorem record {p q : Steps S} (d : Determined p) (right : ∀ m, Pass p m)
    (t : Plan) (yes : Accepts p t) (agrees : ∀ m ∈ path t, Pass q m) : Accepts q t := by
  induction t with
  | stop => exact yes
  | ask m branch ih =>
    obtain ⟨y,reply,rest⟩ := yes
    have matchIdeal : y = ideal m := by
      cases y with
      | none => exact False.elim (reply ⟨_,right m⟩)
      | some y => exact congrArg some (SpareWalk.unique d reply (right m))
    subst y
    exact ⟨ideal m,agrees _ (List.mem_cons_self ..),
      ih _ rest fun x mem => agrees x (List.mem_cons_of_mem _ mem)⟩

/-- On the path with all the correct replies, every sound and complete
adaptive procedure must cover the same classes of messages. -/
theorem adaptive {t : Plan} (h : Decides t) : Covers (path t) ∧ 257 ≤ (path t).length := by
  obtain ⟨d,ok,one,off⟩ := exampleFacts 0
  have good := (SpareWalk.criterion d ok off).mpr ⟨one,rfl⟩
  have enough : Enough (path t) := by
    intro q det triples same
    apply (h q det triples).mp
    exact record d (fun _ => correct d ok good _ _) t ((h _ d ok).mpr good) same
  exact ⟨criterion.mp enough, lower enough⟩

/-- A missing or wrong reply ends this procedure with a refusal. -/
def askAll : List Message → Plan
  | [] => .stop true
  | m :: more => .ask m (fun y => if y = ideal m then askAll more else .stop false)

theorem sequence (p : Steps S) (qs : List Message) :
    Accepts p (askAll qs) ↔ ∀ m ∈ qs, Pass p m := by
  induction qs with
  | nil => simp [askAll,Accepts]
  | cons m qs ih =>
    rw [askAll,Accepts]
    constructor
    · rintro ⟨y,reply,rest⟩
      by_cases eq : y = ideal m
      · subst y
        rw [ite_eq_left rfl] at rest
        intro n mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact reply
        · exact ih.mp rest n tail
      · rw [ite_eq_right eq] at rest
        cases rest
    · intro all
      refine ⟨ideal m,all _ (List.mem_cons_self ..),?_⟩
      rw [ite_eq_left rfl]
      exact ih.mpr (fun t mem => all t (List.mem_cons_of_mem _ mem))

theorem attains : Decides (askAll sample) ∧ (path (askAll sample)).length = 257 := by
  constructor
  · intro p d ok
    rw [sequence]
    exact ⟨upper.1 p d ok,fun law _ _ => correct d ok law _ _⟩
  · have all (qs : List Message) : path (askAll qs) = qs := by
      induction qs with
      | nil => rfl
      | cons m qs ih => simp [askAll,path,ih]
    rw [all]; exact upper.2

end SpareQuestions

#print axioms SpareQuestions.exampleFacts
#print axioms SpareQuestions.singletons
#print axioms SpareQuestions.evenLength
#print axioms SpareQuestions.criterion
#print axioms SpareQuestions.lower
#print axioms SpareQuestions.upper
#print axioms SpareQuestions.adaptive
#print axioms SpareQuestions.sequence
#print axioms SpareQuestions.attains
