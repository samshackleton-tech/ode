import LibraryChoice

/-! Can each supplier establish compatibility without knowing the other
libraries? Work with all mathematical implementations of the three
operations, not with a fixed catalogue of source programs. -/
namespace LibraryChoice
open Checksum

variable {S : Type} {p q : Ops S} {R : S → Byte → Prop} {s : S} {x : Byte}

def admits (R : S → Byte → Prop) (p : Ops S) : Prop := Laws p R

def Together (F : Ops S → Prop) := Portable id F

theorem agreement (R : S → Byte → Prop) : Together (admits R) :=
  common.mpr ⟨R, fun _ h => h⟩

/-- In a particular library some valid states might never arise. With
the full choice of implementations, every valid state can be made by
one update. For one checksum, choose the given representative. -/
theorem expose (a : Laws p R) (valid : R s x) :
    ∃ u, Laws u R ∧ u.update u.init x = s := by
  let step := fun t b => if p.finish t ^^^ b = x then s else p.update t b
  refine ⟨{p with update := step}, ⟨a.start,?_,a.observe⟩,?_⟩
  · intro t y b h
    change R (step t b) _
    simp only [step, a.observe _ _ h]
    split
    · rename_i eq
      rw [eq]; exact valid
    · exact a.step _ _ b h
  · change step p.init x = s
    simp [step, a.observe _ _ a.start]

/-- Conversely an arbitrary state has a specified meaning only if
all permitted ways of answering agree there. -/
private def Reads (R : S → Byte → Prop) (f : S → Byte) :=
  ∀ t y, R t y → f t = y

private theorem forced (a : Laws p R) (all : ∀ f, Reads R f → f s = x) : R s x := by
  classical
  have answer := all _ a.observe
  by_cases ok : R s x
  · exact ok
  let other : Byte := if x = 0 then 1 else 0
  have diff : other ≠ x := by
    unfold other; split
    · rename_i e; rw [e]; decide
    · rename_i e; exact Ne.symm e
  let read := fun t => if t = s then other else p.finish t
  have allowed : Reads R read := by
    intro t y h
    have ne : t ≠ s := by
      rintro rfl
      have e := (a.observe _ _ h).symm.trans answer
      exact ok (e ▸ h)
    simp [read, ne, a.observe _ _ h]
  exact (diff (by simpa [read] using all read allowed)).elim

/-- Three short conversations with a reference library p. Only q is
new. The second and third conversations start with x as the first input. -/
structure Probes (p q : Ops S) : Prop where
  start : p.finish q.init = 0
  read : ∀ x, q.finish (p.update p.init x) = x
  feed : ∀ x b, p.finish (q.update (p.update p.init x) b) = x ^^^ b

private theorem single (a : Laws p R) (x : Byte) : R (p.update p.init x) x := by
  simpa using a.step _ _ x a.start

theorem probes (a : Laws p R) (b : Laws q R) : Probes p q :=
  ⟨a.observe _ _ b.start, fun x => b.observe _ _ (single a x),
   fun x y => a.observe _ _ (b.step _ _ y (single a x))⟩

private theorem changeReader (a : Laws p R) {f : S → Byte} (reads : Reads R f) :
    Laws {p with finish := f} R := ⟨a.start,a.step,reads⟩

/-- Quantify over the whole class. Testing one particular partner, even
through all mixed histories, is a different condition. -/
theorem qualify (a : Laws p R) : Laws q R ↔ ∀ u, Laws u R → Probes u q := by
  refine ⟨fun b _ h => probes h b, fun all => ⟨?_,?_,?_⟩⟩
  · exact forced a fun _ reads => (all _ (changeReader a reads)).start
  · intro t y b valid
    obtain ⟨u, good, atY⟩ := expose a valid
    apply forced a
    intro f reads
    have test := (all _ (changeReader good reads)).feed y b
    change f (q.update (u.update u.init y) b) = _ at test
    rwa [atY] at test
  · intro t y valid
    obtain ⟨u, good, atY⟩ := expose a valid
    rw [← atY]
    exact (all u good).read y

/-- In particular, each outsider fails with a *single* member, chosen
from the complete class, not necessarily from those built to date. -/
theorem partner (a : Laws p R) :
    Laws q R ↔ ∀ u, Laws u R → Together (fun v => v = u ∨ v = q) := by
  constructor
  · intro b u h
    refine common.mpr ⟨R, ?_⟩
    rintro v (rfl | rfl)
    · exact h
    · exact b
  · intro pairs
    apply (qualify a).mpr
    intro u h
    obtain ⟨U, both⟩ := common.mp (pairs u h)
    exact probes (R := U) (both u (.inl rfl)) (both q (.inr rfl))

/-- No restrictions on the new libraries other than the same switching
promise. Exclude the case where there is no library to choose. -/
def Maximal (F : Ops S → Prop) := (∃ p, F p) ∧ Together F ∧
  ∀ G : Ops S → Prop, Together G → (∀ p, F p → G p) → ∀ p, G p → F p

theorem maximal (a : Laws p R) : Maximal (admits R) := by
  refine ⟨⟨p,a⟩, agreement R, ?_⟩
  intro G ok keep v add
  apply (partner a).mpr
  intro u law
  apply Portable.restrict ok
  rintro _ (rfl | rfl)
  · exact keep _ law
  · exact add

/-- With every qualifying implementation available the reachable
pairs are exactly the agreement, including each valid encoding. -/
theorem recover (a : Laws p R) : Live id (admits R) = R := by
  funext t y
  apply propext
  refine ⟨fun h => h.least (fun _ law => law), ?_⟩
  intro valid
  obtain ⟨u, ok, atY⟩ := expose a valid
  rw [← atY]
  exact single ((agreement R).laws (i := u) ok) y

/-- A nonempty family is maximal precisely when it already admits
all and only the libraries obeying one common relation. -/
theorem classification (F : Ops S → Prop) : Maximal F ↔
    (∃ p, F p) ∧ ∃ R, F = admits R := by
  constructor
  · rintro ⟨nonempty,works,full⟩
    obtain ⟨U, all⟩ := common.mp works
    refine ⟨nonempty,U,?_⟩
    funext q
    exact propext ⟨all q, full _ (agreement U) all q⟩
  · rintro ⟨⟨q,ok⟩,T,rfl⟩
    exact maximal (p := q) ok

/-- Proper inclusion between two inhabited full classes is impossible. -/
theorem sameRule {U : S → Byte → Prop} (a : Laws p R)
    (includes : ∀ u, Laws u R → Laws u U) : R = U := by
  have eq : admits U = admits R := by
    funext q
    exact propext ⟨(maximal a).2.2 _ (agreement U) includes q, includes q⟩
  exact (recover a).symm.trans (by rw [← eq]; exact recover (includes p a))

end LibraryChoice

#print axioms LibraryChoice.agreement
#print axioms LibraryChoice.expose
#print axioms LibraryChoice.probes
#print axioms LibraryChoice.qualify
#print axioms LibraryChoice.partner
#print axioms LibraryChoice.maximal
#print axioms LibraryChoice.recover
#print axioms LibraryChoice.classification
#print axioms LibraryChoice.sameRule
