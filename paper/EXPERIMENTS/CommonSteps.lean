import AnswerLimits

/-! Agreement on final answers need not fix a representation. Agreement
on the entire conversation, including the bytes passed between calls,
is stronger. No totality assumption about either side. -/
namespace CommonSteps
open OneAnswer

def shared {S : Type} (p q : Steps S) : Steps S where
  start a s := p.start a s ∧ q.start a s
  feed s b t := p.feed s b t ∧ q.feed s b t
  readout s x := p.readout s x ∧ q.readout s x

variable {p q : Steps B}

private theorem equalAt {P Q : B → Prop}
    (one : ∀ {x y}, P x → P y → x = y) (two : ∀ {x y}, Q x → Q y → x = y)
    {t : B} (both : P t ∧ Q t) : P = Q := by
  funext b
  exact propext ⟨fun h => (one both.1 h) ▸ both.2, fun h => (two both.2 h) ▸ both.1⟩

/-- One common path per triple suffices. The intersection itself then
delivers every triple. With byte storage it must be total. -/
theorem identical (left : Determined p) (right : Determined q)
    (all : Triples (shared p q)) : p = q := by
  have one : Determined (shared p q) :=
    ⟨fun h k => left.start h.1 k.1,fun h k => left.feed h.1 k.1,
     fun h k => left.readout h.1 k.1⟩
  obtain ⟨_,_,form⟩ := normal one all
  have init : p.start = q.start := by
    funext a
    obtain ⟨s,both,_⟩ := form.start a
    exact equalAt left.start right.start both
  have transition : p.feed = q.feed := by
    funext s b
    obtain ⟨t,both,_⟩ := form.feed s b
    exact equalAt left.feed right.feed both
  have reply : p.readout = q.readout := by
    funext s
    exact equalAt left.readout right.readout (form.readout s)
  cases p; cases q
  congr

private theorem self (r : Steps B) : shared r r = r := by
  cases r; simp [shared]

theorem criterion (left : Determined p) (right : Determined q) :
    Triples (shared p q) ↔ p = q ∧ Triples p := by
  constructor
  · intro all
    have eq := identical left right all
    subst q; rw [self] at all; exact ⟨rfl,all⟩
  · rintro ⟨rfl,all⟩; rw [self]; exact all

/-! In the example with a spare state, repair just its immediate
readout. Every triple visits exactly the same states as before, even
though the operations differ on a state that can actually arise. -/
open AnswerLimits (spare initial)

private def fixed (f : B) : Steps (Option B) :=
  { spare f with readout := fun s x => x = s.getD f }

private theorem first (f a : B) : (initial f a).getD f = a := by
  unfold initial; split <;> simp_all

private theorem related (f : B) : Law (fixed f) (fun s x => s.getD f = x) := by
  refine ⟨fun a => ⟨initial f a,rfl,first f a⟩,?_,?_⟩
  · rintro s _ b rfl; exact ⟨_,rfl,rfl⟩
  · rintro s _ rfl; rfl

/-- Just one extra state suffices for joint correctness to differ
between two tables with the same conversations on every triple. -/
theorem spareState (f : B) : ∃ p q : Steps (Option B),
    Determined p ∧ Determined q ∧ Triples (shared p q) ∧ p ≠ q ∧
    (¬ ∃ R, Law p R) ∧ (∃ R, Law q R) ∧ Answer q f [] f ∧ ¬ Answer p f [] f := by
  have bad := (AnswerLimits.insufficient f).2.2
  have top := (AnswerLimits.total f).1
  refine ⟨spare f, fixed f, top, ⟨top.start,top.feed,fun a b => a.trans b.symm⟩,?_,?_,
    bad,⟨_,related f⟩,⟨initial f f,rfl,(first f f).symm⟩,
    fun h => (AnswerLimits.immediate f f).mp h rfl⟩
  · intro a b c
    let s := initial f a
    let t := some (s.getD f ^^^ b)
    let u := some (s.getD f ^^^ b ^^^ c)
    have expected : a ^^^ b ^^^ c = s.getD f ^^^ b ^^^ c := by simp [s,first]
    exact ⟨s,t,⟨rfl,rfl⟩,⟨rfl,rfl⟩,u,⟨rfl,rfl⟩,expected,expected⟩
  · intro same; rw [same] at bad; exact bad ⟨_,related f⟩

end CommonSteps

#print axioms CommonSteps.identical
#print axioms CommonSteps.criterion
#print axioms CommonSteps.spareState
