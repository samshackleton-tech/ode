import Blake3

/-! One agreement covers a sequence of byte strings and requests for output.
Only the mathematical input stays the same at a query. The implementation
may replace its state, and the next call receives that state. -/
namespace BlakeClient

abbrev Answer := ByteArray → Nat → ByteArray

def limit : Nat := 2^64

structure Ops (S : Type) where
  init : S
  update : S → ByteArray → S
  query : S → Nat → ByteArray × S

variable {A S T : Type} {p : Ops S} {q : Ops T} {want : Answer}
  {R : S → ByteArray → Prop} {s : S} {x : ByteArray}

/-- The supplier may pick one interpretation. It must work for all three
operations. There is no obligation to relate every storage value. -/
structure Laws (p : Ops S) (want : Answer) (R : S → ByteArray → Prop) : Prop where
  init : R p.init .empty
  update : ∀ s x, R s x → ∀ b, x.size + b.size < limit → R (p.update s b) (x ++ b)
  query : ∀ s x, R s x → ∀ n, n < limit → (p.query s n).1 = want x n ∧ R (p.query s n).2 x

def Supplies (p : Ops S) (want : Answer) := ∃ R, Laws p want R

/-- The next operation, its inputs and the final result may depend on
previous replies, but the caller cannot inspect the supplier's state. -/
inductive Plan (A : Type) where
  | done (answer : A)
  | update (bytes : ByteArray) (next : Plan A)
  | query (n : Nat) (next : ByteArray → Plan A)

def Plan.run (p : Ops S) : Plan A → S → A
  | .done a, _ => a
  | .update b next, s => next.run p (p.update s b)
  | .query n next, s =>
    let (out, t) := p.query s n
    (next out).run p t

def Plan.expect (want : Answer) : Plan A → ByteArray → A
  | .done a, _ => a
  | .update b next, x => next.expect want (x ++ b)
  | .query n next, x => (next (want x n)).expect want x

/-- Check the branch the contract specifies, without running a supplier. -/
def Plan.legal (want : Answer) : Plan A → ByteArray → Prop
  | .done _, _ => True
  | .update b next, x => x.size + b.size < limit ∧ next.legal want (x ++ b)
  | .query n next, x => n < limit ∧ (next (want x n)).legal want x

theorem follow (laws : Laws p want R) (plan : Plan A) (atState : R s x)
    (ok : plan.legal want x) : plan.run p s = plan.expect want x := by
  induction plan generalizing s x with
  | done => rfl
  | update b next ih => exact ih (laws.update s x atState b ok.1) ok.2
  | query n next ih =>
    obtain ⟨out, step⟩ := laws.query s x atState n ok.1
    simp only [Plan.run, Plan.expect, out]
    exact ih _ step ok.2

theorem correct (supplied : Supplies p want) (plan : Plan A)
    (ok : plan.legal want .empty) : plan.run p p.init = plan.expect want .empty := by
  obtain ⟨_, laws⟩ := supplied
  exact follow laws plan laws.init ok

theorem substitute (first : Supplies p want) (second : Supplies q want)
    (plan : Plan A) (ok : plan.legal want .empty) : plan.run p p.init = plan.run q q.init :=
  (correct first plan ok).trans (correct second plan ok).symm

/-- A much narrower class of observations. The schedule is fixed in
advance. There may be earlier queries, but only the last reply is kept. -/
inductive Fixed : Plan ByteArray → Prop where
  | last (n : Nat) : Fixed (.query n .done)
  | add (b : ByteArray) {rest} : Fixed rest → Fixed (.update b rest)
  | skip (n : Nat) {rest} : Fixed rest → Fixed (.query n fun _ => rest)

def Future (p : Ops S) (want : Answer) (s : S) (x : ByteArray) : Prop :=
  ∀ t, Fixed t → t.legal want x → t.run p s = t.expect want x

/-- Every valid interpretation gives the required future observations. -/
theorem future (laws : Laws p want R) (atState : R s x) : Future p want s x :=
  fun t _ ok => follow laws t atState ok

/-- Conversely the fixed observations give an interpretation for the
whole session. To cover a query's effect, ignore its reply and continue. -/
theorem interpretation (ok : Future p want p.init .empty) : Laws p want (Future p want) where
  init := ok
  update := fun _ _ h b room _ fixed legal => h _ (.add b fixed) ⟨room, legal⟩
  query := fun _ _ h n room =>
    ⟨h _ (.last n) ⟨room, trivial⟩,
     fun _ fixed legal => h _ (.skip n fixed) ⟨room, legal⟩⟩

theorem fixed_iff : Supplies p want ↔ Future p want p.init .empty := by
  constructor
  · rintro ⟨_, laws⟩; exact future laws laws.init
  · intro h; exact ⟨_, interpretation h⟩

theorem adaptive_iff : Supplies p want ↔
    ∀ (B : Type) (t : Plan B), t.legal want .empty → t.run p p.init = t.expect want .empty := by
  constructor
  · exact fun h _ t => correct h t
  · exact fun h => fixed_iff.mpr (fun t _ ok => h ByteArray t ok)

/-! The caller can budget a later update by the output length alone. -/
open Blake3

private theorem encoded (xs : List Word) : (bytesLE xs).size = xs.length * 4 := by
  simp [bytesLE, ByteArray.size, List.length_flatMap, List.map_const', List.sum_replicate_nat]

theorem size (root : Node) (n : Nat) : (output root n).size = n := by
  simp [output, encoded, List.length_flatten, Function.comp_def, List.map_const', List.sum_replicate_nat]
  omega

theorem length (key : Vector Word 8) (mode : Word) (input : ByteArray) (n : Nat) :
    (blake3 key mode input n).size = n := by
  unfold blake3
  exact size _ _

/-- Feed the first answer back into the same session. Return both replies. -/
def feedback (bytes : ByteArray) (k n : Nat) : Plan (ByteArray × ByteArray) :=
  .update bytes (.query k fun y => .update y (.query n fun z => .done (y, z)))

variable {key : Vector Word 8} {mode : Word} {k n : Nat}

theorem room : (feedback x k n).legal (blake3 key mode) .empty ↔
    x.size + k < limit ∧ n < limit := by
  simp [feedback, Plan.legal, length]
  omega

theorem client (ok : Supplies p (blake3 key mode)) (fits : x.size + k < limit) (last : n < limit) :
    (feedback x k n).run p p.init =
      let y := blake3 key mode x k
      (y, blake3 key mode (x ++ y) n) := by
  rw [correct ok _ (room.mpr ⟨fits, last⟩)]
  simp [feedback, Plan.expect]

end BlakeClient

#print axioms BlakeClient.follow
#print axioms BlakeClient.correct
#print axioms BlakeClient.substitute
#print axioms BlakeClient.future
#print axioms BlakeClient.interpretation
#print axioms BlakeClient.fixed_iff
#print axioms BlakeClient.adaptive_iff
#print axioms BlakeClient.size
#print axioms BlakeClient.length
#print axioms BlakeClient.room
#print axioms BlakeClient.client
