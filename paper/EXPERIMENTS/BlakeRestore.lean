import BlakeMove

/-! What survives the first compression? Within a chunk we can hold
its first byte and the bytes after its first block fixed. There are
more possible values for the other 63 bytes than for a chaining value.
Nothing here searches for two such inputs. -/
namespace BlakeRestore
open Blake3 BlakeMove
open BlakeTree (CV Stores)
open BlakeFeed (Stream)

private def number : List Word → Nat
  | [] => 0
  | w :: rest => w.toNat + 2^32 * number rest

private theorem width (xs : List Word) : number xs < (2^32)^xs.length := by
  induction xs with
  | nil => decide
  | cons w ws ih =>
    rw [number, List.length_cons, Nat.pow_succ (2^32)]
    have := w.toNat_lt; omega

private theorem unique {xs ys : List Word} (size : xs.length = ys.length)
    (eq : number xs = number ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons w ws ih =>
    cases ys with
    | nil => simp at size
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      rw [number, number] at eq
      have := w.toNat_lt
      have := v.toNat_lt
      have low : w = v := UInt32.toNat_inj.mp (by omega)
      rw [low, ih size (by omega)]

private def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, i => i.toUInt8 :: digits n (i/256)

private theorem length (n i : Nat) : (digits n i).length = n := by
  induction n generalizing i <;> simp_all [digits]

private theorem distinct {n i j : Nat} (a : i < 256^n) (b : j < 256^n)
    (same : digits n i = digits n j) : i = j := by
  induction n generalizing i j with
  | zero => simp at a b; omega
  | succ n ih =>
    rw [Nat.pow_succ] at a b
    simp only [digits, List.cons.injEq] at same
    have low : i%256 = j%256 := congrArg UInt8.toNat same.1
    have high : i/256 = j/256 := ih (by omega) (by omega) same.2
    omega

/-- Delete the last input and its output. Close the gap in the numbering
of the other outputs unless two inputs already give that last output. -/
private theorem pigeonhole (n : Nat) (f : Nat → Nat) (bound : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i ≤ n ∧ j ≤ n ∧ i ≠ j ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := bound 0 (by decide); omega
  | succ n ih =>
    by_cases hit : ∃ i, i ≤ n ∧ f i = f (n+1)
    · obtain ⟨i, small, eq⟩ := hit
      exact ⟨i, n+1, by omega, by omega, by omega, eq⟩
    have miss (i) (small : i ≤ n) : f i ≠ f (n+1) := fun eq => hit ⟨i, small, eq⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have fits (i) (h : i ≤ n) : g i < n := by
      have here := bound i (by omega)
      have last := bound (n+1) (by omega)
      have diff := miss i h
      unfold g; split <;> omega
    obtain ⟨i, j, a, b, ne, eq⟩ := ih g fits
    refine ⟨i, j, by omega, by omega, ne, ?_⟩
    have := miss i a
    have := miss j b
    unfold g at eq; split at eq <;> split at eq <;> omega

theorem crowded (f : ByteArray → CV) :
    ∃ a b, a.size = 63 ∧ b.size = 63 ∧ a ≠ b ∧ f a = f b := by
  let encode : Nat → ByteArray := fun i => ⟨(digits 63 i).toArray⟩
  have size (i) : (encode i).size = 63 := by simp [encode, ByteArray.size, length]
  let g := fun i => number (f (encode i)).toList
  have bound (i) (_ : i ≤ (2^32)^8) : g i < (2^32)^8 := by
    simpa only [Vector.length_toList] using width (f (encode i)).toList
  obtain ⟨i, j, a, b, ne, eq⟩ := pigeonhole _ g bound
  refine ⟨encode i, encode j, size i, size j, ?_, Vector.toList_inj.mp (unique (by simp) eq)⟩
  intro same
  have room : (2^32)^8 < 256^63 := by decide
  apply ne
  exact distinct (Nat.lt_of_le_of_lt a room) (Nat.lt_of_le_of_lt b room)
    (List.toArray_inj (congrArg ByteArray.data same))

variable {a b : ByteArray} {n : Nat}

/-- No byte of this update starts a new chunk. The old implementation
must still hold all of the pending input, including a full last block. -/
private theorem within (key : CV) (mode : Word) (s : Stream) (b : ByteArray)
    (fit : s.pending.size + b.size ≤ 1024) :
    BlakeFeed.feed key mode s b = { s with pending := s.pending ++ b } := by
  let atByte := fun i (t : Stream) => t = { s with pending := s.pending ++ b.extract 0 i }
  have init : atByte 0 s := by simp [atByte]
  have step (i : Fin b.data.size) (t : Stream) (h : atByte i t) :
      atByte (i.val+1) (BlakeFeed.put key mode t b.data[i]) := by
    have prev : i.val < b.size := by simpa only [ByteArray.size_data] using i.isLt
    have room : (s.pending ++ b.extract 0 i).size ≠ 1024 := by
      rw [ByteArray.size_append, ByteArray.size_extract]; omega
    have more : s.pending ++ b.extract 0 (i.val+1) = (s.pending ++ b.extract 0 i).push b.data[i] := by
      apply ByteArray.ext
      simp only [ByteArray.data_append, ByteArray.data_extract, ByteArray.data_push,
        Array.extract_succ_right (Nat.zero_lt_succ _) i.isLt, Array.append_push]
      rfl
    unfold atByte at h ⊢
    simp only [h, BlakeFeed.put, room, ite_false, more]
  have all := Array.foldl_induction (as := b.data) (f := BlakeFeed.put key mode) atByte init step
  simpa only [atByte, ByteArray.size_data, ByteArray.extract_zero_size, BlakeFeed.feed] using all

private theorem apart (same : a.size = b.size) (diff : a ≠ b) (p z : ByteArray) :
    p ++ a ++ z ≠ p ++ b ++ z := by
  intro eq
  have e := ByteArray.append_inj_left eq (by simp [same])
  have data := congrArg ByteArray.data e
  rw [ByteArray.data_append, ByteArray.data_append] at data
  exact diff (ByteArray.ext (Array.append_inj_right data rfl))

/-- With a byte following a full first block, the block we keep lies
entirely in the common suffix. -/
private theorem suffix (a z : ByteArray) (size : a.size = 64) (positive : 0 < z.size) :
    let j := BlakeBlock.prior (64+z.size)
    BlakeBlock.block (a ++ z) j = z.extract (64*j-64) (64*(j+1)-64) := by
  intro j
  have low : 64 ≤ 64*j := by unfold j BlakeBlock.prior; omega
  have empty : a.extract (64*j) (64*(j+1)) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [BlakeBlock.block, ByteArray.extract_append, empty, ByteArray.empty_append, size]

private theorem matchState (key : CV) (mode : Word) (s : Stream) (z : ByteArray)
    (one : a.size = 64) (two : b.size = 64) (pos : 0 < z.size)
    (same : (BlakeCompact.pack key mode {s with pending := a ++ z}).last.h =
            (BlakeCompact.pack key mode {s with pending := b ++ z}).last.h) :
    BlakeCompact.pack key mode {s with pending := a ++ z} =
      BlakeCompact.pack key mode {s with pending := b ++ z} := by
  simp only [BlakeCompact.pack, BlakeBlock.keep, ByteArray.size_append, one, two] at same ⊢
  simp only [same, suffix a z one pos, suffix b z two pos]

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private theorem zeros_size (n : Nat) : (zeros n).size = n := Array.size_replicate

/-- A single pair of equal-length histories defeats every early extension.
Their compact states agree. The old representation distinguishes them by
the bytes it still holds, not necessarily by an answer to any query. -/
theorem lost (key : CV) (mode : Word) (need : 0 < delay n) :
    ∃ x y : ByteArray, x.size = n ∧ y.size = n ∧ x ≠ y ∧
      compact key mode x = compact key mode y ∧
      ∀ b : ByteArray, b.size < delay n →
        (whole key mode (x ++ b)).pending ≠ (whole key mode (y ++ b)).pending := by
  let r := partSize n
  have long : 64 < r := by change 0 < wait r at need; unfold wait at need; split at need <;> omega
  have bound : r ≤ 1024 := (part n).1
  -- End the common part one byte into the current chunk. Vary its
  -- next 63 bytes and keep everything after the first block fixed.
  let p := zeros (1024*((n-1)/1024)+1)
  let s := whole key mode p
  have first : s.pending.size = 1 := by
    unfold s p; rw [amount, zeros_size]; unfold partSize; omega
  let z := zeros (r-64)
  have rest : z.size = r-64 := zeros_size _
  let history := fun a : ByteArray => p ++ a ++ z
  let state := fun a : ByteArray => {s with pending := s.pending ++ a ++ z}
  have len (a : ByteArray) (h : a.size = 63) : (history a).size = n := by
    simp only [history, ByteArray.size_append, p, zeros_size, h]
    unfold r partSize at *; omega
  have shape (a : ByteArray) (h : a.size = 63) : whole key mode (history a) = state a := by
    have room : s.pending.size + (a ++ z).size ≤ 1024 := by rw [ByteArray.size_append]; omega
    unfold history
    rw [ByteArray.append_assoc, whole_append, within key mode s _ room, ← ByteArray.append_assoc]
  obtain ⟨a, b, left, right, diff, value⟩ :=
    crowded fun u => (BlakeCompact.pack key mode (state u)).last.h
  have same := left.trans right.symm
  refine ⟨history a, history b, len a left, len b right, apart same diff p z, ?_, ?_⟩
  · rw [← packed, ← packed, shape a left, shape b right]
    have width (a : ByteArray) (h : a.size = 63) : (s.pending ++ a).size = 64 := by
      rw [ByteArray.size_append, first, h]
    exact matchState key mode s z (width a left) (width b right) (by omega) value
  · intro more early
    have fit (u : ByteArray) (h : u.size = 63) :
        (whole key mode (history u)).pending.size + more.size ≤ 1024 := by
      rw [amount, len u h]
      change r + more.size ≤ 1024
      change more.size < wait r at early
      unfold wait at early; split at early <;> omega
    rw [whole_append key mode (history a) more, whole_append key mode (history b) more,
      within key mode _ _ (fit a left), within key mode _ _ (fit b right),
      shape a left, shape b right]
    simpa only [state, ByteArray.append_assoc] using apart same diff s.pending (z ++ more)

/-- Even a procedure chosen for these particular future bytes must wait
this long. Conversely the online procedure does not need to know them. -/
theorem criterion (key : CV) (mode : Word) (n : Nat) (b : ByteArray) :
    Recoverable key mode n b ↔ delay n ≤ b.size := by
  constructor
  · rintro ⟨f, works⟩
    apply Nat.le_of_not_gt
    intro early
    obtain ⟨x, y, left, right, _, same, diff⟩ := lost key mode (by omega : 0 < delay n)
    have eq := (works x left).symm.trans ((congrArg f same).trans (works y right))
    exact diff b early (congrArg Stream.pending (Session.chunk.inj eq))
  · exact enough key mode

theorem immediate (key : CV) (mode : Word) (n : Nat) :
    Recoverable key mode n .empty ↔ partSize n ≤ 64 := by
  have bound := (part n).1
  rw [criterion, ByteArray.size_empty]
  unfold delay wait; split <;> omega

theorem window (key : CV) (mode : Word) (n : Nat) :
    (∃ b : ByteArray, n + b.size < BlakeClient.limit ∧ Recoverable key mode n b) ↔
      n ≤ BlakeClient.limit - 960 := by
  rw [← room]
  constructor
  · rintro ⟨b, legal, works⟩
    have short := (criterion _ _ _ _).mp works
    omega
  · intro legal
    refine ⟨zeros (delay n), ?_, (criterion _ _ _ _).mpr ?_⟩
    · rwa [zeros_size]
    · exact Nat.le_of_eq (zeros_size _).symm

/-- The compact state saves space exactly at lengths where no immediate
conversion recovers the whole state for all inputs. -/
theorem price (key : CV) (mode : Word) (x : ByteArray) :
    BlakeCompact.payload (compact key mode x) < BlakeFeed.payload (whole key mode x) ↔
      ¬Recoverable key mode x.size .empty := by
  rw [saving, criterion, ByteArray.size_empty]; omega

private theorem sameStack {key : CV} {mode : Word} {h n m : Nat} {xs ys : Array Node} {u v : List CV}
    (one : Stores key mode h n xs u) (two : Stores key mode h m ys v)
    (amount : n = m) (same : xs = ys) : u = v := by
  induction one generalizing m ys v with
  | empty h =>
    have z := two.allOnes (k := 0) (by simp; omega)
    exact (List.length_eq_zero_iff.mp z).symm
  | @even h n xs u prev ih =>
    cases two with
    | empty =>
      have z := prev.allOnes (k := 0) (by simp; omega)
      exact List.length_eq_zero_iff.mp z
    | even other => exact ih other (by omega) same
    | odd => omega
  | @odd h n xs zs u prev _ ih =>
    cases two with
    | empty => omega
    | even => omega
    | @odd _ m ys ws v other _ =>
      have eq : n = m := by omega
      have sizes : xs.size = ys.size := by rw [prev.size, other.size, eq]
      have initial := ih other eq (Array.append_inj_left same sizes)
      rw [Array.append_inj_right same sizes, initial]

/-- The original interpretation determines every field, even the stack. -/
theorem original (key : CV) (mode : Word) (s : Stream) (x : ByteArray) :
    BlakeFeed.Represents key mode s x ↔ s = whole key mode x := by
  have known := valid key mode x
  constructor
  · intro ok
    have c := ok.index.trans known.index.symm
    have p : s.pending = (whole key mode x).pending := by rw [ok.current, known.current, c]
    have e := sameStack ok.previous known.previous c (by rw [c])
    exact congr (congr (congrArg Stream.mk c) e) p
  · rintro rfl; exact known

/-- No immediate conversion works on every input of this length under
the original interpretation. Compare with representative below. -/
theorem strong (key : CV) (mode : Word) (need : 0 < delay n) :
    ¬∃ f : BlakeCompact.State → Stream, ∀ x : ByteArray, x.size = n →
      BlakeFeed.Represents key mode (f (compact key mode x)) x := by
  rintro ⟨f, ok⟩
  have works : Recoverable key mode n .empty := by
    refine ⟨fun t => .chunk (f t), ?_⟩
    intro x h
    simp only [ByteArray.append_empty, (original _ _ _ _).mp (ok x h)]
  have bound := (criterion _ _ _ _).mp works
  rw [ByteArray.size_empty] at bound
  omega

/-- A different interpretation of the very same whole-chunk code.
It agrees with the input on the smaller state, not necessarily on
individual bytes of blocks already compressed by that state. -/
def ByBlock (key : CV) (mode : Word) (s : Stream) (x : ByteArray) :=
  BlakeCompact.pack key mode s = compact key mode x

theorem weaker {key : CV} {mode : Word} {s : Stream} {x : ByteArray}
    (ok : BlakeFeed.Represents key mode s x) : ByBlock key mode s x := by
  rw [(original _ _ _ _).mp ok]; exact packed key mode x

/-- At just the lengths that admit immediate exact restoration, these
two interpretations hold for precisely the same states and histories. -/
theorem coincide (key : CV) (mode : Word) (n : Nat) :
    (∀ x : ByteArray, x.size = n → ∀ s,
      ByBlock key mode s x ↔ BlakeFeed.Represents key mode s x) ↔ partSize n ≤ 64 := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro large
    have need : 0 < delay n := by
      have bound := (part n).1
      unfold delay wait; split <;> omega
    obtain ⟨x, y, _, right, _, same, apart⟩ := lost key mode need
    have ok : ByBlock key mode (whole key mode x) y := (packed key mode x).trans same
    have eq := (original _ _ _ _).mp ((all y right _).mp ok)
    apply apart .empty (by simpa using need)
    rw [ByteArray.append_empty, ByteArray.append_empty, eq]
  · intro small x size s
    refine ⟨fun h => (original _ _ _ _).mpr ?_, weaker⟩
    have lift (u : Stream) (short : u.pending.size ≤ 64) :
        request (BlakeCompact.pack key mode u) = .chunk u := by
      have done := (beginMove key mode (show u.pending.size ≤ 1024 by omega)).form
      simpa only [wait, short, ite_true] using done
    have a : (whole key mode x).pending.size ≤ 64 := by rwa [amount, size]
    have b : s.pending.size ≤ 64 := by
      rw [← BlakeCompact.amount key mode s, h, ← packed, BlakeCompact.amount]; exact a
    apply Session.chunk.inj
    rw [← lift _ b, ← lift _ a, h, packed]

theorem laws (key : CV) (mode : Word) :
    BlakeClient.Laws (BlakeFeed.stream key mode) (blake3 key mode) (ByBlock key mode) where
  init := packed key mode .empty
  update := by
    intro s x h b _
    change BlakeCompact.pack key mode (BlakeFeed.feed key mode s b) = compact key mode (x ++ b)
    rw [← BlakeCompact.update, h, compact_append]
  query := by
    intro s x h n _
    refine ⟨?_, h⟩
    change output (BlakeFeed.root key mode s) n = _
    rw [← BlakeCompact.sameRoot, h, ← packed, BlakeCompact.sameRoot]
    simp only [(valid key mode x).answer]

theorem sameAnswers {A : Type} {key : CV} {mode : Word} {s : Stream} {x : ByteArray}
    (ok : ByBlock key mode s x) (p : BlakeClient.Plan A) :
    p.run (BlakeFeed.stream key mode) s = p.run (BlakeFeed.stream key mode) (whole key mode x) := by
  rw [← BlakeCompact.live, ok, ← packed, BlakeCompact.live]

private theorem lengthFrom (key : CV) (mode : Word) (x : ByteArray) :
    let t := compact key mode x
    1024*t.count + BlakeCompact.pending t = x.size := by
  rw [← packed]; dsimp only
  rw [BlakeCompact.amount]
  exact (valid key mode x).length.1

/-- One mathematical choice of a whole state for each compact state
suffices for every future plan. It can even be a reachable state at
the right length. This proof gives no algorithm to find it. -/
theorem representative (key : CV) (mode : Word) :
    ∃ f : BlakeCompact.State → Stream, ∀ x : ByteArray,
      (∃ y : ByteArray, y.size = x.size ∧ f (compact key mode x) = whole key mode y) ∧
      ByBlock key mode (f (compact key mode x)) x ∧
      ∀ (A : Type) (p : BlakeClient.Plan A),
        p.run (BlakeFeed.stream key mode) (f (compact key mode x)) =
        p.run (BlakeFeed.stream key mode) (whole key mode x) := by
  have pick (t : BlakeCompact.State) :
      ∃ y : ByteArray, ∀ x, compact key mode x = t → compact key mode y = t := by
    by_cases h : ∃ x, compact key mode x = t
    · obtain ⟨x, found⟩ := h; exact ⟨x, fun _ _ => found⟩
    · exact ⟨.empty, fun x eq => (h ⟨x, eq⟩).elim⟩
  refine ⟨fun t => whole key mode (Classical.choose (pick t)), ?_⟩
  intro x
  let y := Classical.choose (pick (compact key mode x))
  have same : compact key mode y = compact key mode x := Classical.choose_spec (pick _) x rfl
  have size : y.size = x.size := by
    have a := lengthFrom key mode y
    rw [same] at a
    exact a.symm.trans (lengthFrom key mode x)
  have ok : ByBlock key mode (whole key mode y) x := (packed key mode y).trans same
  exact ⟨⟨y, size, rfl⟩, ok, fun _ p => sameAnswers ok p⟩

/-- The same two histories agree on every adaptive continuation, yet
their whole states become equal only at the predicted byte. -/
theorem meeting (key : CV) (mode : Word) (need : 0 < delay n) :
    ∃ x y : ByteArray, x.size = n ∧ y.size = n ∧ x ≠ y ∧ compact key mode x = compact key mode y ∧
      (∀ (A : Type) (p : BlakeClient.Plan A),
        p.run (BlakeFeed.stream key mode) (whole key mode x) =
        p.run (BlakeFeed.stream key mode) (whole key mode y)) ∧
      ∀ b : ByteArray, whole key mode (x ++ b) = whole key mode (y ++ b) ↔ delay n ≤ b.size := by
  obtain ⟨x, y, left, right, diff, same, apart⟩ := lost key mode need
  have ok : ByBlock key mode (whole key mode x) y := (packed key mode x).trans same
  refine ⟨x, y, left, right, diff, same, fun _ p => sameAnswers ok p, fun b => ?_⟩
  constructor
  · intro eq
    exact Nat.le_of_not_gt (fun early => apart b early (congrArg Stream.pending eq))
  · intro room
    obtain ⟨f, works⟩ := enough key mode room
    exact Session.chunk.inj ((works x left).symm.trans ((congrArg f same).trans (works y right)))

end BlakeRestore

#print axioms BlakeRestore.crowded
#print axioms BlakeRestore.lost
#print axioms BlakeRestore.criterion
#print axioms BlakeRestore.immediate
#print axioms BlakeRestore.window
#print axioms BlakeRestore.price
#print axioms BlakeRestore.original
#print axioms BlakeRestore.strong
#print axioms BlakeRestore.weaker
#print axioms BlakeRestore.coincide
#print axioms BlakeRestore.laws
#print axioms BlakeRestore.sameAnswers
#print axioms BlakeRestore.representative
#print axioms BlakeRestore.meeting
