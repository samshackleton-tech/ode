# More information can break a proof

A [test in two disposable verifiers](prereg-frame-prefix.md) recovered the 40-byte reducer on both architectures in both call orders. It also broke a working proof of another program. **The Lean soundness proof goes through for the new representation, but the change does not preserve acceptance of old certificates.** We tested the Rust implementation separately. Neither production verifier changed.

## A small counterexample to compatibility

The [control](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/frame_prefix.py) first builds a pair of words, then copies its first word through a helper. It deliberately writes the result and then overwrites it:

```ode
duplicate(&out t, x)
first(&out u, &t)
o.v := u.v
o.v := 0
```

The contract requires a final zero. That makes the value of the first store irrelevant to the answer, but the machine proof must still justify the store. `first` needs only the first eight bytes. We gave it that local contract and asked the original prover for a certificate. Both original verifiers accepted it on both architectures.

* The original verifier sees two 32-bit halves. At the first store it asks for a proof that `low + 2^32 × high` is nonnegative and another that it fits in 64 bits. At return, `t open` opens the current use of a definition.
* The experiment retains the name of the 64-bit word and its bounds. Neither arithmetic question arises. At return the verifier asks which definition to open. The required use is now at position one. The next item in the old proof is an arithmetic deduction, not a choice.

We varied just those two groups and the opening choice, keeping the object, local contracts and helper proofs fixed. Each row had the same result on both targets, with agreement between Lean and Rust. Positions are byte offsets within the export, x86-64 first.

| Arithmetic groups | Final item | Original | Experiment |
|---:|---|---|---|
| 2 | `t open` | shown | rejected at return, +52/+56 |
| 2 | `t open 1` | shown | rejected at return, +52/+56 |
| 0 | `t open` | rejected at store, +35/+36 | incomplete at return, +52/+56 |
| 0 | `t open 1` | rejected at store, +35/+36 | shown |

In the original proof the final question is `need held`: `open` refers to the current use and does not use the index. In the experiment it is `need spec`: `open` selects a use by index. **Deleting the two arithmetic groups alone is not enough.** This matters even with explicit arithmetic premises. The premises no longer depend on fact ordering, but the items still follow a particular sequence of questions.

## What the experiment changed

The verifier records a sequence of `k` elements, each `e` bytes wide. A later argument names a list of four-byte words. The original conversion to a mathematical sequence requires an exact match to the entire recorded run. In the experiment the first matching run suffices if the argument is nonempty, contains only whole elements, fits in the run and has exactly the identifiers found at its start, in order.

Let `n` be four times the number of identifiers. We used **`n / e` elements**, not `k`. The Lean proof shows `n / e ≤ k`, so every retained element has the producer’s promised value, and `(n / e) × e = n`, so the sequence denotes exactly the bytes in the key. This gives the same validity and denotation conclusions as before. It gives no right to the following element. The caller still retains the producer’s full description for its own use.

## What happened to the reducer

We replayed the [sixteen earlier pairs](results-reduction-span.md) byte for byte without asking a prover to replace any evidence. Each row covers four jobs, two orders of the two packing calls on each architecture. We predicted twelve successes in the experiment and got eight.

| Export bytes | Packer bytes | Original | Experiment |
|---:|---:|---|---|
| 48 | 48 | 4 shown | 4 shown |
| 40 | 48 | 4 rejected at call | 4 rejected at same call |
| 40 | 40 | 4 rejected at store | 4 shown |
| 48 | 40 | 4 rejected at store | 4 rejected at return |

In both rows with the shorter packer, the local argument now denotes five elements instead of losing its name. The first store goes through. In the last row, the *other* call packs a 40-byte slice of the original input. The export reasons about the full 48-byte buffer. These are different arguments, even where individual reads agree.

On that last row the first 87 replies matched the 48/48 control. Before item 88 the verifier asked for a held value instead of a specification choice. `t open 21` opened the current use. At item 89 `t held 17` failed: the pending read at offset 24 of the full input did not match the cited packing call on a slice. Both verifiers rejected it at +188 on x86-64 or +180 on AArch64. We did not search for a replacement proof. This is not a numerical counterexample.

## Other checks

* All [fourteen frozen pairs](results-proof-view.md) and the twelve [earlier reduction cases](results-sixth-word.md) passed under both verifier pairs. That basket did not detect the compatibility break above.
* Direct tests in both languages checked 31 cases, including widths 1, 2, 4 and 8, competing matches, missing and exchanged identifiers, a shifted part, an overrun, an empty argument and a partial element. The length of the five-element argument was 40. A read at 32 gave the fifth element. A read at 40 needed a false bound.
* Removing containment, divisibility, identifier equality or truncation broke both the tests and the corresponding Lean proof step. Allowing empty keys broke the selection test but **not** the proof of denotation. Excluding them was a choice, not a mathematical necessity.
* `Core.lean` stayed at 8,184 lines. The soundness files went from 51,959 to 51,958 lines and the Rust sources from 15,059 to 15,063, before separate test fixtures. The eleven recorded statements and the permitted axiom sets passed. Both builds passed the regression suite with the cache off. No hardware or timing claim follows.

## Reproduction

Run `python3 paper/EXPERIMENTS/frame_prefix.py prepare OUT` in the original tree. Run `python3 paper/EXPERIMENTS/frame_prefix.py replay SPAN_BUILD OUT` in each tree with the same files. `SPAN_BUILD` is the output of the [extent driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reduction_span.py) at the original rule. The driver checks the source digests and the specific differences in verdicts. The last column of each replay row is `shown` or the byte offset of a rejection.

<details>
<summary>Exact experimental changes for a separate source copy</summary>

The diff below is the test treatment, not an installation. It uses the three base files at `ac08629`. Build Lean including `Sound` and the Rust verifier afresh in the separate tree. For the document consistency tests regenerate that copy’s line counts with `python3 paper/make_facts.py`.

```diff
diff --git a/proof-core/Core.lean b/proof-core/Core.lean
index 48b7962..e14ace9 100644
--- a/proof-core/Core.lean
+++ b/proof-core/Core.lean
@@ -6375,8 +6375,8 @@ def keyToSVal (ctx : Ctx) (s : Sym) : Key → Option SVal
       | none => none
     | none => none
-  | .wbytes ids =>
-    match s.frameRuns.find? (fun fr => fr.byteLen == 4 * ids.length && frameRunIds s fr.off (fr.byteLen / 4) 0 == some ids) with
-    | some fr => some (.seq fr.len fr.f fr.args fr.elemBytes)
-    | none => none
+  | .wbytes ids => s.frameRuns.findSome? fun fr =>
+    let n := 4 * ids.length
+    if 0 < n ∧ n ≤ fr.byteLen ∧ n % fr.elemBytes = 0 ∧ frameRunIds s fr.off ids.length 0 = some ids then
+      some (.seq (n / fr.elemBytes) fr.f fr.args fr.elemBytes) else none
   | _ => none

diff --git a/proof-core/SoundCallW.lean b/proof-core/SoundCallW.lean
index 8648a15..9eb95c5 100644
--- a/proof-core/SoundCallW.lean
+++ b/proof-core/SoundCallW.lean
@@ -4791,21 +4791,21 @@ private theorem keyToSVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s :
   | wbytes ids =>
     simp only [keyToSVal] at h
-    cases hfrf : s.frameRuns.find? (fun fr => fr.byteLen == 4 * ids.length && frameRunIds s fr.off (fr.byteLen / 4) 0 == some ids) with
-    | none => simp only [hfrf] at h; cases h
-    | some fr =>
-      simp only [hfrf, Option.some.injEq] at h; subst h
-      have hmem := List.mem_of_find?_eq_some hfrf
-      have hpred := List.find?_some hfrf
-      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
-      obtain ⟨hblen, hfri⟩ := hpred
+    obtain ⟨fr, hmem, hit⟩ := List.exists_of_findSome?_eq_some h
+    split at hit
+    next test =>
+      cases hit
+      obtain ⟨_, fit, whole, hfri⟩ := test
+      let count := 4 * ids.length / fr.elemBytes
+      have size : count * fr.elemBytes = 4 * ids.length := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)
+      have within : count ≤ fr.len := Nat.div_le_of_le_mul (by rw [Nat.mul_comm fr.elemBytes]; exact fit)
       obtain ⟨hfr1, hfr2, heb_or, hfr_valid, hfr_val, _⟩ := H.frameRuns fr hmem
       have heb_pos : 0 < fr.elemBytes := by rcases heb_or with h1 | h1 | h1 | h1 <;> omega
       have hpow : 256 ^ fr.elemBytes = 2 ^ (8 * fr.elemBytes) := by
         rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
-      have hvalid : SVal.valid ctx s0 ρ (.seq fr.len fr.f fr.args fr.elemBytes) := by
+      have hvalid : SVal.valid ctx s0 ρ (.seq count fr.f fr.args fr.elemBytes) := by
         refine ⟨heb_or, SVal.validArgs_iff.mpr hfr_valid, fun k hk =>
           ⟨load st.mem ((s0.reg RSP : Int) + fr.off + (k * fr.elemBytes : Nat)).toNat fr.elemBytes,
            hpow ▸ load_lt_pow256 st.mem _ _, ?_⟩⟩
-        have hv := hfr_val k hk
+        have hv := hfr_val k (Nat.lt_of_lt_of_le hk within)
         unfold CallValue FrameRun.callAt at hv
         cases hfd : findDef ctx.defs fr.f with
@@ -4818,5 +4818,5 @@ private theorem keyToSVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s :
           exact List.map_congr_left fun oa _ => by cases oa <;> simp [semv]
       refine ⟨SVal.boundedArgs_iff.mpr (wf.frameRuns fr hmem), hvalid, ?_⟩
-      obtain ⟨hids_len, hwords⟩ := frameRunIds_sound H wf hst fr.off (fr.byteLen / 4) 0 hfri
+      obtain ⟨_, hwords⟩ := frameRunIds_sound H wf hst fr.off ids.length 0 hfri
       have hwb := wordBytes_range st.mem (ids.map (den (inpOf ctx s0) ρ s.terms)) ((s0.reg RSP : Int) + fr.off).toNat
         (fun j hj bb hbb => by
@@ -4828,6 +4828,5 @@ private theorem keyToSVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s :
           rw [getD_of_lt _ _ hj, List.getElem_map, ← getD_of_lt _ _ hj', ← hld]
           exact (load4_byteAt st.mem _ bb hbb (fun _ _ => Fin.isLt _)).symm)
-      have hlen_eq : fr.len * fr.elemBytes = 4 * ids.length := hblen
-      rw [List.length_map, ← hlen_eq] at hwb
+      rw [List.length_map, ← size] at hwb
       simp only [semv, Val.bytes, Key.val, List.map_map, ← hwb]
       congr 1
@@ -4835,7 +4834,6 @@ private theorem keyToSVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s :
       intro k hk
       have hk' := List.mem_range.mp hk
-      have hq_lt : k / fr.elemBytes < fr.len :=
-        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
-      have hv := hfr_val (k / fr.elemBytes) hq_lt
+      have hq_lt : k / fr.elemBytes < count := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
+      have hv := hfr_val (k / fr.elemBytes) (Nat.lt_of_lt_of_le hq_lt within)
       simp only [Function.comp]
       rw [seqByteVal_eq (by simpa [FrameRun.callAt] using hv)]
@@ -4848,4 +4846,5 @@ private theorem keyToSVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s :
           ((s0.reg RSP : Int) + fr.off).toNat + k := by omega
       rw [← Int.natCast_ediv, ← Int.natCast_mul, haddr]
+    next => cases hit
   | counter _ => simp [keyToSVal] at h
   | words _ => simp [keyToSVal] at h
diff --git a/proof-core/verify2-rs/src/calls.rs b/proof-core/verify2-rs/src/calls.rs
index faf0367..27ea65c 100644
--- a/proof-core/verify2-rs/src/calls.rs
+++ b/proof-core/verify2-rs/src/calls.rs
@@ -1322,4 +1322,15 @@ fn clobber_regs(
 }

+// Describe exactly the requested words, never the rest of the producer's sequence.
+fn frame_sequence(st: &SymState, ids: &[usize]) -> Option<SpecVal> {
+    let n = ids.len().checked_mul(4)?;
+    st.frame_runs.iter().find_map(|fr| {
+        let e = fr.elem_bytes;
+        (n > 0 && n <= fr.byte_len() && n % e == 0
+            && frame_run_ids(st, fr.off, ids.len()).as_deref() == Some(ids))
+            .then(|| SpecVal::Seq(n / e, fr.f.clone(), fr.args.clone(), e))
+    })
+}
+
 fn key_to_spec_val(ctx: &FnCtx<'_>, st: &SymState, k: &FlatKey) -> Option<SpecVal> {
     match k {
@@ -1334,12 +1345,5 @@ fn key_to_spec_val(ctx: &FnCtx<'_>, st: &SymState, k: &FlatKey) -> Option<SpecVa
             }
         }
-        FlatKey::WBytes(ids) => st
-            .frame_runs
-            .iter()
-            .find(|fr| {
-                fr.byte_len() == 4 * ids.len()
-                    && frame_run_ids(st, fr.off, fr.byte_len() / 4).as_deref() == Some(ids.as_slice())
-            })
-            .map(|fr| SpecVal::Seq(fr.len, fr.f.clone(), fr.args.clone(), fr.elem_bytes)),
+        FlatKey::WBytes(ids) => frame_sequence(st, ids),
         _ => None,
     }
```

</details>
